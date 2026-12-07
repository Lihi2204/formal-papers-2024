module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v2), https://arxiv.org/abs/2402.00501v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2402_00501.Theorem1Corollaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Jensen–Shannon Divergence Example for ERM-$f$DR

This module formalizes Subsection III-D5 of `arXiv:2402.00501v2`, deriving the closed-form
optimal Radon–Nikodym density for Jensen–Shannon divergence, canonical `InformationTheory.fDiv` and
`InformationTheory.jensenShannonDiv` bridges, unique minimizer theorems (including automatic
risk integrability without spurious `Integrable L Pstar` or `Integrable rstar Q` hypotheses, as
well as unconditional `ermFDRObjectiveLIntegral` optimality over all
$P \in \triangle_Q(\mathcal{M})$), and a continuous non-Dirac joint non-vacuity witness, under
standard Lean axioms. Subsections III-D4 (Hellinger) and III-D6 (Pearson $\chi^2$) live in
`Papers.arxiv_2402_00501.HellingerChiSqDivergences`.

## Main declarations

- `Papers.arxiv_2402_00501.jensenShannonGen`,
  `Papers.arxiv_2402_00501.jensenShannonGenDeriv`,
  `Papers.arxiv_2402_00501.jensenShannonGenDerivInv`: generator, first derivative, and inverse
  derivative for the Jensen–Shannon divergence.
- `Papers.arxiv_2402_00501.strictConvexOn_jensenShannonGen_Ici`,
  `Papers.arxiv_2402_00501.strictConvexOn_jensenShannonGen_Ioi`,
  `Papers.arxiv_2402_00501.hasDerivAt_jensenShannonGen`,
  `Papers.arxiv_2402_00501.deriv_jensenShannonGen`,
  `Papers.arxiv_2402_00501.jensenShannonGenDerivInv_pos_iff`,
  `Papers.arxiv_2402_00501.strictMonoOn_jensenShannonGenDerivInv`,
  `Papers.arxiv_2402_00501.jensenShannonGenDeriv_jensenShannonGenDerivInv`,
  `Papers.arxiv_2402_00501.jensenShannonGenDerivInv_jensenShannonGenDeriv`: analytical and
  inverse-derivative properties of `jensenShannonGen`.
- `Papers.arxiv_2402_00501.integrable_jensenShannonGen_rnDeriv`,
  `Papers.arxiv_2402_00501.ofReal_fDivergence_jensenShannonGen_eq_fDiv`,
  `Papers.arxiv_2402_00501.fDivergence_jensenShannonGen_eq_toReal_fDiv`,
  `Papers.arxiv_2402_00501.ofReal_fDivergence_jensenShannonGen_eq_two_mul_jensenShannonDiv`,
  `Papers.arxiv_2402_00501.fDivergence_jensenShannonGen_eq_two_mul_toReal_jensenShannonDiv`:
  automatic integrability and canonical `InformationTheory.jensenShannonDiv` bridges.
- `Papers.arxiv_2402_00501.ermFDROptimalDensity_jensenShannonGenDerivInv`,
  `Papers.arxiv_2402_00501.integrable_risk_jensenShannon_optimalMeasure`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jensenShannon_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jensenShannon_isUniqueMinimizer_auto`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer_auto`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jensenShannon_lintegral_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jensenShannon_nonvacuity_continuous`: closed-form
  optimal density, automatic risk integrability, unique global minimality, and continuous
  non-vacuity witness.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section III-D5
(Eqs. (16a)–(16b) `\label{Eq_f_JS_s2}`):
`jensenShannonGen`, `jensenShannonGenDeriv`, `jensenShannonGenDerivInv`,
`hasDerivAt_jensenShannonGen`, `ofReal_fDivergence_jensenShannonGen_eq_fDiv`,
`fDivergence_jensenShannonGen_eq_toReal_fDiv`,
`ofReal_fDivergence_jensenShannonGen_eq_two_mul_jensenShannonDiv`,
`fDivergence_jensenShannonGen_eq_two_mul_toReal_jensenShannonDiv`,
`ermFDROptimalDensity_jensenShannonGenDerivInv`,
`ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer_auto`,
`ermFDROptimalMeasure_jensenShannon_lintegral_isUniqueMinimizer`.

## Formalization Notes

See `Papers/arxiv_2402_00501/EntropyDivergences.lean` and `Papers/arxiv_2402_00501/README.md` for
Section III-D3 (Equation (14b) `\label{Eq_f_Jeff_dPdQ}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

private lemma ne_volume_restrict_Icc_of_strictAnti {a b : ℝ} (hab : a < b)
    {P : Measure ℝ} {r : ℝ → ℝ} (hr_anti : StrictAntiOn r (Set.Icc a b))
    (hrn : (fun θ ↦ (P.rnDeriv (volume.restrict (Set.Icc a b)) θ).toReal)
      =ᵐ[volume.restrict (Set.Icc a b)] r) :
    P ≠ volume.restrict (Set.Icc a b) := by
  intro heq
  set Q : Measure ℝ := volume.restrict (Set.Icc a b)
  have hrn_self : (fun θ ↦ (Q.rnDeriv Q θ).toReal) =ᵐ[Q] fun _ ↦ (1 : ℝ) :=
    Q.rnDeriv_self.mono fun θ hθ ↦ by simp [hθ]
  have hae_one : r =ᵐ[Q] fun _ ↦ (1 : ℝ) :=
    hrn.mp (hrn_self.mono fun θ h2 h1 ↦ by rw [← h1, heq, h2])
  set m₁ : ℝ := (2 * a + b) / 3
  set m₂ : ℝ := (a + 2 * b) / 3
  have ham₁ : a < m₁ := by dsimp [m₁]; linarith
  have hm₁₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hm₂b : m₂ < b := by dsimp [m₂]; linarith
  have hnb : ∀ {c d : ℝ}, c < d → NeBot (ae (volume.restrict (Set.Icc c d))) := by
    intro c d hcd
    refine Filter.NeBot.mk fun hbot ↦ ?_
    have h1 : (volume.restrict (Set.Icc c d)) Set.univ = 0 := by rw [ae_eq_bot.mp hbot]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1; linarith
  have hae₁ : ∀ᵐ θ ∂(volume.restrict (Set.Icc a m₁)), r θ = 1 :=
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right (hm₁₂.trans hm₂b).le) hae_one
  have hae₂ : ∀ᵐ θ ∂(volume.restrict (Set.Icc m₂ b)), r θ = 1 :=
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left (ham₁.trans hm₁₂).le) hae_one
  have := hnb ham₁; have := hnb hm₂b
  obtain ⟨θ₁, h1, hm1⟩ := (hae₁.and (ae_restrict_mem measurableSet_Icc)).exists
  obtain ⟨θ₂, h2, hm2⟩ := (hae₂.and (ae_restrict_mem measurableSet_Icc)).exists
  have hlt := hr_anti ⟨hm1.1, hm1.2.trans (hm₁₂.trans hm₂b).le⟩
    ⟨(ham₁.trans hm₁₂).le.trans hm2.1, hm2.2⟩ (lt_of_le_of_lt hm1.2 (lt_of_lt_of_le hm₁₂ hm2.1))
  linarith

private lemma objective_lt_of_fDiv_min {L : M → ℝ} {f : ℝ → ℝ} {Q Pstar : Measure M}
    [IsProbabilityMeasure Q] {lam : ℝ} (hf1 : f 1 = 0) (hne : Pstar ≠ Q) (hLQ : Integrable L Q)
    (hobj_eq : ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal))
    (hmin : ∀ P ∈ acProbSimplex Q, Integrable L P →
      ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
      (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar)) :
    ermFDRObjective L f Q lam Pstar < ermFDRObjective L f Q lam Q ∧
      ermFDRObjectiveFDiv L f Q lam Pstar < ermFDRObjectiveFDiv L f Q lam Q := by
  obtain ⟨hQ_le, hQ_eq_iff⟩ := hmin Q (self_mem_acProbSimplex Q) hLQ
  have hlt_fDiv : ermFDRObjectiveFDiv L f Q lam Pstar < ermFDRObjectiveFDiv L f Q lam Q :=
    lt_of_le_of_ne hQ_le fun heq ↦ hne (hQ_eq_iff.mp heq.symm).symm
  have hQ_eq : ermFDRObjectiveFDiv L f Q lam Q = (ermFDRObjective L f Q lam Q : EReal) := by
    rw [ermFDRObjectiveFDiv_self hf1, ermFDRObjective_self hf1]
  exact ⟨by rw [hobj_eq, hQ_eq, EReal.coe_lt_coe_iff] at hlt_fDiv; exact hlt_fDiv, hlt_fDiv⟩

private lemma integral_ermFDROptimalDensity_continuousOn_Icc {L : ℝ → ℝ} {fDerivInv : ℝ → ℝ}
    {t₁ t₂ : ℝ} (hL : ∀ θ : ℝ, L θ = θ ^ 2)
    (hf_cont : ContinuousOn fDerivInv (Set.Icc (-t₂ - 1) (-t₁))) :
    ContinuousOn (fun t : ℝ ↦ ∫ θ, ermFDROptimalDensity L fDerivInv 1 t θ
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) (Set.Icc t₁ t₂) := by
  set Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  set K : Set ℝ := Set.Icc (-t₂ - 1) (-t₁)
  have hmem_K : ∀ t ∈ Set.Icc t₁ t₂, ∀ θ ∈ Set.Icc (0 : ℝ) 1, -(t + L θ) / 1 ∈ K :=
    fun t ht θ hθ ↦ by rw [hL θ]; refine ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2, hθ.1, hθ.2]
  have hint : ∀ t ∈ Set.Icc t₁ t₂, Integrable (ermFDROptimalDensity L fDerivInv 1 t) Q := by
    intro t ht
    refine ContinuousOn.integrableOn_Icc ?_
    have harg : ContinuousOn (fun θ : ℝ ↦ -(t + L θ) / 1) (Set.Icc 0 1) := by
      rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]; exact Continuous.continuousOn (by fun_prop)
    simpa only [ermFDROptimalDensity_def, Function.comp_def] using
      hf_cont.comp harg fun θ hθ ↦ hmem_K t ht θ hθ
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous hf_cont)
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s' hs' hdist ↦ ?_⟩
  have hpt_le : ∀ᵐ θ ∂Q,
      ‖ermFDROptimalDensity L fDerivInv 1 s' θ -
        ermFDROptimalDensity L fDerivInv 1 s θ‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hd : dist (-(s' + L θ) / 1) (-(s + L θ) / 1) < δ := by
      rw [Real.dist_eq] at hdist ⊢
      rwa [show -(s' + L θ) / 1 - -(s + L θ) / 1 = -(s' - s) by ring, abs_neg]
    have hlt := hδ _ (hmem_K s' hs' θ hθ) _ (hmem_K s hs θ hθ) hd
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
    rw [ermFDROptimalDensity_apply, ermFDROptimalDensity_apply]; exact hlt.le
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hint s' hs') (hint s hs)]
  calc ‖∫ θ, (ermFDROptimalDensity L fDerivInv 1 s' θ -
          ermFDROptimalDensity L fDerivInv 1 s θ) ∂Q‖
      ≤ ∫ θ, ‖ermFDROptimalDensity L fDerivInv 1 s' θ -
          ermFDROptimalDensity L fDerivInv 1 s θ‖ ∂Q := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (ε / 2) ∂Q :=
        integral_mono_ae ((hint s' hs').sub (hint s hs)).norm (integrable_const _) hpt_le
    _ = ε / 2 := by simp [Measure.real]
    _ < ε := half_lt_self hε

private lemma one_le_integral_of_ge_two_on_Icc_zero_half {g : ℝ → ℝ}
    (hg_int : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_nn : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g θ)
    (hg_two : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2), 2 ≤ g θ) :
    1 ≤ ∫ θ, g θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  set Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  set ind : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ))
  have hind_int : Integrable ind Q :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
  have hind_val : ∫ θ, ind θ ∂Q = 1 := by
    rw [integral_indicator measurableSet_Icc]
    change ∫ θ, (2 : ℝ) ∂(Q.restrict (Set.Icc (0 : ℝ) (1 / 2))) = 1
    rw [Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)),
      integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hae : ind ≤ᵐ[Q] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    by_cases hmem : θ ∈ Set.Icc (0 : ℝ) (1 / 2)
    · dsimp only [ind]; rw [Set.indicator_of_mem hmem]; exact hg_two θ hmem
    · dsimp only [ind]; rw [Set.indicator_of_notMem hmem]; exact hg_nn θ hθ
  exact hind_val ▸ integral_mono_ae hind_int hg_int hae

private lemma lintegral_isUniqueMinimizer_of_fDiv {Q Pstar : Measure M}
    {L : M → ℝ} {f : ℝ → ℝ} {r : M → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hLPstar : Integrable L Pstar)
    (hfDiv_min : Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] r) ∧
      ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
        (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar))) :
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] r) ∧
      ermFDRObjectiveLIntegral L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L f Q lam Pstar ≤ ermFDRObjectiveLIntegral L f Q lam P ∧
        (ermFDRObjectiveLIntegral L f Q lam P = ermFDRObjectiveLIntegral L f Q lam Pstar ↔
          P = Pstar)) := by
  obtain ⟨hPstar_mem, hrn, hPstar_fDiv_eq, hmin⟩ := hfDiv_min
  obtain ⟨_, hPstar_ac⟩ := mem_acProbSimplex_iff.mp hPstar_mem
  have hPstar_lint_eq :
      ermFDRObjectiveLIntegral L f Q lam Pstar = ermFDRObjectiveFDiv L f Q lam Pstar :=
    ermFDRObjectiveLIntegral_eq_fDiv f lam hLPstar (hPstar_ac.ae_le hL_nonneg)
  have hPstar_eq :
      ermFDRObjectiveLIntegral L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) :=
    hPstar_lint_eq.trans hPstar_fDiv_eq
  refine ⟨hPstar_mem, hrn, hPstar_eq, fun P hP ↦ ?_⟩
  obtain ⟨_, hPQ⟩ := mem_acProbSimplex_iff.mp hP
  have hLP_nonneg : ∀ᵐ θ ∂P, 0 ≤ L θ := hPQ.ae_le hL_nonneg
  by_cases hLP : Integrable L P
  · rw [ermFDRObjectiveLIntegral_eq_fDiv f lam hLP hLP_nonneg, hPstar_lint_eq]; exact hmin P hP hLP
  · have hP_top : ermFDRObjectiveLIntegral L f Q lam P = ⊤ :=
      ermFDRObjectiveLIntegral_eq_top_of_not_integrable f hlam.le hL_meas hLP_nonneg hLP
    rw [hP_top, hPstar_eq]
    refine ⟨le_top, ⟨fun htop ↦ absurd htop.symm (EReal.coe_ne_top _), fun hEq ↦ ?_⟩⟩
    subst hEq; exact absurd hP_top (hPstar_eq ▸ EReal.coe_ne_top _)

/-! ### Section III-D5: Jensen–Shannon Divergence -/

/-- Generator $f(x) = x \log(\frac{2x}{x + 1}) + \log(\frac{2}{x + 1})$ of the Jensen–Shannon
divergence. -/
noncomputable def jensenShannonGen (x : ℝ) : ℝ :=
  x * Real.log (2 * x / (x + 1)) + Real.log (2 / (x + 1))

/-- Definitional formula for `jensenShannonGen`. -/
theorem jensenShannonGen_def :
    jensenShannonGen = fun x : ℝ ↦ x * Real.log (2 * x / (x + 1)) + Real.log (2 / (x + 1)) := by
  rfl

/-- Evaluation of `jensenShannonGen` at $x$. -/
@[simp, grind =]
theorem jensenShannonGen_apply (x : ℝ) :
    jensenShannonGen x = x * Real.log (2 * x / (x + 1)) + Real.log (2 / (x + 1)) := by rfl

/-- First derivative $\dot{f}(x) = \log(2x) - \log(x + 1)$ of the Jensen–Shannon generator on
$(0, \infty)$. -/
noncomputable def jensenShannonGenDeriv (x : ℝ) : ℝ := Real.log (2 * x) - Real.log (x + 1)

/-- Definitional formula for `jensenShannonGenDeriv`. -/
theorem jensenShannonGenDeriv_def :
    jensenShannonGenDeriv = fun x : ℝ ↦ Real.log (2 * x) - Real.log (x + 1) := by rfl

/-- Evaluation of `jensenShannonGenDeriv` at $x$. -/
@[simp, grind =]
theorem jensenShannonGenDeriv_apply (x : ℝ) :
    jensenShannonGenDeriv x = Real.log (2 * x) - Real.log (x + 1) := by rfl

/-- Inverse derivative $\dot{f}^{-1}(u) = \frac{1}{2\exp(-u) - 1}$ of the Jensen–Shannon generator
on $(-\infty, \log 2)$. -/
noncomputable def jensenShannonGenDerivInv (u : ℝ) : ℝ := 1 / (2 * Real.exp (-u) - 1)

/-- Definitional formula for `jensenShannonGenDerivInv`. -/
theorem jensenShannonGenDerivInv_def :
    jensenShannonGenDerivInv = fun u : ℝ ↦ 1 / (2 * Real.exp (-u) - 1) := by rfl

/-- Evaluation of `jensenShannonGenDerivInv` at $u$. -/
@[simp, grind =]
theorem jensenShannonGenDerivInv_apply (u : ℝ) :
    jensenShannonGenDerivInv u = 1 / (2 * Real.exp (-u) - 1) := by rfl

/-- At $x = 0$, the Jensen–Shannon generator evaluates to $\log 2$. -/
theorem jensenShannonGen_zero : jensenShannonGen 0 = Real.log 2 := by simp [jensenShannonGen]

/-- Normalization of the Jensen–Shannon generator at $x = 1$: $f(1) = 0$. -/
theorem jensenShannonGen_one : jensenShannonGen 1 = 0 := by rw [jensenShannonGen_apply]; norm_num

/-- Equivalent form $x \log x + (x + 1) \log(\frac{2}{x + 1})$ for `jensenShannonGen` on
$[0, \infty)$. -/
theorem jensenShannonGen_eq_mul_log_add {x : ℝ} (hx : 0 ≤ x) :
    jensenShannonGen x = x * Real.log x + (x + 1) * Real.log (2 / (x + 1)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [jensenShannonGen]
  · have h2 : 0 < 2 / (x + 1) := div_pos two_pos (by linarith)
    rw [jensenShannonGen_apply, show 2 * x / (x + 1) = x * (2 / (x + 1)) by ring,
      Real.log_mul hx_pos.ne' h2.ne']
    ring

/-- The Jensen–Shannon generator is continuous on $[0, \infty)$. -/
theorem continuousOn_jensenShannonGen_Ici : ContinuousOn jensenShannonGen (Set.Ici 0) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ x * Real.log x + (x + 1) * Real.log (2 / (x + 1))) (Set.Ici 0) := by
    refine Real.continuous_mul_log.continuousOn.add
      ((continuousOn_id.add continuousOn_const).mul ?_)
    refine ContinuousOn.log ?_ fun x hx ↦ div_ne_zero two_ne_zero (by linarith [mem_Ici.mp hx])
    exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun x hx ↦ by linarith [mem_Ici.mp hx]
  exact hcont.congr fun _ hx ↦ jensenShannonGen_eq_mul_log_add (mem_Ici.mp hx)

/-- Right-continuity of `jensenShannonGen` at $0$. -/
theorem tendsto_jensenShannonGen_nhdsWithin_zero :
    Tendsto jensenShannonGen (𝓝[>] 0) (𝓝 (jensenShannonGen 0)) :=
  (continuousOn_jensenShannonGen_Ici 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
    (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

/-- For every $x > 0$, `jensenShannonGen` has derivative
`jensenShannonGenDeriv x = log (2 * x) - log (x + 1)` at $x$. -/
theorem hasDerivAt_jensenShannonGen {x : ℝ} (hx : 0 < x) :
    HasDerivAt jensenShannonGen (jensenShannonGenDeriv x) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hdecomp : jensenShannonGen =ᶠ[𝓝 x]
      fun t : ℝ ↦ t * Real.log t - (t + 1) * Real.log (t + 1) + (t + 1) * Real.log 2 := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [mem_Ioi] at ht
    have ht1 : 0 < t + 1 := by linarith
    have h2t : 0 < 2 * t := by linarith
    rw [jensenShannonGen_apply, Real.log_div h2t.ne' ht1.ne', Real.log_div two_ne_zero ht1.ne',
      Real.log_mul two_ne_zero ht.ne']
    ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x :=
    Real.hasDerivAt_mul_log hx.ne'
  have hshift : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log (t + 1))
      (1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1))) x := hshift.mul (hshift.log hx1.ne')
  refine ((hd1.sub hd2).add (hshift.mul_const (Real.log 2)) |>.congr_of_eventuallyEq
    hdecomp).congr_deriv ?_
  rw [jensenShannonGenDeriv_apply, Real.log_mul two_ne_zero hx.ne', mul_one_div_cancel hx1.ne']
  ring

/-- Derivative formula $\dot{f}(x) = \log(2x) - \log(x + 1)$ for the Jensen–Shannon generator on
$(0, \infty)$. -/
theorem deriv_jensenShannonGen {x : ℝ} (hx : 0 < x) :
    deriv jensenShannonGen x = jensenShannonGenDeriv x :=
  (hasDerivAt_jensenShannonGen hx).deriv

/-- The Jensen–Shannon generator $f(x) = x \log(\frac{2x}{x + 1}) + \log(\frac{2}{x + 1})$ is
strictly convex on $[0, \infty)$. -/
theorem strictConvexOn_jensenShannonGen_Ici :
    StrictConvexOn ℝ (Set.Ici 0) jensenShannonGen := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) continuousOn_jensenShannonGen_Ici ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  rw [deriv_jensenShannonGen hx, deriv_jensenShannonGen hy, jensenShannonGenDeriv_apply,
    jensenShannonGenDeriv_apply]
  have hx1 : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
  have hy1 : 0 < y + 1 := by linarith [mem_Ioi.mp hy]
  have h2x : 0 < 2 * x := by linarith [mem_Ioi.mp hx]
  have h2y : 0 < 2 * y := by linarith [mem_Ioi.mp hy]
  rw [← Real.log_div h2x.ne' hx1.ne', ← Real.log_div h2y.ne' hy1.ne']
  exact Real.log_lt_log (div_pos h2x hx1) ((div_lt_div_iff₀ hx1 hy1).mpr (by linarith))

/-- The Jensen–Shannon generator $f(x) = x \log(\frac{2x}{x + 1}) + \log(\frac{2}{x + 1})$ is
strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_jensenShannonGen_Ioi :
    StrictConvexOn ℝ (Set.Ioi 0) jensenShannonGen :=
  strictConvexOn_jensenShannonGen_Ici.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- Nonnegativity of `jensenShannonGen` on $[0, \infty)$. -/
theorem jensenShannonGen_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ jensenShannonGen x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [jensenShannonGen_zero]; exact Real.log_nonneg one_le_two
  · have hder : HasDerivAt jensenShannonGen 0 1 := by
      convert hasDerivAt_jensenShannonGen zero_lt_one using 1
      rw [jensenShannonGenDeriv_apply]; norm_num
    have hsup := strictConvexOn_supporting_line_of_hasDerivAt strictConvexOn_jensenShannonGen_Ici
      (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hx) hder
    rwa [jensenShannonGen_one, zero_add, zero_mul] at hsup

/-- Linear upper bound `jensenShannonGen x ≤ (x + 1) * Real.log 2` for $x \ge 0$. -/
theorem jensenShannonGen_le_add_one_mul_log_two {x : ℝ} (hx : 0 ≤ x) :
    jensenShannonGen x ≤ (x + 1) * Real.log 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hx1 : 0 < x + 1 := by linarith
    have hl1 : Real.log (2 * x / (x + 1)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) ((div_le_iff₀ hx1).mpr (by linarith))
    have hl2 : Real.log (2 / (x + 1)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) ((div_le_iff₀ hx1).mpr (by linarith))
    rw [jensenShannonGen_apply]; nlinarith

/-- For any probability measures $P, Q$,
$x \mapsto \mathrm{jensenShannonGen}(\frac{\mathrm{d}P}{\mathrm{d}Q})$ is automatically
$Q$-integrable (bounded in $[0, (\frac{\mathrm{d}P}{\mathrm{d}Q} + 1)\log 2]$). -/
theorem integrable_jensenShannonGen_rnDeriv (P Q : Measure M)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Integrable (fun θ ↦ jensenShannonGen (P.rnDeriv Q θ).toReal) Q := by
  refine (((Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)).add
    (integrable_const (1 : ℝ))).mul_const (Real.log 2)).mono' ?_ ?_
  · have hm : Measurable jensenShannonGen := by
      rw [jensenShannonGen_def]
      refine (measurable_id.mul (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).div (measurable_id.add measurable_const)))).add
        (Real.measurable_log.comp (measurable_const.div (measurable_id.add measurable_const)))
    exact (hm.comp (P.measurable_rnDeriv Q).ennreal_toReal).aestronglyMeasurable
  · filter_upwards with θ
    rw [Real.norm_of_nonneg (jensenShannonGen_nonneg ENNReal.toReal_nonneg)]
    exact jensenShannonGen_le_add_one_mul_log_two ENNReal.toReal_nonneg

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence jensenShannonGen P Q` and
`InformationTheory.fDiv jensenShannonGen P Q`, assuming only $P \ll Q$. -/
theorem ofReal_fDivergence_jensenShannonGen_eq_fDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ENNReal.ofReal (fDivergence jensenShannonGen P Q) =
      InformationTheory.fDiv jensenShannonGen P Q :=
  ofReal_fDivergence_eq_fDiv_of_tendsto_zero hPQ strictConvexOn_jensenShannonGen_Ioi.convexOn
    jensenShannonGen_one tendsto_jensenShannonGen_nhdsWithin_zero
    (integrable_jensenShannonGen_rnDeriv P Q)

/-- Exact real bridge
`fDivergence jensenShannonGen P Q = (InformationTheory.fDiv jensenShannonGen P Q).toReal`
for $P \ll Q$. -/
theorem fDivergence_jensenShannonGen_eq_toReal_fDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDivergence jensenShannonGen P Q = (InformationTheory.fDiv jensenShannonGen P Q).toReal :=
  fDivergence_eq_toReal_fDiv_of_tendsto_zero hPQ strictConvexOn_jensenShannonGen_Ioi.convexOn
    jensenShannonGen_one tendsto_jensenShannonGen_nhdsWithin_zero
    (integrable_jensenShannonGen_rnDeriv P Q)

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence jensenShannonGen P Q` and
`2 * InformationTheory.jensenShannonDiv P Q` for probability measures with $P \ll Q$. -/
theorem ofReal_fDivergence_jensenShannonGen_eq_two_mul_jensenShannonDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ENNReal.ofReal (fDivergence jensenShannonGen P Q) =
      (2 : ℝ≥0∞) * InformationTheory.jensenShannonDiv P Q := by
  set m : Measure M := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
  have h2ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have hPM : P ≪ m := (Measure.absolutelyContinuous_smul h2ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      rw [add_apply, Measure.coe_nnreal_smul]; exact le_self_add)
  have hQM : Q ≪ m := (Measure.absolutelyContinuous_smul h2ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      rw [add_apply, Measure.coe_nnreal_smul]; exact le_add_self)
  have hmQ : m ≪ Q := fun s hs ↦ by simp [m, add_apply, smul_apply, hs, hPQ hs]
  have : IsProbabilityMeasure m := ⟨by
    simp only [m, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num⟩
  have hm_eq : Q.withDensity (m.rnDeriv Q) = m := Measure.withDensity_rnDeriv_eq m Q hmQ
  have hm_meas : Measurable (m.rnDeriv Q) := m.measurable_rnDeriv Q
  have hmeas1 : Measurable fun θ ↦
      m.rnDeriv Q θ * ENNReal.ofReal (InformationTheory.klFun (P.rnDeriv m θ).toReal) :=
    hm_meas.mul (ENNReal.continuous_ofReal.measurable.comp
      (InformationTheory.measurable_klFun.comp (P.measurable_rnDeriv m).ennreal_toReal))
  have hPm_kl : InformationTheory.klDiv P m =
      ∫⁻ θ, m.rnDeriv Q θ *
        ENNReal.ofReal (InformationTheory.klFun (P.rnDeriv m θ).toReal) ∂Q := by
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hPM]
    have h := lintegral_withDensity_eq_lintegral_mul Q hm_meas
      (ENNReal.continuous_ofReal.measurable.comp
        (InformationTheory.measurable_klFun.comp (P.measurable_rnDeriv m).ennreal_toReal))
    rw [hm_eq] at h; simpa only [Pi.mul_apply, Function.comp_def] using h
  have hQm_kl : InformationTheory.klDiv Q m =
      ∫⁻ θ, m.rnDeriv Q θ *
        ENNReal.ofReal (InformationTheory.klFun (Q.rnDeriv m θ).toReal) ∂Q := by
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hQM]
    have h := lintegral_withDensity_eq_lintegral_mul Q hm_meas
      (ENNReal.continuous_ofReal.measurable.comp
        (InformationTheory.measurable_klFun.comp (Q.measurable_rnDeriv m).ennreal_toReal))
    rw [hm_eq] at h; simpa only [Pi.mul_apply, Function.comp_def] using h
  have hm_rn : m.rnDeriv Q =ᵐ[Q] fun θ ↦ (2⁻¹ : ℝ≥0∞) * (P.rnDeriv Q θ + 1) := by
    filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • P) ((2⁻¹ : ℝ≥0) • Q) Q,
      Measure.rnDeriv_smul_left' P Q (2⁻¹ : ℝ≥0),
      Measure.rnDeriv_smul_left' Q Q (2⁻¹ : ℝ≥0), Q.rnDeriv_self] with θ hadd hP hQ hself
    simp only [m, Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hP hQ ⊢
    rw [hadd, hP, hQ, hself, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]; ring
  have hPm_rn : P.rnDeriv m =ᵐ[Q] fun θ ↦ P.rnDeriv Q θ / m.rnDeriv Q θ :=
    hQM (Measure.rnDeriv_eq_div hPQ hmQ)
  have hQm_rn : Q.rnDeriv m =ᵐ[Q] fun θ ↦ Q.rnDeriv Q θ / m.rnDeriv Q θ :=
    hQM (Measure.rnDeriv_eq_div Measure.AbsolutelyContinuous.rfl hmQ)
  have hLHS : ENNReal.ofReal (fDivergence jensenShannonGen P Q) =
      ∫⁻ θ, ENNReal.ofReal (jensenShannonGen (P.rnDeriv Q θ).toReal) ∂Q := by
    rw [fDivergence_apply]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_jensenShannonGen_rnDeriv P Q)
      (Filter.Eventually.of_forall fun _ ↦ jensenShannonGen_nonneg ENNReal.toReal_nonneg)
  have hRHS : (2 : ℝ≥0∞) * InformationTheory.jensenShannonDiv P Q =
      ∫⁻ θ, (m.rnDeriv Q θ * ENNReal.ofReal (InformationTheory.klFun (P.rnDeriv m θ).toReal) +
        m.rnDeriv Q θ * ENNReal.ofReal (InformationTheory.klFun (Q.rnDeriv m θ).toReal)) ∂Q := by
    have h2half : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    rw [InformationTheory.jensenShannonDiv_def, mul_add, ← mul_assoc, ← mul_assoc, h2half,
      one_mul, one_mul, hPm_kl, hQm_kl, ← lintegral_add_left hmeas1]
  rw [hLHS, hRHS]
  refine lintegral_congr_ae ?_
  filter_upwards [hm_rn, hPm_rn, hQm_rn, Q.rnDeriv_self, Measure.rnDeriv_lt_top P Q]
    with θ hmθ hPmθ hQmθ hQθ hPlt
  set x : ℝ := (P.rnDeriv Q θ).toReal
  have hx1 : 0 < x + 1 := by linarith [ENNReal.toReal_nonneg (a := P.rnDeriv Q θ)]
  have hm_real : (m.rnDeriv Q θ).toReal = (x + 1) / 2 := by
    rw [hmθ, ENNReal.toReal_mul, ENNReal.toReal_add hPlt.ne ENNReal.one_ne_top,
      ENNReal.toReal_one, show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by norm_num]
    change 2⁻¹ * (x + 1) = (x + 1) / 2; ring
  have hm_ofReal : m.rnDeriv Q θ = ENNReal.ofReal ((x + 1) / 2) := by
    rw [← hm_real, ENNReal.ofReal_toReal (by
      rw [hmθ]; exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hPlt.ne, by simp⟩))]
  have hPm_real : (P.rnDeriv m θ).toReal = 2 * x / (x + 1) := by
    rw [hPmθ, ENNReal.toReal_div, hm_real]
    change x / ((x + 1) / 2) = 2 * x / (x + 1); field_simp [hx1.ne']
  have hQm_real : (Q.rnDeriv m θ).toReal = 2 / (x + 1) := by
    rw [hQmθ, hQθ, ENNReal.toReal_div, ENNReal.toReal_one, hm_real]; field_simp [hx1.ne']
  have hm_nn : 0 ≤ (x + 1) / 2 := by positivity
  have hkl1 : 0 ≤ InformationTheory.klFun (2 * x / (x + 1)) :=
    InformationTheory.klFun_nonneg (div_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
      hx1.le)
  have hkl2 : 0 ≤ InformationTheory.klFun (2 / (x + 1)) :=
    InformationTheory.klFun_nonneg (div_nonneg zero_le_two hx1.le)
  rw [hm_ofReal, hPm_real, hQm_real, ← ENNReal.ofReal_mul hm_nn, ← ENNReal.ofReal_mul hm_nn,
    ← ENNReal.ofReal_add (mul_nonneg hm_nn hkl1) (mul_nonneg hm_nn hkl2)]
  congr 1
  rw [InformationTheory.klFun_apply, InformationTheory.klFun_apply, jensenShannonGen_apply]
  have hx1_ne : x + 1 ≠ 0 := hx1.ne'
  field_simp [hx1_ne]; ring

/-- Exact real bridge
`fDivergence jensenShannonGen P Q = 2 * (InformationTheory.jensenShannonDiv P Q).toReal`
for probability measures with $P \ll Q$. -/
theorem fDivergence_jensenShannonGen_eq_two_mul_toReal_jensenShannonDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDivergence jensenShannonGen P Q = 2 * (InformationTheory.jensenShannonDiv P Q).toReal := by
  have hnn : 0 ≤ fDivergence jensenShannonGen P Q :=
    fDivergence_nonneg hPQ strictConvexOn_jensenShannonGen_Ici.convexOn jensenShannonGen_one
      (integrable_jensenShannonGen_rnDeriv P Q)
  have h := congrArg ENNReal.toReal
    (ofReal_fDivergence_jensenShannonGen_eq_two_mul_jensenShannonDiv hPQ)
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

/-- Positivity characterization for `jensenShannonGenDerivInv`:
$\dot{f}^{-1}(u) > 0 \iff u < \log 2$. -/
theorem jensenShannonGenDerivInv_pos_iff {u : ℝ} :
    0 < jensenShannonGenDerivInv u ↔ u < Real.log 2 := by
  rw [jensenShannonGenDerivInv_apply, one_div, inv_pos, sub_pos]
  have h1 : (1 : ℝ) < 2 * Real.exp (-u) ↔ Real.exp u < 2 := by
    rw [Real.exp_neg]; constructor <;> intro h
    · have hmul := mul_lt_mul_of_pos_right h (Real.exp_pos u)
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ (Real.exp_pos u).ne', mul_one] at hmul
    · have hmul := mul_lt_mul_of_pos_right h (inv_pos.mpr (Real.exp_pos u))
      rwa [mul_inv_cancel₀ (Real.exp_pos u).ne'] at hmul
  rw [h1]; conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_lt_exp

/-- The inverse derivative $\dot{f}^{-1}(u) = \frac{1}{2\exp(-u) - 1}$ is strictly increasing on
$(-\infty, \log 2)$. -/
theorem strictMonoOn_jensenShannonGenDerivInv :
    StrictMonoOn jensenShannonGenDerivInv (Set.Iio (Real.log 2)) := by
  intro u hu v hv huv
  rw [mem_Iio] at hu hv
  rw [jensenShannonGenDerivInv_apply, jensenShannonGenDerivInv_apply]
  have hv_pos : 0 < 2 * Real.exp (-v) - 1 := by
    have h := jensenShannonGenDerivInv_pos_iff.mpr hv
    rwa [jensenShannonGenDerivInv_apply, one_div, inv_pos] at h
  exact one_div_lt_one_div_of_lt hv_pos (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg huv)])

/-- Right-inverse identity $\dot{f}(\dot{f}^{-1}(u)) = u$ for $u < \log 2$. -/
theorem jensenShannonGenDeriv_jensenShannonGenDerivInv {u : ℝ} (hu : u < Real.log 2) :
    jensenShannonGenDeriv (jensenShannonGenDerivInv u) = u := by
  have hx_pos : 0 < jensenShannonGenDerivInv u := jensenShannonGenDerivInv_pos_iff.mpr hu
  have hden_pos : 0 < 2 * Real.exp (-u) - 1 := by
    rwa [jensenShannonGenDerivInv_apply, one_div, inv_pos] at hx_pos
  rw [jensenShannonGenDeriv_apply, ← Real.log_div (by linarith) (by linarith)]
  have hratio : 2 * jensenShannonGenDerivInv u / (jensenShannonGenDerivInv u + 1) =
      Real.exp u := by
    rw [jensenShannonGenDerivInv_apply]
    set w := Real.exp (-u)
    have hw_ne : w ≠ 0 := (Real.exp_pos (-u)).ne'
    have hden_ne : 2 * w - 1 ≠ 0 := hden_pos.ne'
    have halg : 2 * (1 / (2 * w - 1)) / (1 / (2 * w - 1) + 1) = w⁻¹ := by
      field_simp [hw_ne, hden_ne]; ring
    rw [halg]; simp [w, Real.exp_neg]
  rw [hratio, Real.log_exp]

/-- Left-inverse identity $\dot{f}^{-1}(\dot{f}(x)) = x$ for $x > 0$. -/
theorem jensenShannonGenDerivInv_jensenShannonGenDeriv {x : ℝ} (hx : 0 < x) :
    jensenShannonGenDerivInv (jensenShannonGenDeriv x) = x := by
  have hx1 : 0 < x + 1 := by linarith
  have h2x : 0 < 2 * x := by linarith
  rw [jensenShannonGenDerivInv_apply, jensenShannonGenDeriv_apply,
    show -(Real.log (2 * x) - Real.log (x + 1)) = Real.log ((x + 1) / (2 * x)) by
      rw [Real.log_div hx1.ne' h2x.ne']; ring,
    Real.exp_log (div_pos hx1 h2x)]
  field_simp [hx.ne']; ring

omit [MeasurableSpace M] in
/-- Closed-form optimal Radon–Nikodym density for Jensen–Shannon ERM-$f$DR regularization:
$\dot{f}^{-1}(-(\beta + L(\theta))/\lambda) =
\frac{1}{2\exp((\beta + L(\theta))/\lambda) - 1}$. -/
theorem ermFDROptimalDensity_jensenShannonGenDerivInv (L : M → ℝ) (lam beta : ℝ) (θ : M) :
    ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ =
      1 / (2 * Real.exp ((beta + L θ) / lam) - 1) := by
  rw [ermFDROptimalDensity_apply, jensenShannonGenDerivInv_apply, neg_div, neg_neg]

private lemma jensenShannon_density_meas_pos_deriv {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (hL_meas : Measurable L) (hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / lam < Real.log 2) :
    Measurable (ermFDROptimalDensity L jensenShannonGenDerivInv lam beta) ∧
      (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ) ∧
      (∀ᵐ θ ∂Q,
        jensenShannonGenDeriv (ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ) =
          -(beta + L θ) / lam) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ermFDROptimalDensity_def, jensenShannonGenDerivInv_def]; fun_prop
  · exact hu_lt.mono fun θ hθ ↦ by
      rw [ermFDROptimalDensity_apply]; exact jensenShannonGenDerivInv_pos_iff.mpr hθ
  · exact hu_lt.mono fun θ hθ ↦ by
      rw [ermFDROptimalDensity_apply]; exact jensenShannonGenDeriv_jensenShannonGenDerivInv hθ

private lemma abs_mul_log_add_one_div_two_mul_le {r : ℝ} (hr : 0 < r) :
    |r * Real.log ((r + 1) / (2 * r))| ≤ Real.log 2 * r + 1 := by
  have hr1 : 0 < r + 1 := by linarith
  have h2r : 0 < 2 * r := by linarith
  have hq_pos : 0 < (r + 1) / (2 * r) := div_pos hr1 h2r
  rcases le_or_gt 1 r with hr_ge | hr_lt
  · have hle1 : (r + 1) / (2 * r) ≤ 1 := by rw [div_le_one h2r]; linarith
    have hge_half : (2 : ℝ)⁻¹ ≤ (r + 1) / (2 * r) := by
      rw [inv_eq_one_div, div_le_div_iff₀ two_pos h2r]; linarith
    have hlog_ge : -Real.log 2 ≤ Real.log ((r + 1) / (2 * r)) := by
      rw [← Real.log_inv]; exact Real.log_le_log (by positivity) hge_half
    have habs : |Real.log ((r + 1) / (2 * r))| ≤ Real.log 2 :=
      abs_le.mpr ⟨hlog_ge, (Real.log_nonpos hq_pos.le hle1).trans (Real.log_nonneg one_le_two)⟩
    rw [abs_mul, abs_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left habs hr.le]
  · have hle_inv : (r + 1) / (2 * r) ≤ r⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ h2r hr]; nlinarith
    have hlog_nn : 0 ≤ Real.log ((r + 1) / (2 * r)) :=
      Real.log_nonneg ((one_le_div h2r).mpr (by linarith))
    have hlog_le : Real.log ((r + 1) / (2 * r)) ≤ r⁻¹ - 1 :=
      (Real.log_le_log hq_pos hle_inv).trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hr))
    rw [abs_of_nonneg (mul_nonneg hr.le hlog_nn)]
    have hmul : r * Real.log ((r + 1) / (2 * r)) ≤ r * (r⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog_le hr.le
    have hid : r * (r⁻¹ - 1) = 1 - r := by field_simp [hr.ne']
    linarith [mul_nonneg (Real.log_nonneg one_le_two) hr.le]

/-- **Automatic empirical-risk integrability for Jensen–Shannon ERM-$f$DR**: when
$-(\beta + L(\theta))/\lambda < \log 2$ $Q$-almost everywhere and the optimal Jensen–Shannon
density $r^\star(\theta) = \frac{1}{2\exp((\beta + L(\theta))/\lambda) - 1}$ is $Q$-integrable,
$L(\theta) r^\star(\theta)$ is bounded in norm by $(\lambda \log 2 + |\beta|) r^\star(\theta) +
\lambda$ and hence is automatically $Q$-integrable, yielding
`Integrable L (ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta)` with no a priori
boundedness or integrability assumption on $L$. -/
theorem integrable_risk_jensenShannon_optimalMeasure {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / lam < Real.log 2)
    (hr_int : Integrable (ermFDROptimalDensity L jensenShannonGenDerivInv lam beta) Q) :
    Integrable L (ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta) := by
  set Pstar := ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta
  set rstar := ermFDROptimalDensity L jensenShannonGenDerivInv lam beta
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := jensenShannon_density_meas_pos_deriv hL_meas hu_lt
  have hPstar_ac := ermFDROptimalMeasure_absolutelyContinuous Q L jensenShannonGenDerivInv lam beta
  have hPstar_sf : SigmaFinite Pstar := by
    dsimp only [Pstar]; rw [ermFDROptimalMeasure_def]; infer_instance
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le)
  have hdom_int : Integrable (fun θ ↦ (lam * Real.log 2 + |beta|) * rstar θ + lam) Q :=
    (hr_int.const_mul (lam * Real.log 2 + |beta|)).add (integrable_const lam)
  refine (integrable_rnDeriv_smul_iff hPstar_ac).mp ?_
  refine hdom_int.mono'
    ((Pstar.measurable_rnDeriv Q).ennreal_toReal.smul hL_meas).aestronglyMeasurable ?_
  filter_upwards [hrn, hr_pos, hfDeriv_eq] with θ hθ hrp hderiv
  dsimp only [Pstar, rstar] at hθ hrp hderiv ⊢
  set r := ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ
  have hr1 : 0 < r + 1 := by linarith
  have h2r : 0 < 2 * r := by linarith
  have hlog_eq : Real.log ((r + 1) / (2 * r)) = (beta + L θ) / lam := by
    rw [Real.log_div hr1.ne' h2r.ne']
    rw [jensenShannonGenDeriv_apply, neg_div] at hderiv
    linarith
  have hL_eq : L θ = lam * Real.log ((r + 1) / (2 * r)) - beta := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    rw [hlog_eq]; field_simp [hlam_ne]; ring
  rw [smul_eq_mul, hθ, Real.norm_eq_abs, hL_eq,
    show r * (lam * Real.log ((r + 1) / (2 * r)) - beta) =
      lam * (r * Real.log ((r + 1) / (2 * r))) - beta * r by ring]
  calc |lam * (r * Real.log ((r + 1) / (2 * r))) - beta * r|
      ≤ |lam * (r * Real.log ((r + 1) / (2 * r)))| + |beta * r| := abs_sub _ _
    _ = lam * |r * Real.log ((r + 1) / (2 * r))| + |beta| * r := by
        rw [abs_mul lam, abs_of_pos hlam, abs_mul beta, abs_of_pos hrp]
    _ ≤ lam * (Real.log 2 * r + 1) + |beta| * r := by
        gcongr; exact abs_mul_log_add_one_div_two_mul_le hrp
    _ = (lam * Real.log 2 + |beta|) * r + lam := by ring

/-- **Automatic unique global minimizer for Jensen–Shannon ERM-$f$DR regularization**: assumes only
$\lambda > 0$, measurability of $L$, $-(\beta + L(\theta))/\lambda < \log 2$ $Q$-almost
everywhere, and $\int r^\star\,\mathrm{d}Q = 1$, automatically deducing `Integrable rstar Q`,
`Integrable L Pstar`, and `Integrable (jensenShannonGen ∘ rnDeriv) Q`. -/
theorem ermFDROptimalMeasure_jensenShannon_isUniqueMinimizer_auto
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / lam < Real.log 2)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦
          ((ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta).rnDeriv Q θ).toReal)
        =ᵐ[Q] fun θ ↦ 1 / (2 * Real.exp ((beta + L θ) / lam) - 1)) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjective L jensenShannonGen Q lam
          (ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta) ≤
          ermFDRObjective L jensenShannonGen Q lam P ∧
        (ermFDRObjective L jensenShannonGen Q lam P =
          ermFDRObjective L jensenShannonGen Q lam
            (ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta)) := by
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  have hLPstar := integrable_risk_jensenShannon_optimalMeasure hlam hL_meas hu_lt hr_int
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := jensenShannon_density_meas_pos_deriv hL_meas hu_lt
  have hPstar_prob :
      IsProbabilityMeasure (ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta) :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int (hr_pos.mono fun _ h ↦ h.le) hr_norm
  have hfPstar : Integrable (fun θ ↦ jensenShannonGen
      ((ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta).rnDeriv Q θ).toReal) Q :=
    integrable_jensenShannonGen_rnDeriv _ Q
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam
    strictConvexOn_jensenShannonGen_Ici (fun _ hx ↦ hasDerivAt_jensenShannonGen hx) hr_meas
    hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  refine ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_jensenShannonGenDerivInv L lam beta θ), fun P hP hLP ↦ ?_⟩
  obtain ⟨_, _⟩ := mem_acProbSimplex_iff.mp hP
  exact hmin P hP hLP (integrable_jensenShannonGen_rnDeriv P Q)

/-- **Unique global minimizer for Jensen–Shannon ERM-$f$DR regularization**: when
$-(\beta + L(\theta))/\lambda < \log 2$ $Q$-almost everywhere and the density
$\frac{1}{2\exp((\beta + L(\theta))/\lambda) - 1}$ integrates to $1$, the optimal measure
$P_{Q, \boldsymbol{z}}^{(\mathrm{JS}, \lambda)}$ is the unique minimizer of the Jensen–Shannon
ERM-$f$DR objective over **all** $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P` (requiring
no $Q$-a.e. positivity of $\frac{\mathrm{d}P}{\mathrm{d}Q}$ nor a priori integrability of
$f \circ \frac{\mathrm{d}P}{\mathrm{d}Q}$). -/
theorem ermFDROptimalMeasure_jensenShannon_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / lam < Real.log 2)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦
          ((ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta).rnDeriv Q θ).toReal)
        =ᵐ[Q] fun θ ↦ 1 / (2 * Real.exp ((beta + L θ) / lam) - 1)) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjective L jensenShannonGen Q lam
          (ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta) ≤
          ermFDRObjective L jensenShannonGen Q lam P ∧
        (ermFDRObjective L jensenShannonGen Q lam P =
          ermFDRObjective L jensenShannonGen Q lam
            (ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta)) :=
  ermFDROptimalMeasure_jensenShannon_isUniqueMinimizer_auto hlam hL_meas hu_lt hr_norm

/-- **Automatic unconditional `EReal` unique minimizer for Jensen–Shannon ERM-$f$DR
regularization**: over all $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`, requiring only
$\lambda > 0$, measurability of $L$, $-(\beta + L(\theta))/\lambda < \log 2$ $Q$-a.e., and
$\int r^\star\,\mathrm{d}Q = 1$. -/
theorem ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer_auto
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / lam < Real.log 2)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ 1 / (2 * Real.exp ((beta + L θ) / lam) - 1)) ∧
      ermFDRObjectiveFDiv L jensenShannonGen Q lam Pstar =
        (ermFDRObjective L jensenShannonGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L jensenShannonGen Q lam Pstar ≤
          ermFDRObjectiveFDiv L jensenShannonGen Q lam P ∧
        (ermFDRObjectiveFDiv L jensenShannonGen Q lam P =
          ermFDRObjectiveFDiv L jensenShannonGen Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  have hLPstar := integrable_risk_jensenShannon_optimalMeasure hlam hL_meas hu_lt hr_int
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := jensenShannon_density_meas_pos_deriv hL_meas hu_lt
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int (hr_pos.mono fun _ h ↦ h.le) hr_norm
  have hfPstar : Integrable (fun θ ↦ jensenShannonGen (Pstar.rnDeriv Q θ).toReal) Q :=
    integrable_jensenShannonGen_rnDeriv Pstar Q
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam
    strictConvexOn_jensenShannonGen_Ici jensenShannonGen_one
    tendsto_jensenShannonGen_nhdsWithin_zero (fun _ hx ↦ hasDerivAt_jensenShannonGen hx)
    hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  have hrn := (toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (hr_pos.mono fun _ h ↦ h.le)).trans (Filter.Eventually.of_forall fun θ ↦
      ermFDROptimalDensity_jensenShannonGenDerivInv L lam beta θ)
  exact ⟨hmem, hrn, hobj_eq, hmin⟩

/-- **Unconditional `EReal` unique minimizer for Jensen–Shannon ERM-$f$DR regularization**: over
all $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`. -/
theorem ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / lam < Real.log 2)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ 1 / (2 * Real.exp ((beta + L θ) / lam) - 1)) ∧
      ermFDRObjectiveFDiv L jensenShannonGen Q lam Pstar =
        (ermFDRObjective L jensenShannonGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L jensenShannonGen Q lam Pstar ≤
          ermFDRObjectiveFDiv L jensenShannonGen Q lam P ∧
        (ermFDRObjectiveFDiv L jensenShannonGen Q lam P =
          ermFDRObjectiveFDiv L jensenShannonGen Q lam Pstar ↔ P = Pstar)) :=
  ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer_auto hlam hL_meas hu_lt hr_norm

/-- **Unconditional Lebesgue-integral unique minimizer for Jensen–Shannon ERM-$f$DR
regularization**: for any measurable $Q$-almost everywhere nonnegative empirical risk $L$ with
$-(\beta + L(\theta))/\lambda < \log 2$ $Q$-a.e. and $\int r^\star\,\mathrm{d}Q = 1$,
$P_{Q, \boldsymbol{z}}^{(\mathrm{JS}, \lambda)}$ uniquely minimizes `ermFDRObjectiveLIntegral`
over **all** $P \in \triangle_Q(\mathcal{M})$ with zero `Integrable L P`, `Integrable L Pstar`,
or `Integrable rstar Q` hypotheses. -/
theorem ermFDROptimalMeasure_jensenShannon_lintegral_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / lam < Real.log 2)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jensenShannonGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L jensenShannonGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ 1 / (2 * Real.exp ((beta + L θ) / lam) - 1)) ∧
      ermFDRObjectiveLIntegral L jensenShannonGen Q lam Pstar =
        (ermFDRObjective L jensenShannonGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L jensenShannonGen Q lam Pstar ≤
          ermFDRObjectiveLIntegral L jensenShannonGen Q lam P ∧
        (ermFDRObjectiveLIntegral L jensenShannonGen Q lam P =
          ermFDRObjectiveLIntegral L jensenShannonGen Q lam Pstar ↔ P = Pstar)) :=
  lintegral_isUniqueMinimizer_of_fDiv hlam hL_meas hL_nonneg
    (integrable_risk_jensenShannon_optimalMeasure hlam hL_meas hu_lt
      (integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm))
    (ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer_auto hlam hL_meas hu_lt hr_norm)

/-- **Continuous joint non-vacuity witness for Jensen–Shannon ERM-$f$DR regularization**: on
$[0, 1]$ with $Q = \mathrm{vol}|_{[0,1]}$, $L(\theta) = \theta^2$, and $\lambda = 1$, there exists
a normalizing multiplier $\beta \in [-3/5, 0]$ whose optimal measure $P^\star \neq Q$ strictly
beats $Q$ and uniquely minimizes `ermFDRObjectiveFDiv` over all $P \in \triangle_Q(\mathcal{M})$
with `Integrable L P`. -/
theorem ermFDROptimalMeasure_jensenShannon_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (1, 0))
    ∃ beta : ℝ,
      let Pstar : Measure ℝ := ermFDROptimalMeasure Q L jensenShannonGenDerivInv 1 beta
      IsProbabilityMeasure Q ∧ beta ∈ validBetaSet Q L jensenShannonGenDerivInv 1 ∧
        Pstar ∈ acProbSimplex Q ∧ Pstar ≠ Q ∧
        ermFDRObjective L jensenShannonGen Q 1 Pstar <
          ermFDRObjective L jensenShannonGen Q 1 Q ∧
        ermFDRObjectiveFDiv L jensenShannonGen Q 1 Pstar <
          ermFDRObjectiveFDiv L jensenShannonGen Q 1 Q := by
  intro Q L
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hL_meas : Measurable L := by rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]; fun_prop
  have hexp35 : Real.exp (3 / 5 : ℝ) < 2 := by
    have hexp1 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp (3 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (3 / 5 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow
  have hexp_neg : (1 / 2 : ℝ) < Real.exp (-3 / 5) := by
    rw [show (-3 / 5 : ℝ) = -(3 / 5) by ring, Real.exp_neg, one_div]
    exact (inv_lt_inv₀ two_pos (Real.exp_pos _)).mpr hexp35
  have hlog2 : (3 / 5 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr hexp35
  set Φ : ℝ → ℝ := fun t ↦ ∫ θ, ermFDROptimalDensity L jensenShannonGenDerivInv 1 t θ ∂Q
  have hΦ_cont : ContinuousOn Φ (Set.Icc (-3 / 5 : ℝ) 0) := by
    refine integral_ermFDROptimalDensity_continuousOn_Icc hL ?_
    rw [jensenShannonGenDerivInv_def]
    refine continuousOn_const.div (by fun_prop) fun u hu ↦ ?_
    linarith [Real.exp_le_exp.mpr (by linarith [(mem_Icc.mp hu).2] : (-3 / 5 : ℝ) ≤ -u)]
  have hΦ_int_of_ge : ∀ t : ℝ, (-3 / 5 : ℝ) ≤ t →
      Integrable (ermFDROptimalDensity L jensenShannonGenDerivInv 1 t) Q := fun t ht ↦ by
    have hcont :
        ContinuousOn (ermFDROptimalDensity L jensenShannonGenDerivInv 1 t) (Set.Icc 0 1) := by
      rw [show ermFDROptimalDensity L jensenShannonGenDerivInv 1 t =
          fun θ ↦ 1 / (2 * Real.exp (t + θ ^ 2) - 1) from funext fun θ ↦ by
        rw [ermFDROptimalDensity_jensenShannonGenDerivInv, hL θ, div_one]]
      refine continuousOn_const.div (by fun_prop) fun θ _ ↦ ?_
      linarith [Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ] : (-3 / 5 : ℝ) ≤ t + θ ^ 2)]
    exact hcont.integrableOn_Icc
  have hΦ_neg : 1 ≤ Φ (-3 / 5) := by
    have hpos_all : ∀ θ : ℝ, 0 < 2 * Real.exp (-3 / 5 + θ ^ 2) - 1 := fun θ ↦ by
      linarith [Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ] : (-3 / 5 : ℝ) ≤ -3 / 5 + θ ^ 2)]
    refine one_le_integral_of_ge_two_on_Icc_zero_half (hΦ_int_of_ge (-3 / 5) le_rfl)
      (fun θ _ ↦ by
        rw [ermFDROptimalDensity_jensenShannonGenDerivInv, hL θ, div_one]
        exact (one_div_pos.mpr (hpos_all θ)).le)
      fun θ hθ ↦ ?_
    rw [ermFDROptimalDensity_jensenShannonGenDerivInv, hL θ, div_one, le_div_iff₀ (hpos_all θ)]
    have h2 : (27 / 20 : ℝ) ≤ Real.exp (7 / 20) := by linarith [Real.add_one_le_exp (7 / 20 : ℝ)]
    have h3 : Real.exp (-7 / 20) ≤ 20 / 27 := by
      rw [show (-7 / 20 : ℝ) = -(7 / 20) by ring, Real.exp_neg]
      exact le_trans (inv_anti₀ (by positivity) h2) (by norm_num)
    linarith [Real.exp_le_exp.mpr (by nlinarith [hθ.1, hθ.2] : -3 / 5 + θ ^ 2 ≤ -7 / 20)]
  have hΦ_zero : Φ 0 ≤ 1 := by
    have hpt : ∀ᵐ θ ∂Q, ermFDROptimalDensity L jensenShannonGenDerivInv 1 0 θ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ _
      rw [ermFDROptimalDensity_jensenShannonGenDerivInv, hL θ, zero_add, div_one]
      have h1 : (1 : ℝ) ≤ Real.exp (θ ^ 2) := Real.one_le_exp (sq_nonneg θ)
      rw [div_le_one (by linarith)]; linarith
    calc Φ 0 ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
          integral_mono_ae (hΦ_int_of_ge 0 (by norm_num)) (integrable_const 1) hpt
      _ = 1 := by simp [Measure.real]
  obtain ⟨beta, hbeta_mem, hr_norm⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 / 5 : ℝ) ≤ 0) hΦ_cont ⟨hΦ_zero, hΦ_neg⟩
  refine ⟨beta, ?_⟩
  intro Pstar
  have hsupp : Q.support ⊆ Set.Icc (0 : ℝ) 1 :=
    (Measure.support_restrict_subset.trans Set.inter_subset_left).trans
      isClosed_Icc.closure_eq.subset
  have hu_lt_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) 1, -(beta + L θ) / 1 < Real.log 2 := fun θ _ ↦ by
    rw [hL θ]; linarith [hbeta_mem.1, sq_nonneg θ, hlog2]
  have hbeta : beta ∈ validBetaSet Q L jensenShannonGenDerivInv 1 := by
    rw [mem_validBetaSet_iff]; intro θ hθ
    exact jensenShannonGenDerivInv_pos_iff.mpr (hu_lt_Icc θ (hsupp hθ))
  have hu_lt : ∀ᵐ θ ∂Q, -(beta + L θ) / 1 < Real.log 2 :=
    (ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ hu_lt_Icc θ hθ
  obtain ⟨hmem, hrn_eq, hobj_eq, hmin⟩ :=
    ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer_auto zero_lt_one hL_meas hu_lt hr_norm
  have hr_anti :
      StrictAntiOn (fun θ : ℝ ↦ 1 / (2 * Real.exp ((beta + L θ) / 1) - 1)) (Set.Icc 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    dsimp only; rw [hL θ₁, hL θ₂, div_one, div_one]
    have h1_pos : 0 < 2 * Real.exp (beta + θ₁ ^ 2) - 1 := by
      have h := jensenShannonGenDerivInv_pos_iff.mpr (hu_lt_Icc θ₁ hθ₁)
      rw [jensenShannonGenDerivInv_apply, hL θ₁, div_one, neg_neg, one_div, inv_pos] at h
      exact h
    exact one_div_lt_one_div_of_lt h1_pos
      (by linarith [Real.exp_lt_exp.mpr (by nlinarith [hθ₁.1, hθ₂.1] : beta + θ₁ ^ 2 < beta +
        θ₂ ^ 2)])
  have hne : Pstar ≠ Q := ne_volume_restrict_Icc_of_strictAnti zero_lt_one hr_anti hrn_eq
  have hLQ : Integrable L Q := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  obtain ⟨hlt_real, hlt_fDiv⟩ :=
    objective_lt_of_fDiv_min jensenShannonGen_one hne hLQ hobj_eq hmin
  exact ⟨hQ_prob, hbeta, hmem, hne, hlt_real, hlt_fDiv⟩

end Papers.arxiv_2402_00501
