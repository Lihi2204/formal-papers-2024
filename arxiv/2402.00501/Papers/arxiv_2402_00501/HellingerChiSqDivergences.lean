module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v1), https://arxiv.org/abs/2402.00501v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2402_00501.Theorem1Corollaries

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hellinger and Pearson $\chi^2$ Divergence Examples for ERM-$f$DR

This module formalizes Subsections III-D4 and III-D6 of `arXiv:2402.00501v1`, deriving the
closed-form optimal Radon–Nikodym derivatives, canonical `InformationTheory.hellingerSq` and
`InformationTheory.chiSqDiv` bridges, unique minimizer theorems (including automatic risk and
divergence integrability variants without spurious `Integrable L Pstar`, `Integrable rstar Q`, or
`Integrable (f ∘ rnDeriv)` hypotheses, as well as unconditional `ermFDRObjectiveLIntegral`
optimality over all $P \in \triangle_Q(\mathcal{M})$), and continuous non-Dirac joint non-vacuity
witnesses, under standard Lean axioms.

## Main declarations

- **Hellinger divergence** (Section III-D4): `hellingerGen`, `hellingerGenDeriv`,
  `hellingerGenDerivInv`, `strictConvexOn_hellingerGen_Ici`, `strictConvexOn_hellingerGen_Ioi`,
  `hasDerivAt_hellingerGen`, `deriv_hellingerGen`, `strictMonoOn_hellingerGenDerivInv`,
  `hellingerGenDeriv_hellingerGenDerivInv`, `hellingerGenDerivInv_hellingerGenDeriv`,
  `integrable_hellingerGen_rnDeriv`, `ofReal_fDivergence_hellingerGen_eq_fDiv`,
  `ofReal_fDivergence_hellingerGen_eq_hellingerSq`, `fDivergence_hellingerGen_eq_hellingerSq`,
  `ermFDROptimalDensity_hellingerGenDerivInv`, `integrable_risk_hellinger_optimalMeasure`,
  `ermFDROptimalMeasure_hellinger_isUniqueMinimizer`,
  `ermFDROptimalMeasure_hellinger_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_hellinger_lintegral_isUniqueMinimizer`,
  `ermFDROptimalMeasure_hellinger_nonvacuity_continuous`.
- **Pearson $\chi^2$ divergence** (Section III-D6): `chiSqGen`, `chiSqGenDeriv`,
  `chiSqGenDerivInv`, `strictConvexOn_chiSqGen_Ici`, `strictConvexOn_chiSqGen_Ioi`,
  `hasDerivAt_chiSqGen`, `deriv_chiSqGen`, `strictMono_chiSqGenDerivInv`,
  `chiSqGenDerivInv_pos_iff`, `chiSqGenDeriv_chiSqGenDerivInv`,
  `chiSqGenDerivInv_chiSqGenDeriv`, `ofReal_fDivergence_chiSqGen_eq_chiSqDiv`,
  `fDivergence_chiSqGen_eq_toReal_chiSqDiv`, `ermFDROptimalDensity_chiSqGenDerivInv`,
  `integrable_chiSq_optimalMeasure_of_nonneg`, `ermFDROptimalMeasure_chiSq_isUniqueMinimizer`,
  `ermFDROptimalMeasure_chiSq_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_chiSq_lintegral_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_chiSq_nonvacuity_continuous`.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section III-D:
- Section III-D4 (Eqs. (15a)–(15b) `\label{Eq_f_Hell_s2}`):
  `hellingerGen`, `hellingerGenDeriv`, `hellingerGenDerivInv`, `hasDerivAt_hellingerGen`,
  `ermFDROptimalDensity_hellingerGenDerivInv`,
  `ermFDROptimalMeasure_hellinger_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_hellinger_lintegral_isUniqueMinimizer`.
- Section III-D6 (Eqs. (17a)–(17b) `\label{Eq_f_X2_s2}`):
  `chiSqGen`, `chiSqGenDeriv`, `chiSqGenDerivInv`, `hasDerivAt_chiSqGen`,
  `ermFDROptimalDensity_chiSqGenDerivInv`,
  `ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_chiSq_lintegral_isUniqueMinimizer_of_nonneg`.

## Formalization Notes

None.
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

/-! ### Section III-D4: Hellinger Divergence -/

/-- Generator $f(x) = (1 - \sqrt{x})^2$ of the Hellinger divergence. -/
noncomputable def hellingerGen (x : ℝ) : ℝ := (1 - √x) ^ 2

/-- Definitional formula for `hellingerGen`. -/
theorem hellingerGen_def : hellingerGen = fun x : ℝ ↦ (1 - √x) ^ 2 := by rfl

/-- Evaluation of `hellingerGen` at $x$. -/
@[simp, grind =]
theorem hellingerGen_apply (x : ℝ) : hellingerGen x = (1 - √x) ^ 2 := by rfl

/-- First derivative $\dot{f}(x) = 1 - \frac{1}{\sqrt{x}}$ of the Hellinger generator on
$(0, \infty)$. -/
noncomputable def hellingerGenDeriv (x : ℝ) : ℝ := 1 - 1 / √x

/-- Definitional formula for `hellingerGenDeriv`. -/
theorem hellingerGenDeriv_def : hellingerGenDeriv = fun x : ℝ ↦ 1 - 1 / √x := by rfl

/-- Evaluation of `hellingerGenDeriv` at $x$. -/
@[simp, grind =]
theorem hellingerGenDeriv_apply (x : ℝ) : hellingerGenDeriv x = 1 - 1 / √x := by rfl

/-- Inverse derivative $\dot{f}^{-1}(u) = (1 - u)^{-2}$ of the Hellinger generator on
$(-\infty, 1)$. -/
noncomputable def hellingerGenDerivInv (u : ℝ) : ℝ := (1 - u)⁻¹ ^ 2

/-- Definitional formula for `hellingerGenDerivInv`. -/
theorem hellingerGenDerivInv_def : hellingerGenDerivInv = fun u : ℝ ↦ (1 - u)⁻¹ ^ 2 := by rfl

/-- Evaluation of `hellingerGenDerivInv` at $u$. -/
@[simp, grind =]
theorem hellingerGenDerivInv_apply (u : ℝ) : hellingerGenDerivInv u = (1 - u)⁻¹ ^ 2 := by rfl

/-- At $x = 0$, the Hellinger generator evaluates to $1$. -/
theorem hellingerGen_zero : hellingerGen 0 = 1 := by simp [hellingerGen]

/-- Normalization of the Hellinger generator at $x = 1$: $f(1) = 0$. -/
theorem hellingerGen_one : hellingerGen 1 = 0 := by simp [hellingerGen]

/-- Right-continuity of `hellingerGen` at $0$. -/
theorem tendsto_hellingerGen_nhdsWithin_zero :
    Tendsto hellingerGen (𝓝[>] 0) (𝓝 (hellingerGen 0)) := by
  have hcont : Continuous hellingerGen := by rw [hellingerGen_def]; fun_prop
  exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- The Hellinger generator $f(x) = (1 - \sqrt{x})^2$ is strictly convex on $[0, \infty)$. -/
theorem strictConvexOn_hellingerGen_Ici : StrictConvexOn ℝ (Set.Ici 0) hellingerGen := by
  refine ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  rw [mem_Ici] at hx hy
  have hconc := strictConcaveOn_sqrt.2 hx hy hne ha hb hab
  simp only [smul_eq_mul] at hconc ⊢
  have hexp {z : ℝ} (hz : 0 ≤ z) : hellingerGen z = 1 - 2 * √z + z := by
    rw [hellingerGen_apply, sub_sq, Real.sq_sqrt hz]; ring
  rw [hexp (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)), hexp hx, hexp hy]
  linarith

/-- The Hellinger generator $f(x) = (1 - \sqrt{x})^2$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_hellingerGen_Ioi : StrictConvexOn ℝ (Set.Ioi 0) hellingerGen :=
  strictConvexOn_hellingerGen_Ici.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- For every $x > 0$, `hellingerGen` has derivative `hellingerGenDeriv x = 1 - 1 / √x` at $x$. -/
theorem hasDerivAt_hellingerGen {x : ℝ} (hx : 0 < x) :
    HasDerivAt hellingerGen (hellingerGenDeriv x) x := by
  rw [hellingerGen_def, hellingerGenDeriv_apply]
  have hsqrt : HasDerivAt (fun t : ℝ ↦ 1 - √t) (-(1 / (2 * √x))) x :=
    (Real.hasDerivAt_sqrt hx.ne').const_sub 1
  convert hsqrt.pow 2 using 1
  have hsq_pos : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hsq_pos]; ring

/-- Derivative formula $\dot{f}(x) = 1 - \frac{1}{\sqrt{x}}$ for the Hellinger generator on
$(0, \infty)$. -/
theorem deriv_hellingerGen {x : ℝ} (hx : 0 < x) : deriv hellingerGen x = hellingerGenDeriv x :=
  (hasDerivAt_hellingerGen hx).deriv

/-- The inverse derivative $\dot{f}^{-1}(u) = (1 - u)^{-2}$ is strictly increasing on
$(-\infty, 1)$. -/
theorem strictMonoOn_hellingerGenDerivInv : StrictMonoOn hellingerGenDerivInv (Set.Iio 1) := by
  intro u hu v hv huv
  rw [mem_Iio] at hu hv
  rw [hellingerGenDerivInv_apply, hellingerGenDerivInv_apply]
  exact pow_lt_pow_left₀ (inv_strictAnti₀ (sub_pos.mpr hv) (sub_lt_sub_left huv 1))
    (inv_nonneg.mpr (sub_pos.mpr hu).le) two_ne_zero

/-- Right-inverse identity $\dot{f}(\dot{f}^{-1}(u)) = u$ for $u < 1$. -/
theorem hellingerGenDeriv_hellingerGenDerivInv {u : ℝ} (hu : u < 1) :
    hellingerGenDeriv (hellingerGenDerivInv u) = u := by
  have hpos : 0 < (1 - u)⁻¹ := inv_pos.mpr (sub_pos.mpr hu)
  rw [hellingerGenDeriv_apply, hellingerGenDerivInv_apply, Real.sqrt_sq hpos.le, one_div, inv_inv,
    sub_sub_cancel]

/-- Left-inverse identity $\dot{f}^{-1}(\dot{f}(x)) = x$ for $x > 0$. -/
theorem hellingerGenDerivInv_hellingerGenDeriv {x : ℝ} (hx : 0 < x) :
    hellingerGenDerivInv (hellingerGenDeriv x) = x := by
  rw [hellingerGenDerivInv_apply, hellingerGenDeriv_apply, sub_sub_cancel, one_div, inv_inv,
    Real.sq_sqrt hx.le]

/-- For every $x \ge 0$, `hellingerGen x ≤ 1 + x`. -/
theorem hellingerGen_le_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : hellingerGen x ≤ 1 + x := by
  rw [hellingerGen_apply, sub_sq, Real.sq_sqrt hx]
  linarith [Real.sqrt_nonneg x]

/-- For any probability measures $P, Q$, $x \mapsto (1 - \sqrt{\frac{\mathrm{d}P}{\mathrm{d}Q}})^2$
is automatically $Q$-integrable (bounded above by $1 + \frac{\mathrm{d}P}{\mathrm{d}Q}$). -/
theorem integrable_hellingerGen_rnDeriv (P Q : Measure M)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Integrable (fun θ ↦ hellingerGen (P.rnDeriv Q θ).toReal) Q := by
  refine ((integrable_const (1 : ℝ)).add
    (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q))).mono' ?_ ?_
  · have hcont : Continuous hellingerGen := by rw [hellingerGen_def]; fun_prop
    exact (hcont.measurable.comp (P.measurable_rnDeriv Q).ennreal_toReal).aestronglyMeasurable
  · filter_upwards with θ
    rw [Real.norm_of_nonneg (by rw [hellingerGen_apply]; exact sq_nonneg _)]
    exact hellingerGen_le_one_add_of_nonneg ENNReal.toReal_nonneg

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence hellingerGen P Q` and
`InformationTheory.fDiv hellingerGen P Q`, assuming only $P \ll Q$. -/
theorem ofReal_fDivergence_hellingerGen_eq_fDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ENNReal.ofReal (fDivergence hellingerGen P Q) = InformationTheory.fDiv hellingerGen P Q :=
  ofReal_fDivergence_eq_fDiv_of_tendsto_zero hPQ strictConvexOn_hellingerGen_Ioi.convexOn
    hellingerGen_one tendsto_hellingerGen_nhdsWithin_zero (integrable_hellingerGen_rnDeriv P Q)

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence hellingerGen P Q` and
`ENNReal.ofReal (InformationTheory.hellingerSq P Q)` for $P \ll Q$. -/
theorem ofReal_fDivergence_hellingerGen_eq_hellingerSq {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ENNReal.ofReal (fDivergence hellingerGen P Q) =
      ENNReal.ofReal (InformationTheory.hellingerSq P Q) := by
  have hfun : hellingerGen = fun t : ℝ ↦ (√t - 1) ^ 2 := by
    ext t; rw [hellingerGen_apply]; ring
  rw [ofReal_fDivergence_hellingerGen_eq_fDiv hPQ, hfun,
    InformationTheory.fDiv_sqrt_sub_one_sq hPQ]

/-- Exact real equality `fDivergence hellingerGen P Q = InformationTheory.hellingerSq P Q` for
$P \ll Q$. -/
theorem fDivergence_hellingerGen_eq_hellingerSq {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDivergence hellingerGen P Q = InformationTheory.hellingerSq P Q := by
  have hnn₁ : 0 ≤ fDivergence hellingerGen P Q :=
    fDivergence_nonneg hPQ strictConvexOn_hellingerGen_Ici.convexOn hellingerGen_one
      (integrable_hellingerGen_rnDeriv P Q)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn₁ (InformationTheory.hellingerSq_nonneg P Q)).mp
    (ofReal_fDivergence_hellingerGen_eq_hellingerSq hPQ)

omit [MeasurableSpace M] in
/-- Closed-form optimal Radon–Nikodym density for Hellinger ERM-$f$DR regularization:
$\dot{f}^{-1}(-(\beta + L(\theta))/\lambda) = (\frac{\lambda}{\beta + \lambda + L(\theta)})^2$ for
$\lambda > 0$. -/
theorem ermFDROptimalDensity_hellingerGenDerivInv (L : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (beta : ℝ) (θ : M) :
    ermFDROptimalDensity L hellingerGenDerivInv lam beta θ =
      (lam / (beta + lam + L θ)) ^ 2 := by
  rw [ermFDROptimalDensity_apply, hellingerGenDerivInv_apply]
  congr 1
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hsub : 1 - -(beta + L θ) / lam = (beta + lam + L θ) / lam := by
    field_simp [hlam_ne]; ring
  rw [hsub, inv_div]

private lemma hellinger_density_meas_pos_deriv {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + lam + L θ) :
    Measurable (ermFDROptimalDensity L hellingerGenDerivInv lam beta) ∧
      (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L hellingerGenDerivInv lam beta θ) ∧
      (∀ᵐ θ ∂Q,
        hellingerGenDeriv (ermFDROptimalDensity L hellingerGenDerivInv lam beta θ) =
          -(beta + L θ) / lam) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ermFDROptimalDensity_def, hellingerGenDerivInv_def]; fun_prop
  · filter_upwards [hdenom_pos] with θ hθ
    rw [ermFDROptimalDensity_hellingerGenDerivInv L hlam]; exact sq_pos_of_pos (div_pos hlam hθ)
  · filter_upwards [hdenom_pos] with θ hθ
    have hu_lt : -(beta + L θ) / lam < 1 := by rw [div_lt_iff₀ hlam]; linarith
    rw [ermFDROptimalDensity_apply]; exact hellingerGenDeriv_hellingerGenDerivInv hu_lt

/-- **Automatic empirical-risk integrability for Hellinger ERM-$f$DR**: when
$\beta + \lambda + L(\theta) > 0$ $Q$-almost everywhere and the optimal Hellinger density
$r^\star(\theta) = (\frac{\lambda}{\beta + \lambda + L(\theta)})^2$ is $Q$-integrable,
$L(\theta) r^\star(\theta) = \lambda \sqrt{r^\star(\theta)} - (\beta + \lambda) r^\star(\theta)$
is automatically $Q$-integrable (since $0 \le \sqrt{r^\star} \le 1 + r^\star$), yielding
`Integrable L (ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta)` with no a priori
boundedness or integrability assumption on $L$. -/
theorem integrable_risk_hellinger_optimalMeasure {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + lam + L θ)
    (hr_int : Integrable (ermFDROptimalDensity L hellingerGenDerivInv lam beta) Q) :
    Integrable L (ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta) := by
  set Pstar := ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta
  set rstar := ermFDROptimalDensity L hellingerGenDerivInv lam beta
  obtain ⟨hr_meas, hr_pos, _⟩ := hellinger_density_meas_pos_deriv hlam hL_meas hdenom_pos
  have hPstar_ac := ermFDROptimalMeasure_absolutelyContinuous Q L hellingerGenDerivInv lam beta
  have hPstar_sf : SigmaFinite Pstar := by
    dsimp only [Pstar]; rw [ermFDROptimalMeasure_def]; infer_instance
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le)
  have hsqrt_int : Integrable (fun θ ↦ √(rstar θ)) Q := by
    refine ((integrable_const (1 : ℝ)).add hr_int).mono'
      (Real.continuous_sqrt.measurable.comp hr_meas).aestronglyMeasurable ?_
    filter_upwards [hr_pos] with θ hpos
    dsimp only [rstar] at hpos ⊢
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    have hsq : 0 ≤ (1 - √(ermFDROptimalDensity L hellingerGenDerivInv lam beta θ)) ^ 2 :=
      sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hpos.le] at hsq
    linarith [Real.sqrt_nonneg (ermFDROptimalDensity L hellingerGenDerivInv lam beta θ)]
  have hcomb_int : Integrable (fun θ ↦ lam * √(rstar θ) - (beta + lam) * rstar θ) Q :=
    (hsqrt_int.const_mul lam).sub (hr_int.const_mul (beta + lam))
  have hae_eq : (fun θ ↦ (Pstar.rnDeriv Q θ).toReal • L θ) =ᵐ[Q]
      fun θ ↦ lam * √(rstar θ) - (beta + lam) * rstar θ := by
    filter_upwards [hrn, hdenom_pos] with θ hθ hden
    dsimp only [Pstar, rstar] at hθ ⊢
    rw [smul_eq_mul, hθ, ermFDROptimalDensity_hellingerGenDerivInv L hlam beta θ,
      Real.sqrt_sq (div_pos hlam hden).le]
    have hden_ne : beta + lam + L θ ≠ 0 := hden.ne'
    field_simp [hden_ne]; ring
  exact (integrable_rnDeriv_smul_iff hPstar_ac).mp (hcomb_int.congr hae_eq.symm)

/-- **Unique global minimizer for Hellinger ERM-$f$DR regularization**: when
$\lambda > 0$, $L$ is measurable, $\beta + \lambda + L(\theta) > 0$ $Q$-almost everywhere, and
$\int r^\star\,\mathrm{d}Q = 1$, the optimal measure
$P_{Q, \boldsymbol{z}}^{(\mathrm{Hell}, \lambda)}$ is the unique minimizer of the Hellinger
ERM-$f$DR objective over all $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P` (automatically
deducing `Integrable rstar Q`, `Integrable L Pstar`, and `Integrable (hellingerGen ∘ rnDeriv) Q`).
-/
theorem ermFDROptimalMeasure_hellinger_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + lam + L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta).rnDeriv Q θ).toReal)
        =ᵐ[Q] fun θ ↦ (lam / (beta + lam + L θ)) ^ 2) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjective L hellingerGen Q lam
          (ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta) ≤
          ermFDRObjective L hellingerGen Q lam P ∧
        (ermFDRObjective L hellingerGen Q lam P =
          ermFDRObjective L hellingerGen Q lam
            (ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta)) := by
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  have hLPstar := integrable_risk_hellinger_optimalMeasure hlam hL_meas hdenom_pos hr_int
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := hellinger_density_meas_pos_deriv hlam hL_meas hdenom_pos
  have hPstar_prob :
      IsProbabilityMeasure (ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta) :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int (hr_pos.mono fun _ h ↦ h.le) hr_norm
  have hfPstar : Integrable (fun θ ↦ hellingerGen
      ((ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta).rnDeriv Q θ).toReal) Q :=
    integrable_hellingerGen_rnDeriv _ Q
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam
    strictConvexOn_hellingerGen_Ici (fun _ hx ↦ hasDerivAt_hellingerGen hx) hr_meas hr_int hr_pos
    hr_norm hfDeriv_eq hLPstar hfPstar
  refine ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_hellingerGenDerivInv L hlam beta θ), fun P hP hLP ↦ ?_⟩
  obtain ⟨_, _⟩ := mem_acProbSimplex_iff.mp hP
  exact hmin P hP hLP (integrable_hellingerGen_rnDeriv P Q)

/-- **Unconditional `EReal` unique minimizer for Hellinger ERM-$f$DR regularization**: over all
$P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`, requiring only $\lambda > 0$,
measurability of $L$, $\beta + \lambda + L(\theta) > 0$ $Q$-a.e., and
$\int r^\star\,\mathrm{d}Q = 1$. -/
theorem ermFDROptimalMeasure_hellinger_fDiv_isUniqueMinimizer {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + lam + L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ (lam / (beta + lam + L θ)) ^ 2) ∧
      ermFDRObjectiveFDiv L hellingerGen Q lam Pstar =
        (ermFDRObjective L hellingerGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L hellingerGen Q lam Pstar ≤
          ermFDRObjectiveFDiv L hellingerGen Q lam P ∧
        (ermFDRObjectiveFDiv L hellingerGen Q lam P =
          ermFDRObjectiveFDiv L hellingerGen Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  have hLPstar := integrable_risk_hellinger_optimalMeasure hlam hL_meas hdenom_pos hr_int
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := hellinger_density_meas_pos_deriv hlam hL_meas hdenom_pos
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int (hr_pos.mono fun _ h ↦ h.le) hr_norm
  have hfPstar : Integrable (fun θ ↦ hellingerGen (Pstar.rnDeriv Q θ).toReal) Q :=
    integrable_hellingerGen_rnDeriv Pstar Q
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam
    strictConvexOn_hellingerGen_Ici hellingerGen_one tendsto_hellingerGen_nhdsWithin_zero
    (fun _ hx ↦ hasDerivAt_hellingerGen hx) hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar
    hfPstar
  have hrn := (toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (hr_pos.mono fun _ h ↦ h.le)).trans (Filter.Eventually.of_forall fun θ ↦
      ermFDROptimalDensity_hellingerGenDerivInv L hlam beta θ)
  exact ⟨hmem, hrn, hobj_eq, hmin⟩

/-- **Unconditional Lebesgue-integral unique minimizer for Hellinger ERM-$f$DR regularization**:
for any measurable $Q$-almost everywhere nonnegative empirical risk $L$ with
$\beta + \lambda + L(\theta) > 0$ $Q$-a.e. and $\int r^\star\,\mathrm{d}Q = 1$,
$P_{Q, \boldsymbol{z}}^{(\mathrm{Hell}, \lambda)}$ uniquely minimizes `ermFDRObjectiveLIntegral`
over **all** $P \in \triangle_Q(\mathcal{M})$ with zero `Integrable L P` or `Integrable L Pstar`
hypotheses. -/
theorem ermFDROptimalMeasure_hellinger_lintegral_isUniqueMinimizer {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + lam + L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L hellingerGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ (lam / (beta + lam + L θ)) ^ 2) ∧
      ermFDRObjectiveLIntegral L hellingerGen Q lam Pstar =
        (ermFDRObjective L hellingerGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L hellingerGen Q lam Pstar ≤
          ermFDRObjectiveLIntegral L hellingerGen Q lam P ∧
        (ermFDRObjectiveLIntegral L hellingerGen Q lam P =
          ermFDRObjectiveLIntegral L hellingerGen Q lam Pstar ↔ P = Pstar)) :=
  lintegral_isUniqueMinimizer_of_fDiv hlam hL_meas hL_nonneg
    (integrable_risk_hellinger_optimalMeasure hlam hL_meas hdenom_pos
      (integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm))
    (ermFDROptimalMeasure_hellinger_fDiv_isUniqueMinimizer hlam hL_meas hdenom_pos hr_norm)

/-- **Continuous joint non-vacuity witness for Hellinger ERM-$f$DR regularization**: on $[0, 1]$
with $Q = \mathrm{vol}|_{[0,1]}$, $L(\theta) = \theta^2$, and $\lambda = 1$, there exists a
normalizing multiplier $\beta \in [-3/4, 0]$ whose optimal measure $P^\star \neq Q$ strictly beats
$Q$ and uniquely minimizes `ermFDRObjectiveFDiv` over all $P \in \triangle_Q(\mathcal{M})$ with
`Integrable L P`. -/
theorem ermFDROptimalMeasure_hellinger_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (1, 0))
    ∃ beta : ℝ,
      let Pstar : Measure ℝ := ermFDROptimalMeasure Q L hellingerGenDerivInv 1 beta
      IsProbabilityMeasure Q ∧ beta ∈ validBetaSet Q L hellingerGenDerivInv 1 ∧
        Pstar ∈ acProbSimplex Q ∧ Pstar ≠ Q ∧
        ermFDRObjective L hellingerGen Q 1 Pstar < ermFDRObjective L hellingerGen Q 1 Q ∧
        ermFDRObjectiveFDiv L hellingerGen Q 1 Pstar <
          ermFDRObjectiveFDiv L hellingerGen Q 1 Q := by
  intro Q L
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hL_meas : Measurable L := by rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]; fun_prop
  set Φ : ℝ → ℝ := fun t ↦ ∫ θ, ermFDROptimalDensity L hellingerGenDerivInv 1 t θ ∂Q
  have hΦ_cont : ContinuousOn Φ (Set.Icc (-3 / 4 : ℝ) 0) := by
    refine integral_ermFDROptimalDensity_continuousOn_Icc hL ?_
    rw [hellingerGenDerivInv_def]
    exact (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ by linarith [(mem_Icc.mp hu).2]).pow 2
  have hΦ_int_of_ge : ∀ t : ℝ, (-3 / 4 : ℝ) ≤ t →
      Integrable (ermFDROptimalDensity L hellingerGenDerivInv 1 t) Q := fun t ht ↦ by
    have hcont : ContinuousOn (ermFDROptimalDensity L hellingerGenDerivInv 1 t) (Set.Icc 0 1) := by
      rw [show ermFDROptimalDensity L hellingerGenDerivInv 1 t =
          fun θ ↦ (1 / (t + 1 + θ ^ 2)) ^ 2 from
        funext fun θ ↦ by rw [ermFDROptimalDensity_hellingerGenDerivInv L zero_lt_one, hL θ]]
      exact (continuousOn_const.div (by fun_prop) fun θ _ ↦ by nlinarith [sq_nonneg θ]).pow 2
    exact hcont.integrableOn_Icc
  have hΦ_neg : 1 ≤ Φ (-3 / 4) := by
    refine one_le_integral_of_ge_two_on_Icc_zero_half (hΦ_int_of_ge (-3 / 4) le_rfl)
      (fun θ _ ↦ by rw [ermFDROptimalDensity_apply, hellingerGenDerivInv_apply]; positivity)
      fun θ hθ ↦ ?_
    rw [ermFDROptimalDensity_hellingerGenDerivInv L zero_lt_one, hL θ]
    have hpos : 0 < (-3 / 4 : ℝ) + 1 + θ ^ 2 := by nlinarith [hθ.1, hθ.2]
    have h2 : (2 : ℝ) ≤ 1 / ((-3 / 4 : ℝ) + 1 + θ ^ 2) := by
      rw [le_div_iff₀ hpos]; nlinarith [hθ.1, hθ.2]
    nlinarith
  have hΦ_zero : Φ 0 ≤ 1 := by
    have hpt : ∀ᵐ θ ∂Q, ermFDROptimalDensity L hellingerGenDerivInv 1 0 θ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ _
      rw [ermFDROptimalDensity_hellingerGenDerivInv L zero_lt_one, hL θ]
      have hdiv1 : 1 / ((0 : ℝ) + 1 + θ ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith [sq_nonneg θ]) (by positivity)
      have hdiv0 : 0 ≤ 1 / ((0 : ℝ) + 1 + θ ^ 2) := by positivity
      nlinarith
    calc Φ 0 ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
          integral_mono_ae (hΦ_int_of_ge 0 (by norm_num)) (integrable_const 1) hpt
      _ = 1 := by simp [Measure.real]
  obtain ⟨beta, hbeta_mem, hr_norm⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 / 4 : ℝ) ≤ 0) hΦ_cont ⟨hΦ_zero, hΦ_neg⟩
  refine ⟨beta, ?_⟩
  intro Pstar
  have hsupp : Q.support ⊆ Set.Icc (0 : ℝ) 1 :=
    (Measure.support_restrict_subset.trans Set.inter_subset_left).trans
      isClosed_Icc.closure_eq.subset
  have hdenom_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < beta + 1 + L θ := fun θ _ ↦ by
    rw [hL θ]; nlinarith [hbeta_mem.1, sq_nonneg θ]
  have hbeta : beta ∈ validBetaSet Q L hellingerGenDerivInv 1 := by
    rw [mem_validBetaSet_iff]; intro θ hθ
    rw [hellingerGenDerivInv_apply]
    exact sq_pos_of_pos (inv_pos.mpr (by linarith [hdenom_Icc θ (hsupp hθ)]))
  have hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + 1 + L θ :=
    (ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ hdenom_Icc θ hθ
  obtain ⟨hmem, hrn_eq, hobj_eq, hmin⟩ := ermFDROptimalMeasure_hellinger_fDiv_isUniqueMinimizer
    zero_lt_one hL_meas hdenom_pos hr_norm
  have hr_anti : StrictAntiOn (fun θ : ℝ ↦ (1 / (beta + 1 + L θ)) ^ 2) (Set.Icc 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    rw [mem_Icc] at hθ₁ hθ₂
    have hb1 : -3 / 4 ≤ beta := (mem_Icc.mp hbeta_mem).1
    dsimp only; rw [hL θ₁, hL θ₂]
    have hdiv : 1 / (beta + 1 + θ₂ ^ 2) < 1 / (beta + 1 + θ₁ ^ 2) :=
      one_div_lt_one_div_of_lt (by linarith [sq_nonneg θ₁])
        (add_lt_add_right (sq_lt_sq' (by linarith) hlt) (beta + 1))
    exact pow_lt_pow_left₀ hdiv (div_nonneg zero_le_one (by linarith [sq_nonneg θ₂])) two_ne_zero
  have hne : Pstar ≠ Q := ne_volume_restrict_Icc_of_strictAnti zero_lt_one hr_anti hrn_eq
  have hLQ : Integrable L Q := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  obtain ⟨hlt_real, hlt_fDiv⟩ := objective_lt_of_fDiv_min hellingerGen_one hne hLQ hobj_eq hmin
  exact ⟨hQ_prob, hbeta, hmem, hne, hlt_real, hlt_fDiv⟩

/-! ### Section III-D6: Pearson $\chi^2$ Divergence -/

/-- Generator $f(x) = (x - 1)^2$ of the Pearson $\chi^2$ divergence. -/
def chiSqGen (x : ℝ) : ℝ := (x - 1) ^ 2

/-- Definitional formula for `chiSqGen`. -/
theorem chiSqGen_def : chiSqGen = fun x : ℝ ↦ (x - 1) ^ 2 := by rfl

/-- Evaluation of `chiSqGen` at $x$. -/
@[simp, grind =]
theorem chiSqGen_apply (x : ℝ) : chiSqGen x = (x - 1) ^ 2 := by rfl

/-- First derivative $\dot{f}(x) = 2(x - 1)$ of the $\chi^2$ divergence generator. -/
def chiSqGenDeriv (x : ℝ) : ℝ := 2 * (x - 1)

/-- Definitional formula for `chiSqGenDeriv`. -/
theorem chiSqGenDeriv_def : chiSqGenDeriv = fun x : ℝ ↦ 2 * (x - 1) := by rfl

/-- Evaluation of `chiSqGenDeriv` at $x$. -/
@[simp, grind =]
theorem chiSqGenDeriv_apply (x : ℝ) : chiSqGenDeriv x = 2 * (x - 1) := by rfl

/-- Inverse derivative $\dot{f}^{-1}(u) = 1 + \frac{u}{2}$ of the $\chi^2$ divergence generator. -/
noncomputable def chiSqGenDerivInv (u : ℝ) : ℝ := 1 + u / 2

/-- Definitional formula for `chiSqGenDerivInv`. -/
theorem chiSqGenDerivInv_def : chiSqGenDerivInv = fun u : ℝ ↦ 1 + u / 2 := by rfl

/-- Evaluation of `chiSqGenDerivInv` at $u$. -/
@[simp, grind =]
theorem chiSqGenDerivInv_apply (u : ℝ) : chiSqGenDerivInv u = 1 + u / 2 := by rfl

/-- At $x = 0$, the $\chi^2$ divergence generator evaluates to $1$. -/
theorem chiSqGen_zero : chiSqGen 0 = 1 := by norm_num [chiSqGen]

/-- Normalization of the $\chi^2$ divergence generator at $x = 1$: $f(1) = 0$. -/
theorem chiSqGen_one : chiSqGen 1 = 0 := by norm_num [chiSqGen]

/-- Right-continuity of `chiSqGen` at $0$. -/
theorem tendsto_chiSqGen_nhdsWithin_zero : Tendsto chiSqGen (𝓝[>] 0) (𝓝 (chiSqGen 0)) := by
  have hcont : Continuous chiSqGen := by rw [chiSqGen_def]; fun_prop
  exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- For every $x \in \mathbb{R}$, `chiSqGen` has derivative `chiSqGenDeriv x = 2 * (x - 1)` at $x$.
-/
theorem hasDerivAt_chiSqGen (x : ℝ) : HasDerivAt chiSqGen (chiSqGenDeriv x) x := by
  rw [chiSqGen_def, chiSqGenDeriv_apply,
    show (2 * (x - 1) : ℝ) = ↑(2 : ℕ) * (id x - 1) ^ (2 - 1) * 1 by simp only [id_eq]; ring]
  exact ((hasDerivAt_id x).sub_const 1).pow 2

/-- Derivative formula $\dot{f}(x) = 2(x - 1)$ for the $\chi^2$ divergence generator. -/
theorem deriv_chiSqGen (x : ℝ) : deriv chiSqGen x = chiSqGenDeriv x :=
  (hasDerivAt_chiSqGen x).deriv

/-- The Pearson $\chi^2$ generator $f(x) = (x - 1)^2$ is strictly convex on $[0, \infty)$. -/
theorem strictConvexOn_chiSqGen_Ici : StrictConvexOn ℝ (Set.Ici 0) chiSqGen := by
  have huniv : StrictConvexOn ℝ Set.univ chiSqGen := by
    refine StrictMono.strictConvexOn_univ_of_deriv (by rw [chiSqGen_def]; fun_prop) ?_
    intro x y hxy
    rw [deriv_chiSqGen x, deriv_chiSqGen y, chiSqGenDeriv_apply, chiSqGenDeriv_apply]; linarith
  exact huniv.subset (Set.subset_univ _) (convex_Ici 0)

/-- The Pearson $\chi^2$ generator $f(x) = (x - 1)^2$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_chiSqGen_Ioi : StrictConvexOn ℝ (Set.Ioi 0) chiSqGen :=
  strictConvexOn_chiSqGen_Ici.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- The inverse derivative $\dot{f}^{-1}(u) = 1 + \frac{u}{2}$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_chiSqGenDerivInv : StrictMono chiSqGenDerivInv := fun _ _ huv ↦ by
  rw [chiSqGenDerivInv_apply, chiSqGenDerivInv_apply]; linarith

/-- Positivity characterization for `chiSqGenDerivInv`: $\dot{f}^{-1}(u) > 0 \iff -2 < u$. -/
theorem chiSqGenDerivInv_pos_iff {u : ℝ} : 0 < chiSqGenDerivInv u ↔ -2 < u := by
  rw [chiSqGenDerivInv_apply]; constructor <;> intro h <;> linarith

/-- Right-inverse identity $\dot{f}(\dot{f}^{-1}(u)) = u$ for all $u \in \mathbb{R}$. -/
theorem chiSqGenDeriv_chiSqGenDerivInv (u : ℝ) :
    chiSqGenDeriv (chiSqGenDerivInv u) = u := by
  rw [chiSqGenDeriv_apply, chiSqGenDerivInv_apply]; ring

/-- Left-inverse identity $\dot{f}^{-1}(\dot{f}(x)) = x$ for all $x \in \mathbb{R}$. -/
theorem chiSqGenDerivInv_chiSqGenDeriv (x : ℝ) :
    chiSqGenDerivInv (chiSqGenDeriv x) = x := by
  rw [chiSqGenDerivInv_apply, chiSqGenDeriv_apply]; ring

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence chiSqGen P Q` and
`InformationTheory.chiSqDiv P Q` for $P \ll Q$ with $Q$-integrable `chiSqGen ∘ rnDeriv`. -/
theorem ofReal_fDivergence_chiSqGen_eq_chiSqDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun θ ↦ chiSqGen (P.rnDeriv Q θ).toReal) Q) :
    ENNReal.ofReal (fDivergence chiSqGen P Q) = InformationTheory.chiSqDiv P Q := by
  rw [ofReal_fDivergence_eq_fDiv_of_tendsto_zero hPQ strictConvexOn_chiSqGen_Ioi.convexOn
    chiSqGen_one tendsto_chiSqGen_nhdsWithin_zero hint, chiSqGen_def,
    InformationTheory.fDiv_sub_one_sq]

/-- Exact real bridge `fDivergence chiSqGen P Q = (InformationTheory.chiSqDiv P Q).toReal` for
$P \ll Q$ with $Q$-integrable `chiSqGen ∘ rnDeriv`. -/
theorem fDivergence_chiSqGen_eq_toReal_chiSqDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun θ ↦ chiSqGen (P.rnDeriv Q θ).toReal) Q) :
    fDivergence chiSqGen P Q = (InformationTheory.chiSqDiv P Q).toReal := by
  rw [fDivergence_eq_toReal_fDiv_of_tendsto_zero hPQ strictConvexOn_chiSqGen_Ioi.convexOn
    chiSqGen_one tendsto_chiSqGen_nhdsWithin_zero hint, chiSqGen_def,
    InformationTheory.fDiv_sub_one_sq]

omit [MeasurableSpace M] in
/-- Closed-form optimal Radon–Nikodym density for Pearson $\chi^2$ ERM-$f$DR regularization:
$\dot{f}^{-1}(-(\beta + L(\theta))/\lambda) = \frac{2\lambda - \beta - L(\theta)}{2\lambda}$ for
$\lambda > 0$. -/
theorem ermFDROptimalDensity_chiSqGenDerivInv (L : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (beta : ℝ) (θ : M) :
    ermFDROptimalDensity L chiSqGenDerivInv lam beta θ =
      (2 * lam - beta - L θ) / (2 * lam) := by
  rw [ermFDROptimalDensity_apply, chiSqGenDerivInv_apply]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]; ring

private lemma chiSq_density_meas_pos_deriv {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hnum_pos : ∀ᵐ θ ∂Q, 0 < 2 * lam - beta - L θ) :
    Measurable (ermFDROptimalDensity L chiSqGenDerivInv lam beta) ∧
      (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L chiSqGenDerivInv lam beta θ) ∧
      (∀ᵐ θ ∂Q,
        chiSqGenDeriv (ermFDROptimalDensity L chiSqGenDerivInv lam beta θ) =
          -(beta + L θ) / lam) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ermFDROptimalDensity_def, chiSqGenDerivInv_def]; fun_prop
  · filter_upwards [hnum_pos] with θ hθ
    rw [ermFDROptimalDensity_chiSqGenDerivInv L hlam]; exact div_pos hθ (by linarith)
  · exact Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact chiSqGenDeriv_chiSqGenDerivInv _

/-- **Automatic risk, density, and $\chi^2$-divergence integrability for nonnegative empirical
risks**: when $0 \le L(\theta)$ and $2\lambda - \beta - L(\theta) > 0$ $Q$-almost everywhere,
we have $0 \le L(\theta) < 2\lambda - \beta$ $Q$-almost everywhere, so $L \in L^1(Q)$,
$r^\star \in L^1(Q)$, $L \in L^1(P^\star)$, and
$\chi^2 \circ \frac{\mathrm{d}P^\star}{\mathrm{d}Q} \in L^1(Q)$ all hold automatically. -/
theorem integrable_chiSq_optimalMeasure_of_nonneg {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) (hnum_pos : ∀ᵐ θ ∂Q, 0 < 2 * lam - beta - L θ) :
    Integrable L Q ∧
      Integrable (ermFDROptimalDensity L chiSqGenDerivInv lam beta) Q ∧
      Integrable L (ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta) ∧
      Integrable (fun θ ↦
        chiSqGen ((ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta).rnDeriv Q θ).toReal) Q := by
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := chiSq_density_meas_pos_deriv hlam hL_meas hnum_pos
  have hLQ : Integrable L Q := by
    refine (integrable_const (2 * lam - beta)).mono' hL_meas.aestronglyMeasurable ?_
    filter_upwards [hL_nonneg, hnum_pos] with θ h0 hpos
    rw [Real.norm_of_nonneg h0]; linarith
  have hr_int : Integrable (ermFDROptimalDensity L chiSqGenDerivInv lam beta) Q := by
    refine (integrable_const ((2 * lam - beta) / (2 * lam))).mono'
      hr_meas.aestronglyMeasurable ?_
    filter_upwards [hr_pos, hL_nonneg] with θ hpos h0
    rw [Real.norm_of_nonneg hpos.le, ermFDROptimalDensity_chiSqGenDerivInv L hlam]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_integrable_risk hlam
    strictConvexOn_chiSqGen_Ioi.convexOn chiSqGen_one (fun x _ ↦ hasDerivAt_chiSqGen x)
    hL_nonneg hLQ hr_meas hr_int hr_pos hfDeriv_eq
  exact ⟨hLQ, hr_int, hLPstar, hfPstar⟩

/-- **Unique global minimizer for Pearson $\chi^2$ ERM-$f$DR regularization**: when
$2\lambda - \beta - L(\theta) > 0$ $Q$-almost everywhere and the density
$\frac{2\lambda - \beta - L(\theta)}{2\lambda}$ integrates to $1$, the optimal measure
$P_{Q, \boldsymbol{z}}^{(\chi^2, \lambda)}$ is the unique minimizer of the $\chi^2$-regularized
ERM-$f$DR objective over $\triangle_Q(\mathcal{M})$. -/
theorem ermFDROptimalMeasure_chiSq_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hnum_pos : ∀ᵐ θ ∂Q, 0 < 2 * lam - beta - L θ)
    (hr_int : Integrable (ermFDROptimalDensity L chiSqGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L chiSqGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ chiSqGen ((ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta).rnDeriv Q θ).toReal)
      Q) :
    ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta).rnDeriv Q θ).toReal)
        =ᵐ[Q] fun θ ↦ (2 * lam - beta - L θ) / (2 * lam)) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ chiSqGen (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L chiSqGen Q lam (ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta) ≤
          ermFDRObjective L chiSqGen Q lam P ∧
        (ermFDRObjective L chiSqGen Q lam P =
          ermFDRObjective L chiSqGen Q lam (ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta)) := by
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := chiSq_density_meas_pos_deriv hlam hL_meas hnum_pos
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam
    strictConvexOn_chiSqGen_Ici (fun x _ ↦ hasDerivAt_chiSqGen x) hr_meas hr_int hr_pos hr_norm
    hfDeriv_eq hLPstar hfPstar
  refine ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_chiSqGenDerivInv L hlam beta θ), hmin⟩

/-- **Unique global minimizer for Pearson $\chi^2$ ERM-$f$DR under nonnegative empirical risk**:
assumes only $\lambda > 0$, measurability and $Q$-a.e. nonnegativity of $L$,
$2\lambda - \beta - L(\theta) > 0$ $Q$-a.e., and $\int r^\star\,\mathrm{d}Q = 1$, automatically
deducing `hr_int`, `hLPstar`, and `hfPstar`. -/
theorem ermFDROptimalMeasure_chiSq_isUniqueMinimizer_of_nonneg {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hnum_pos : ∀ᵐ θ ∂Q, 0 < 2 * lam - beta - L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L chiSqGenDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta).rnDeriv Q θ).toReal)
        =ᵐ[Q] fun θ ↦ (2 * lam - beta - L θ) / (2 * lam)) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ chiSqGen (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L chiSqGen Q lam (ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta) ≤
          ermFDRObjective L chiSqGen Q lam P ∧
        (ermFDRObjective L chiSqGen Q lam P =
          ermFDRObjective L chiSqGen Q lam (ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta)) := by
  obtain ⟨_, hr_int, hLPstar, hfPstar⟩ :=
    integrable_chiSq_optimalMeasure_of_nonneg hlam hL_meas hL_nonneg hnum_pos
  exact ermFDROptimalMeasure_chiSq_isUniqueMinimizer hlam hL_meas hnum_pos hr_int hr_norm hLPstar
    hfPstar

/-- **Unconditional `EReal` unique minimizer for Pearson $\chi^2$ ERM-$f$DR regularization**: over
**all** $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`, automatically handling competing
measures with infinite $\chi^2$-divergence (`chiSqDiv P Q = ⊤`). -/
theorem ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hnum_pos : ∀ᵐ θ ∂Q, 0 < 2 * lam - beta - L θ)
    (hr_int : Integrable (ermFDROptimalDensity L chiSqGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L chiSqGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ chiSqGen ((ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta).rnDeriv Q θ).toReal)
      Q) :
    let Pstar := ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ (2 * lam - beta - L θ) / (2 * lam)) ∧
      ermFDRObjectiveFDiv L chiSqGen Q lam Pstar =
        (ermFDRObjective L chiSqGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L chiSqGen Q lam Pstar ≤ ermFDRObjectiveFDiv L chiSqGen Q lam P ∧
        (ermFDRObjectiveFDiv L chiSqGen Q lam P = ermFDRObjectiveFDiv L chiSqGen Q lam Pstar ↔
          P = Pstar)) := by
  intro Pstar
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := chiSq_density_meas_pos_deriv hlam hL_meas hnum_pos
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam
    strictConvexOn_chiSqGen_Ici chiSqGen_one tendsto_chiSqGen_nhdsWithin_zero
    (fun x _ ↦ hasDerivAt_chiSqGen x) hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  have hrn := (toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (hr_pos.mono fun _ h ↦ h.le)).trans (Filter.Eventually.of_forall fun θ ↦
      ermFDROptimalDensity_chiSqGenDerivInv L hlam beta θ)
  exact ⟨hmem, hrn, hobj_eq, hmin⟩

/-- **Unconditional `EReal` unique minimizer for Pearson $\chi^2$ ERM-$f$DR under nonnegative
empirical risk**: assumes only $\lambda > 0$, measurability and $Q$-a.e. nonnegativity of $L$,
$2\lambda - \beta - L(\theta) > 0$ $Q$-a.e., and $\int r^\star\,\mathrm{d}Q = 1$, automatically
deducing `hr_int`, `hLPstar`, and `hfPstar`. -/
theorem ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer_of_nonneg {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hnum_pos : ∀ᵐ θ ∂Q, 0 < 2 * lam - beta - L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L chiSqGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ (2 * lam - beta - L θ) / (2 * lam)) ∧
      ermFDRObjectiveFDiv L chiSqGen Q lam Pstar =
        (ermFDRObjective L chiSqGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L chiSqGen Q lam Pstar ≤ ermFDRObjectiveFDiv L chiSqGen Q lam P ∧
        (ermFDRObjectiveFDiv L chiSqGen Q lam P = ermFDRObjectiveFDiv L chiSqGen Q lam Pstar ↔
          P = Pstar)) := by
  obtain ⟨_, hr_int, hLPstar, hfPstar⟩ :=
    integrable_chiSq_optimalMeasure_of_nonneg hlam hL_meas hL_nonneg hnum_pos
  exact ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer hlam hL_meas hnum_pos hr_int hr_norm
    hLPstar hfPstar

/-- **Unconditional Lebesgue-integral unique minimizer for Pearson $\chi^2$ ERM-$f$DR under
nonnegative empirical risk**: assumes only $\lambda > 0$, measurability and $Q$-a.e.
nonnegativity of $L$, $2\lambda - \beta - L(\theta) > 0$ $Q$-a.e., and
$\int r^\star\,\mathrm{d}Q = 1$, proving unique optimality of
$P_{Q, \boldsymbol{z}}^{(\chi^2, \lambda)}$ for `ermFDRObjectiveLIntegral` over **all**
$P \in \triangle_Q(\mathcal{M})$ with zero `Integrable L P`, `Integrable L Pstar`, or
`Integrable (chiSqGen ∘ rnDeriv)` hypotheses. -/
theorem ermFDROptimalMeasure_chiSq_lintegral_isUniqueMinimizer_of_nonneg {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hnum_pos : ∀ᵐ θ ∂Q, 0 < 2 * lam - beta - L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L chiSqGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L chiSqGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ (2 * lam - beta - L θ) / (2 * lam)) ∧
      ermFDRObjectiveLIntegral L chiSqGen Q lam Pstar =
        (ermFDRObjective L chiSqGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L chiSqGen Q lam Pstar ≤
          ermFDRObjectiveLIntegral L chiSqGen Q lam P ∧
        (ermFDRObjectiveLIntegral L chiSqGen Q lam P =
          ermFDRObjectiveLIntegral L chiSqGen Q lam Pstar ↔ P = Pstar)) := by
  obtain ⟨_, _, hLPstar, _⟩ :=
    integrable_chiSq_optimalMeasure_of_nonneg hlam hL_meas hL_nonneg hnum_pos
  exact lintegral_isUniqueMinimizer_of_fDiv hlam hL_meas hL_nonneg hLPstar
    (ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer_of_nonneg hlam hL_meas hL_nonneg hnum_pos
      hr_norm)

/-- **Continuous joint non-vacuity witness for Pearson $\chi^2$ ERM-$f$DR regularization**: on
$[0, 1]$ with $Q = \mathrm{vol}|_{[0,1]}$, $L(\theta) = \theta^2$, $\lambda = 1$, and
$\beta = -1/3 \in \mathcal{B}$, the optimal measure $P^\star \neq Q$ strictly beats $Q$ and
uniquely minimizes `ermFDRObjectiveFDiv` over all $P \in \triangle_Q(\mathcal{M})$ with
`Integrable L P`. -/
theorem ermFDROptimalMeasure_chiSq_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (1, 0))
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L chiSqGenDerivInv 1 (-1 / 3)
    IsProbabilityMeasure Q ∧
      (-1 / 3 : ℝ) ∈ validBetaSet Q L chiSqGenDerivInv 1 ∧
      Pstar ∈ acProbSimplex Q ∧ Pstar ≠ Q ∧
      ermFDRObjective L chiSqGen Q 1 Pstar < ermFDRObjective L chiSqGen Q 1 Q ∧
      ermFDRObjectiveFDiv L chiSqGen Q 1 Pstar < ermFDRObjectiveFDiv L chiSqGen Q 1 Q := by
  have hw := ermFDROptimalMeasure_nonvacuity_continuous
  refine ⟨hw.1, by simpa only [chiSqGenDerivInv_def] using hw.2.1,
    by simpa only [chiSqGenDerivInv_def] using hw.2.2.1,
    by simpa only [chiSqGenDerivInv_def] using hw.2.2.2.1, ?_, ?_⟩
  · simpa only [chiSqGen_def, chiSqGenDerivInv_def] using hw.2.2.2.2.1
  · simpa only [chiSqGen_def, chiSqGenDerivInv_def] using hw.2.2.2.2.2.1

end Papers.arxiv_2402_00501
