module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02833.Basic

import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Type-II ERM-RER Variational Solution and Bregman Optimality

This module develops the variational characterization, Radon-Nikodym formula, support identity,
and uniqueness theory of the Type-II Empirical Risk Minimization with Relative Entropy
Regularization (ERM-RER) optimization problem over `triangleDownSet Q` ($\bigtriangledown_Q$) and
its ancillary mutually absolutely continuous restriction `circleSet Q` ($\bigcirc_Q$).

## Main declarations

- `Papers.arxiv_2410_02833.type2Density`, `Papers.arxiv_2410_02833.type2Measure`,
  `Papers.arxiv_2410_02833.IsType2Param`: unnormalized and normalized Type-II Radon-Nikodym weights
  `lam / (beta + L θ)` and measure $\bar{P}^{(Q)}_{z,\lambda}$.
- `Papers.arxiv_2410_02833.lintegralType2Obj`, `Papers.arxiv_2410_02833.type2Obj`,
  `Papers.arxiv_2410_02833.IsType2CircleMinimizer`, `Papers.arxiv_2410_02833.IsType2Minimizer`:
  extended and real Type-II ERM-RER objectives and minimizer predicates.
- `Papers.arxiv_2410_02833.type2Measure_mem_circleSet`,
  `Papers.arxiv_2410_02833.support_type2Measure_eq`: mutual absolute continuity with `Q` and
  support preservation.
- `Papers.arxiv_2410_02833.rnDeriv_type2Measure`, `Papers.arxiv_2410_02833.rnDeriv_Q_type2Measure`,
  `Papers.arxiv_2410_02833.llr_Q_type2Measure`, `Papers.arxiv_2410_02833.llr_type2Measure_Q`:
  Radon-Nikodym and log-likelihood ratio formulas in both directions.
- `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Measure`: unconditional finiteness and exact
  identity $R_z(\bar{P}^{(Q)}_{z,\lambda}) = \lambda - \beta$.
- `Papers.arxiv_2410_02833.isType2CircleMinimizer_type2Measure`,
  `Papers.arxiv_2410_02833.isType2CircleMinimizer_iff_eq_type2Measure`: ancillary optimization over
  $\bigcirc_Q$ and sharp finite-KL uniqueness criterion.
- `Papers.arxiv_2410_02833.isType2Minimizer_type2Measure`,
  `Papers.arxiv_2410_02833.isType2Minimizer_iff_eq_type2Measure`,
  `Papers.arxiv_2410_02833.sInf_lintegralType2Obj_triangleDownSet_eq_circleSet`: Type-II global
  optimality over $\bigtriangledown_Q$ under global nonnegativity of `beta + L`, sharp uniqueness
  iff `klDiv Q type2Measure ≠ ⊤`, and equality of the infimal values over $\bigtriangledown_Q$ and
  $\bigcirc_Q$.

## Source correspondence

- `\label{EqOpType2ERMRERNormal}`, `\label{EqOpType2ERMRERancillary}`:
  `Papers.arxiv_2410_02833.lintegralType2Obj`, `Papers.arxiv_2410_02833.type2Obj`,
  `Papers.arxiv_2410_02833.IsType2Minimizer`, `Papers.arxiv_2410_02833.IsType2CircleMinimizer`.
- `\label{EqType2KrescConstrainAll}`, `\label{EqType2KrescConstrain1}`,
  `\label{EqType2KrescConstrain2}`, `\label{EqGenpdfType2}`: `Papers.arxiv_2410_02833.IsType2Param`,
  `Papers.arxiv_2410_02833.type2Density`, `Papers.arxiv_2410_02833.type2Measure`,
  `Papers.arxiv_2410_02833.rnDeriv_type2Measure`.
- `\label{lemm_Type2RNDbigcirc}`: `Papers.arxiv_2410_02833.isType2CircleMinimizer_type2Measure`,
  `Papers.arxiv_2410_02833.isType2CircleMinimizer_iff_eq_type2Measure`.
- `\label{lemm_RadNikDevMutualIneq}`, `\label{Eq_ProofT2IneOp2}`,
  `\label{Theo_ERMType2RadNikMutualAbs}`, `\label{coro_mutuallyAbsCont}`:
  `Papers.arxiv_2410_02833.sInf_lintegralType2Obj_triangleDownSet_eq_circleSet`,
  `Papers.arxiv_2410_02833.isType2Minimizer_type2Measure`,
  `Papers.arxiv_2410_02833.isType2Minimizer_iff_eq_type2Measure`,
  `Papers.arxiv_2410_02833.type2Measure_mem_circleSet`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_02833

variable {M : Type*}

/-- The Type-II Radon-Nikodym density weight `ENNReal.ofReal (lam / (beta + L θ))`. -/
noncomputable def type2Density (L : M → ℝ) (lam beta : ℝ) (θ : M) : ℝ≥0∞ :=
  ENNReal.ofReal (lam / (beta + L θ))

/-- Defining formula for `MeasureTheory.type2Density`. -/
theorem type2Density_def (L : M → ℝ) (lam beta : ℝ) (θ : M) :
    type2Density L lam beta θ = ENNReal.ofReal (lam / (beta + L θ)) :=
  rfl

variable [MeasurableSpace M]

section ParameterAndMeasure

/-- Measurability of `type2Density` when `L` is measurable. -/
theorem measurable_type2Density {L : M → ℝ} (hL : Measurable L) (lam beta : ℝ) :
    Measurable (type2Density L lam beta) := by
  rw [funext (type2Density_def L lam beta)]
  exact ENNReal.measurable_ofReal.comp ((measurable_const.add hL).const_div lam)

/-- `AEMeasurable` property of `type2Density` when `L` is `Q`-a.e. measurable. -/
theorem aemeasurable_type2Density {Q : Measure M} {L : M → ℝ} (hL : AEMeasurable L Q)
    (lam beta : ℝ) : AEMeasurable (type2Density L lam beta) Q := by
  rw [funext (type2Density_def L lam beta)]
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    ((aemeasurable_const.add hL).const_div lam)

/-- The Type-II posterior measure `bar{P}^{(Q)}_{z, lam}` defined by tilting `Q` with
`type2Density L lam beta`. -/
noncomputable def type2Measure (Q : Measure M) (L : M → ℝ) (lam beta : ℝ) : Measure M :=
  Q.withDensity (type2Density L lam beta)

/-- Defining formula for `MeasureTheory.type2Measure`. -/
theorem type2Measure_def (Q : Measure M) (L : M → ℝ) (lam beta : ℝ) :
    type2Measure Q L lam beta = Q.withDensity (type2Density L lam beta) :=
  rfl

/-- Valid parameter pair `(lam, beta)` for the Type-II probability measure with reference `Q` and
measurable risk `L`: `lam > 0`, `beta + L > 0` holds `Q`-almost everywhere, and
`θ ↦ lam / (beta + L θ)` is `Q`-integrable with integral `1`. -/
def IsType2Param (Q : Measure M) (L : M → ℝ) (lam beta : ℝ) : Prop :=
  0 < lam ∧ AEMeasurable L Q ∧ (∀ᵐ θ ∂Q, 0 < beta + L θ) ∧
    Integrable (fun θ ↦ lam / (beta + L θ)) Q ∧ ∫ θ, lam / (beta + L θ) ∂Q = 1

/-- Defining equivalence for `MeasureTheory.IsType2Param`. -/
theorem isType2Param_def (Q : Measure M) (L : M → ℝ) (lam beta : ℝ) :
    IsType2Param Q L lam beta ↔
      0 < lam ∧ AEMeasurable L Q ∧ (∀ᵐ θ ∂Q, 0 < beta + L θ) ∧
        Integrable (fun θ ↦ lam / (beta + L θ)) Q ∧ ∫ θ, lam / (beta + L θ) ∂Q = 1 :=
  Iff.rfl

/-- Simp characterization for `MeasureTheory.IsType2Param`. -/
@[simp, grind =]
theorem isType2Param_iff {Q : Measure M} {L : M → ℝ} {lam beta : ℝ} :
    IsType2Param Q L lam beta ↔
      0 < lam ∧ AEMeasurable L Q ∧ (∀ᵐ θ ∂Q, 0 < beta + L θ) ∧
        Integrable (fun θ ↦ lam / (beta + L θ)) Q ∧ ∫ θ, lam / (beta + L θ) ∂Q = 1 :=
  Iff.rfl

/-- Bridge from strict positivity on the topological support `Q.support` to `IsType2Param` on
hereditarily Lindelof topological spaces. -/
theorem isType2Param_of_forall_support [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hLm : AEMeasurable L Q)
    (hsup : ∀ θ ∈ Q.support, 0 < beta + L θ) (hint : Integrable (fun θ ↦ lam / (beta + L θ)) Q)
    (hnorm : ∫ θ, lam / (beta + L θ) ∂Q = 1) :
    IsType2Param Q L lam beta := by
  refine ⟨hlam, hLm, ?_, hint, hnorm⟩
  filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := Q))] with θ hθ
  exact hsup θ hθ

/-- Equivalence between `IsType2Param` and the `ℝ≥0∞`-lintegral normalization condition
`∫⁻ θ, type2Density L lam beta θ ∂Q = 1`. -/
theorem isType2Param_of_lintegral_eq_one {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hLm : AEMeasurable L Q) (hpos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hlint : ∫⁻ θ, type2Density L lam beta θ ∂Q = 1) :
    IsType2Param Q L lam beta := by
  have hmeas : AEStronglyMeasurable (fun θ ↦ lam / (beta + L θ)) Q :=
    ((aemeasurable_const.add hLm).const_div lam).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[Q] fun θ ↦ lam / (beta + L θ) :=
    hpos.mono fun _ h ↦ div_nonneg hlam.le h.le
  have hint : Integrable (fun θ ↦ lam / (beta + L θ)) Q := by
    refine (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp ?_
    simpa only [type2Density_def] using (hlint ▸ ENNReal.one_ne_top)
  refine ⟨hlam, hLm, hpos, hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ θ, lam / (beta + L θ) ∂Q) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    simpa only [type2Density_def, ENNReal.ofReal_one] using hlint
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg) zero_le_one).mp hofReal

/-- Under `IsType2Param`, the extended normalization integral `∫⁻ θ, type2Density ... ∂Q` equals
`1`. -/
theorem lintegral_type2Density_eq_one {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) :
    ∫⁻ θ, type2Density L lam beta θ ∂Q = 1 := by
  have hnonneg : 0 ≤ᵐ[Q] fun θ ↦ lam / (beta + L θ) :=
    h.2.2.1.mono fun _ hθ ↦ div_nonneg h.1.le hθ.le
  rw [funext (type2Density_def L lam beta), ← ofReal_integral_eq_lintegral_ofReal h.2.2.2.1 hnonneg,
    h.2.2.2.2, ENNReal.ofReal_one]

/-- Uniqueness of the Type-II Lagrange multiplier `beta` for fixed `(Q, L, lam)` against any
probability measure `Q`. -/
theorem IsType2Param.beta_eq {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam b₁ b₂ : ℝ} (h₁ : IsType2Param Q L lam b₁) (h₂ : IsType2Param Q L lam b₂) :
    b₁ = b₂ := by
  by_contra hne
  wlog hlt : b₁ < b₂ generalizing b₁ b₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hdiff_nonneg : 0 ≤ᵐ[Q] fun θ ↦ lam / (b₁ + L θ) - lam / (b₂ + L θ) := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1] with θ hb₁ hb₂
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left h₁.1.le hb₁ (by linarith))
  have hdiff_int : Integrable (fun θ ↦ lam / (b₁ + L θ) - lam / (b₂ + L θ)) Q :=
    h₁.2.2.2.1.sub h₂.2.2.2.1
  have hdiff_eq0 : ∫ θ, (lam / (b₁ + L θ) - lam / (b₂ + L θ)) ∂Q = 0 := by
    rw [integral_sub h₁.2.2.2.1 h₂.2.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2, sub_self]
  have hae0 : (fun θ ↦ lam / (b₁ + L θ) - lam / (b₂ + L θ)) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_eq0
  have hfalse : ∀ᵐ θ ∂Q, False := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1, hae0] with θ hb₁ hb₂ heq
    have hgt : lam / (b₂ + L θ) < lam / (b₁ + L θ) :=
      div_lt_div_of_pos_left h₁.1 hb₁ (by linarith)
    exact (sub_pos.mpr hgt).ne' heq
  exact absurd (ae_iff.mp hfalse) (by simp)

/-- `type2Measure Q L lam beta` is a probability measure whenever `IsType2Param Q L lam beta`. -/
theorem isProbabilityMeasure_type2Measure {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) :
    IsProbabilityMeasure (type2Measure Q L lam beta) := by
  refine ⟨?_⟩
  rw [type2Measure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_type2Density_eq_one h

/-- `type2Measure Q L lam beta` is always absolutely continuous with respect to `Q`. -/
theorem type2Measure_absolutelyContinuous (Q : Measure M) (L : M → ℝ) (lam beta : ℝ) :
    type2Measure Q L lam beta ≪ Q :=
  withDensity_absolutelyContinuous Q _

/-- Under `IsType2Param Q L lam beta`, `Q` is absolutely continuous with respect to
`type2Measure Q L lam beta`. -/
theorem absolutelyContinuous_type2Measure {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) :
    Q ≪ type2Measure Q L lam beta := by
  rw [type2Measure_def]
  refine withDensity_absolutelyContinuous' (aemeasurable_type2Density h.2.1 lam beta) ?_
  filter_upwards [h.2.2.1] with θ hθ
  rw [type2Density_def]
  exact (ENNReal.ofReal_pos.mpr (div_pos h.1 hθ)).ne'

/-- Under `IsType2Param Q L lam beta`, `type2Measure Q L lam beta` lies in `circleSet Q`. -/
theorem type2Measure_mem_circleSet {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) :
    type2Measure Q L lam beta ∈ circleSet Q :=
  mem_circleSet_iff.mpr
    ⟨isProbabilityMeasure_type2Measure h,
      absolutelyContinuous_type2Measure h,
      type2Measure_absolutelyContinuous Q L lam beta⟩

/-- Under `IsType2Param Q L lam beta`, `type2Measure Q L lam beta` lies in `triangleDownSet Q`. -/
theorem type2Measure_mem_triangleDownSet {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) :
    type2Measure Q L lam beta ∈ triangleDownSet Q :=
  circleSet_subset_triangleDownSet Q (type2Measure_mem_circleSet h)

/-- On any topological measurable space, `type2Measure Q L lam beta` has the same topological
support as `Q` whenever `IsType2Param Q L lam beta`. -/
theorem support_type2Measure_eq [TopologicalSpace M] {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) :
    (type2Measure Q L lam beta).support = Q.support :=
  Set.Subset.antisymm (type2Measure_absolutelyContinuous Q L lam beta).support_mono
    (absolutelyContinuous_type2Measure h).support_mono

end ParameterAndMeasure

section RadonNikodymAndRisk

/-- Radon-Nikodym derivative `(type2Measure Q L lam beta).rnDeriv Q` equals `type2Density`
`Q`-almost everywhere. -/
theorem rnDeriv_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (lam beta : ℝ) :
    (type2Measure Q L lam beta).rnDeriv Q =ᵐ[Q] type2Density L lam beta := by
  rw [type2Measure_def]
  exact Measure.rnDeriv_withDensity₀ Q (aemeasurable_type2Density hLm lam beta)

/-- Real-valued Radon-Nikodym derivative `((type2Measure Q L lam beta).rnDeriv Q θ).toReal`
equals `lam / (beta + L θ)` `Q`-almost everywhere under `IsType2Param`. -/
theorem toReal_rnDeriv_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    (fun θ ↦ ((type2Measure Q L lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
      fun θ ↦ lam / (beta + L θ) := by
  filter_upwards [rnDeriv_type2Measure h.2.1 lam beta, h.2.2.1] with θ hθ hpos
  rw [hθ, type2Density_def, ENNReal.toReal_ofReal (div_nonneg h.1.le hpos.le)]

/-- Inverse Radon-Nikodym derivative `Q.rnDeriv (type2Measure Q L lam beta)` equals
`ENNReal.ofReal ((beta + L θ) / lam)` `Q`-almost everywhere under `IsType2Param`. -/
theorem rnDeriv_Q_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    Q.rnDeriv (type2Measure Q L lam beta) =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal ((beta + L θ) / lam) := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  have hQP := absolutelyContinuous_type2Measure h
  filter_upwards [rnDeriv_type2Measure h.2.1 lam beta, h.2.2.1,
    Measure.inv_rnDeriv hQP] with θ hθ hposb hinv_eq
  rw [Pi.inv_apply] at hinv_eq
  rw [← inv_inv (Q.rnDeriv (type2Measure Q L lam beta) θ), hinv_eq, hθ, type2Density_def,
    ← ENNReal.ofReal_inv_of_pos (div_pos h.1 hposb), inv_div]

/-- Real-valued inverse Radon-Nikodym derivative
`(Q.rnDeriv (type2Measure Q L lam beta) θ).toReal` equals `(beta + L θ) / lam`
`Q`-almost everywhere under `IsType2Param`. -/
theorem toReal_rnDeriv_Q_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    (fun θ ↦ (Q.rnDeriv (type2Measure Q L lam beta) θ).toReal) =ᵐ[Q]
      fun θ ↦ (beta + L θ) / lam := by
  filter_upwards [rnDeriv_Q_type2Measure h, h.2.2.1] with θ hθ hpos
  rw [hθ, ENNReal.toReal_ofReal (div_nonneg hpos.le h.1.le)]

/-- Forward log-likelihood ratio `llr Q (type2Measure Q L lam beta)` equals
`Real.log ((beta + L θ) / lam)` `Q`-almost everywhere under `IsType2Param`. -/
theorem llr_Q_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    llr Q (type2Measure Q L lam beta) =ᵐ[Q] fun θ ↦ Real.log ((beta + L θ) / lam) := by
  filter_upwards [toReal_rnDeriv_Q_type2Measure h] with θ hθ
  simp only [llr_def]
  rw [hθ]

/-- Reverse log-likelihood ratio `llr (type2Measure Q L lam beta) Q` equals
`Real.log (lam / (beta + L θ))` `Q`-almost everywhere under `IsType2Param`. -/
theorem llr_type2Measure_Q {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    llr (type2Measure Q L lam beta) Q =ᵐ[Q] fun θ ↦ Real.log (lam / (beta + L θ)) := by
  filter_upwards [toReal_rnDeriv_type2Measure h] with θ hθ
  simp only [llr_def]
  rw [hθ]

private noncomputable def type2NNDensity (L : M → ℝ) (lam beta : ℝ) (θ : M) : ℝ≥0 :=
  Real.toNNReal (lam / (beta + L θ))

private theorem aemeasurable_type2NNDensity {Q : Measure M} {L : M → ℝ}
    (hL : AEMeasurable L Q) (lam beta : ℝ) : AEMeasurable (type2NNDensity L lam beta) Q :=
  ((aemeasurable_const.add hL).const_div lam).real_toNNReal

/-- Unconditional integrability of `L` with respect to `type2Measure Q L lam beta` under
`IsType2Param Q L lam beta`, requiring no integrability assumption on `L` against `Q`. -/
theorem integrable_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    Integrable L (type2Measure Q L lam beta) := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  have hsum : Integrable (fun θ ↦ beta + L θ) (type2Measure Q L lam beta) := by
    rw [type2Measure_def, show type2Density L lam beta = fun θ ↦ (type2NNDensity L lam beta θ :
        ℝ≥0∞) from rfl,
      integrable_withDensity_iff_integrable_smul₀ (aemeasurable_type2NNDensity h.2.1 lam beta)]
    have hconst : Integrable (fun _ : M ↦ lam) Q := integrable_const lam
    refine hconst.congr ?_
    filter_upwards [h.2.2.1] with θ hpos
    have hnn : 0 ≤ lam / (beta + L θ) := div_nonneg h.1.le hpos.le
    change lam = (type2NNDensity L lam beta θ : ℝ) * (beta + L θ)
    rw [type2NNDensity, Real.coe_toNNReal _ hnn, div_mul_cancel₀ _ hpos.ne']
  exact (hsum.sub (integrable_const beta)).congr (ae_of_all _ fun θ ↦ by simp)

/-- Exact closed-form expected empirical risk of the Type-II solution under `IsType2Param`:
`R_z(type2Measure Q L lam beta) = lam - beta`. -/
theorem expectedEmpiricalRisk_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    expectedEmpiricalRisk L (type2Measure Q L lam beta) = lam - beta := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  have hLP : Integrable L (type2Measure Q L lam beta) := integrable_type2Measure h
  have hadd : ∫ θ, (beta + L θ) ∂(type2Measure Q L lam beta) = lam := by
    rw [type2Measure_def, show type2Density L lam beta = fun θ ↦ (type2NNDensity L lam beta θ :
        ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul₀ (aemeasurable_type2NNDensity h.2.1 lam beta)]
    have hae : (fun θ ↦ type2NNDensity L lam beta θ • (beta + L θ)) =ᵐ[Q] fun _ ↦ lam := by
      filter_upwards [h.2.2.1] with θ hpos
      have hnn : 0 ≤ lam / (beta + L θ) := div_nonneg h.1.le hpos.le
      change (type2NNDensity L lam beta θ : ℝ) * (beta + L θ) = lam
      rw [type2NNDensity, Real.coe_toNNReal _ hnn, div_mul_cancel₀ _ hpos.ne']
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [integral_add (integrable_const beta) hLP, integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← expectedEmpiricalRisk_def] at hadd
  linarith

/-- Extended expected empirical risk of `type2Measure Q L lam beta` when `0 ≤ᵐ[Q] L`. -/
theorem lintegralEmpiricalRisk_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (hL0 : 0 ≤ᵐ[Q] L) (h : IsType2Param Q L lam beta) :
    lintegralEmpiricalRisk L (type2Measure Q L lam beta) = ENNReal.ofReal (lam - beta) := by
  have hLP : Integrable L (type2Measure Q L lam beta) := integrable_type2Measure h
  have hL0P : 0 ≤ᵐ[type2Measure Q L lam beta] L :=
    (type2Measure_absolutelyContinuous Q L lam beta).ae_le hL0
  rw [← expectedEmpiricalRisk_type2Measure h, ofReal_expectedEmpiricalRisk_eq_lintegral hLP hL0P]

/-- Exact integrability characterization for `klDiv Q (type2Measure Q L lam beta) ≠ ⊤`. -/
theorem klDiv_Q_type2Measure_ne_top_iff {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤ ↔
      Integrable (fun θ ↦ Real.log (beta + L θ)) Q := by
  rw [klDiv_ne_top_iff, and_iff_right (absolutelyContinuous_type2Measure h)]
  have hae : llr Q (type2Measure Q L lam beta) =ᵐ[Q]
      fun θ ↦ Real.log (beta + L θ) - Real.log lam := by
    filter_upwards [llr_Q_type2Measure h, h.2.2.1] with θ hllr hpos
    rw [hllr, Real.log_div hpos.ne' h.1.ne']
  rw [integrable_congr hae]
  exact ⟨fun hint ↦ (hint.add (integrable_const (Real.log lam))).congr
      (ae_of_all Q fun θ ↦ by simp),
    fun hint ↦ (hint.sub (integrable_const (Real.log lam))).congr
      (ae_of_all Q fun θ ↦ by simp)⟩

/-- If `L` is `Q`-integrable, then `klDiv Q (type2Measure Q L lam beta) ≠ ⊤`. -/
theorem klDiv_Q_type2Measure_ne_top_of_integrable {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (h : IsType2Param Q L lam beta) (hLQ : Integrable L Q) :
    InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤ := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  refine klDiv_ne_top (absolutelyContinuous_type2Measure h) ?_
  refine TauCeti.integrable_llr_of_ae_le (absolutelyContinuous_type2Measure h)
    (((integrable_const beta).add hLQ).div_const lam |>.sub (integrable_const 1)) ?_
  filter_upwards [llr_Q_type2Measure h, h.2.2.1] with θ hllr hpos
  rw [hllr]
  exact Real.log_le_sub_one_of_pos (div_pos hpos h.1)

/-- Closed-form forward KL divergence `(klDiv Q (type2Measure Q L lam beta)).toReal` when finite. -/
theorem toReal_klDiv_Q_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hkl : InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤) :
    (InformationTheory.klDiv Q (type2Measure Q L lam beta)).toReal =
      ∫ θ, Real.log ((beta + L θ) / lam) ∂Q := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  rw [toReal_klDiv (absolutelyContinuous_type2Measure h) ((klDiv_ne_top_iff.mp hkl).2),
    probReal_univ, probReal_univ, add_sub_cancel_right]
  exact integral_congr_ae (llr_Q_type2Measure h)

/-- Exact integrability characterization for `klDiv (type2Measure Q L lam beta) Q ≠ ⊤`. -/
theorem klDiv_type2Measure_Q_ne_top_iff {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    InformationTheory.klDiv (type2Measure Q L lam beta) Q ≠ ⊤ ↔
      Integrable (fun θ ↦ Real.log (lam / (beta + L θ))) (type2Measure Q L lam beta) := by
  rw [klDiv_ne_top_iff, and_iff_right (type2Measure_absolutelyContinuous Q L lam beta),
    integrable_congr ((type2Measure_absolutelyContinuous Q L lam beta).ae_le
      (llr_type2Measure_Q h))]

/-- Closed-form reverse KL divergence `(klDiv (type2Measure Q L lam beta) Q).toReal`. -/
theorem toReal_klDiv_type2Measure_Q {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hkl : InformationTheory.klDiv (type2Measure Q L lam beta) Q ≠ ⊤) :
    (InformationTheory.klDiv (type2Measure Q L lam beta) Q).toReal =
      ∫ θ, Real.log (lam / (beta + L θ)) ∂(type2Measure Q L lam beta) := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  rw [toReal_klDiv (type2Measure_absolutelyContinuous Q L lam beta) ((klDiv_ne_top_iff.mp hkl).2),
    probReal_univ, probReal_univ, add_sub_cancel_right]
  exact integral_congr_ae ((type2Measure_absolutelyContinuous Q L lam beta).ae_le
    (llr_type2Measure_Q h))

end RadonNikodymAndRisk

section VariationalObjectives

/-- Extended Type-II ERM-RER objective `∫⁻ L dP + ofReal lam * D_KL(Q ‖ P)` in `ℝ≥0∞`. -/
noncomputable def lintegralType2Obj (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    ℝ≥0∞ :=
  lintegralEmpiricalRisk L P + ENNReal.ofReal lam * InformationTheory.klDiv Q P

/-- Defining formula for `MeasureTheory.lintegralType2Obj`. -/
theorem lintegralType2Obj_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    lintegralType2Obj Q L lam P =
      lintegralEmpiricalRisk L P + ENNReal.ofReal lam * InformationTheory.klDiv Q P :=
  rfl

/-- Real-valued Type-II ERM-RER objective `R_z(P) + lam * (D_KL(Q ‖ P)).toReal`. -/
noncomputable def type2Obj (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) : ℝ :=
  expectedEmpiricalRisk L P + lam * (InformationTheory.klDiv Q P).toReal

/-- Defining formula for `MeasureTheory.type2Obj`. -/
theorem type2Obj_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    type2Obj Q L lam P =
      expectedEmpiricalRisk L P + lam * (InformationTheory.klDiv Q P).toReal :=
  rfl

/-- Real-valued Type-II variational bridge: when `L` is `P`-integrable and `P`-a.e. nonnegative
and `klDiv Q P ≠ ⊤`, `type2Obj Q L lam P` agrees with `(lintegralType2Obj Q L lam P).toReal`. -/
theorem type2Obj_eq_toReal_lintegralType2Obj {Q P : Measure M} {L : M → ℝ}
    (hL0P : 0 ≤ᵐ[P] L) (hLP : Integrable L P) {lam : ℝ} (hlam : 0 < lam)
    (hkl : InformationTheory.klDiv Q P ≠ ⊤) :
    type2Obj Q L lam P = (lintegralType2Obj Q L lam P).toReal := by
  have hLint_ne_top : lintegralEmpiricalRisk L P ≠ ⊤ := by
    rw [← ofReal_expectedEmpiricalRisk_eq_lintegral hLP hL0P]
    exact ENNReal.ofReal_ne_top
  rw [type2Obj_def, lintegralType2Obj_def,
    ENNReal.toReal_add hLint_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl),
    expectedEmpiricalRisk_eq_toReal_lintegral hLP hL0P,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]

/-- Predicate characterizing minimizers of the ancillary Type-II ERM-RER optimization problem
over `circleSet Q` ($\bigcirc_Q$). -/
def IsType2CircleMinimizer (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) : Prop :=
  P ∈ circleSet Q ∧
    ∀ σ ∈ circleSet Q, lintegralType2Obj Q L lam P ≤ lintegralType2Obj Q L lam σ

/-- Defining equivalence for `MeasureTheory.IsType2CircleMinimizer`. -/
theorem isType2CircleMinimizer_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    IsType2CircleMinimizer Q L lam P ↔
      P ∈ circleSet Q ∧
        ∀ σ ∈ circleSet Q, lintegralType2Obj Q L lam P ≤ lintegralType2Obj Q L lam σ :=
  Iff.rfl

/-- Simp characterization of `MeasureTheory.IsType2CircleMinimizer`. -/
@[simp, grind =]
theorem isType2CircleMinimizer_iff {Q : Measure M} {L : M → ℝ} {lam : ℝ} {P : Measure M} :
    IsType2CircleMinimizer Q L lam P ↔
      P ∈ circleSet Q ∧
        ∀ σ ∈ circleSet Q, lintegralType2Obj Q L lam P ≤ lintegralType2Obj Q L lam σ :=
  Iff.rfl

/-- Predicate characterizing minimizers of the Type-II ERM-RER optimization problem over
`triangleDownSet Q` ($\bigtriangledown_Q$). -/
def IsType2Minimizer (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) : Prop :=
  P ∈ triangleDownSet Q ∧
    ∀ σ ∈ triangleDownSet Q, lintegralType2Obj Q L lam P ≤ lintegralType2Obj Q L lam σ

/-- Defining equivalence for `MeasureTheory.IsType2Minimizer`. -/
theorem isType2Minimizer_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    IsType2Minimizer Q L lam P ↔
      P ∈ triangleDownSet Q ∧
        ∀ σ ∈ triangleDownSet Q, lintegralType2Obj Q L lam P ≤ lintegralType2Obj Q L lam σ :=
  Iff.rfl

/-- Simp characterization of `MeasureTheory.IsType2Minimizer`. -/
@[simp, grind =]
theorem isType2Minimizer_iff {Q : Measure M} {L : M → ℝ} {lam : ℝ} {P : Measure M} :
    IsType2Minimizer Q L lam P ↔
      P ∈ triangleDownSet Q ∧
        ∀ σ ∈ triangleDownSet Q, lintegralType2Obj Q L lam P ≤ lintegralType2Obj Q L lam σ :=
  Iff.rfl

end VariationalObjectives

section BregmanVariationalProofs

private lemma ae_llr_eq_of_ac_part {Q σ : Measure M} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure σ] (hQσ : Q ≪ σ) :
    llr Q σ =ᵐ[Q] llr Q (Q.withDensity (σ.rnDeriv Q)) := by
  set Pac := Q.withDensity (σ.rnDeriv Q)
  have hQPac : Q ≪ Pac := Measure.absolutelyContinuous_withDensity_rnDeriv hQσ
  have : IsFiniteMeasure Pac := isFiniteMeasure_of_le σ (Measure.withDensity_rnDeriv_le σ Q)
  have hmut : Pac ⟂ₘ σ.singularPart Q :=
    ((Measure.mutuallySingular_singularPart σ Q).symm).mono_ac
      (withDensity_absolutelyContinuous Q _) .rfl
  have hadd : Q.rnDeriv (Pac + σ.singularPart Q) =ᵐ[Pac] Q.rnDeriv Pac :=
    Measure.rnDeriv_add_right_of_mutuallySingular hmut
  rw [Measure.rnDeriv_add_singularPart σ Q] at hadd
  filter_upwards [hQPac.ae_le hadd] with θ hθ
  simp only [llr_def]
  rw [hθ]

private lemma integrable_rnDeriv_Pac_type2Measure {Q σ : Measure M} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure σ] {L : M → ℝ} {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hposPac : ∀ᵐ θ ∂(Q.withDensity (σ.rnDeriv Q)), 0 ≤ beta + L θ)
    (hL_Pac : Integrable L (Q.withDensity (σ.rnDeriv Q))) :
    Integrable (fun θ ↦ ((Q.withDensity (σ.rnDeriv Q)).rnDeriv
        (type2Measure Q L lam beta) θ).toReal) Q ∧
      ∫ θ, ((Q.withDensity (σ.rnDeriv Q)).rnDeriv
        (type2Measure Q L lam beta) θ).toReal ∂Q =
        lam⁻¹ * ∫ θ, (beta + L θ) ∂(Q.withDensity (σ.rnDeriv Q)) := by
  set Pac := Q.withDensity (σ.rnDeriv Q)
  set Pbar := type2Measure Q L lam beta
  have : IsFiniteMeasure Pac := isFiniteMeasure_of_le σ (Measure.withDensity_rnDeriv_le σ Q)
  have : IsProbabilityMeasure Pbar := isProbabilityMeasure_type2Measure h
  have hPacQ : Pac ≪ Q := withDensity_absolutelyContinuous Q _
  have hQPbar : Q ≪ Pbar := absolutelyContinuous_type2Measure h
  have hchain : Pac.rnDeriv Q * Q.rnDeriv Pbar =ᵐ[Q] Pac.rnDeriv Pbar :=
    hQPbar.ae_le (Measure.rnDeriv_mul_rnDeriv hPacQ)
  have hrnPacQ : Pac.rnDeriv Q =ᵐ[Q] σ.rnDeriv Q :=
    Measure.rnDeriv_withDensity Q (Measure.measurable_rnDeriv σ Q)
  have hrn_eq : Pac.rnDeriv Pbar =ᵐ[Q]
      fun θ ↦ σ.rnDeriv Q θ * ENNReal.ofReal ((beta + L θ) / lam) := by
    filter_upwards [hchain, hrnPacQ, rnDeriv_Q_type2Measure h] with θ hc hp hq
    rw [← hc, Pi.mul_apply, hp, hq]
  have hbetaL_int : Integrable (fun θ ↦ beta + L θ) Pac :=
    (integrable_const beta).add hL_Pac
  have hdiv_int : Integrable (fun θ ↦ (beta + L θ) / lam) Pac := hbetaL_int.div_const lam
  have hdiv_nn : 0 ≤ᵐ[Pac] fun θ ↦ (beta + L θ) / lam :=
    hposPac.mono fun _ hθ ↦ div_nonneg hθ h.1.le
  have hlint_eq : ∫⁻ θ, Pac.rnDeriv Pbar θ ∂Q =
      ∫⁻ θ, ENNReal.ofReal ((beta + L θ) / lam) ∂Pac := by
    rw [lintegral_congr_ae hrn_eq]
    dsimp only [Pac]
    symm
    exact lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv σ Q).aemeasurable
      ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((aemeasurable_const.add h.2.1).div_const lam)))
  have hlint_lt_top : ∫⁻ θ, Pac.rnDeriv Pbar θ ∂Q ≠ ⊤ := by
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hdiv_int hdiv_nn]
    exact ENNReal.ofReal_ne_top
  have hPacPbar_lt_top : ∀ᵐ θ ∂Q, Pac.rnDeriv Pbar θ < ⊤ :=
    hQPbar.ae_le (Measure.rnDeriv_lt_top Pac Pbar)
  have htoReal_ofReal : (fun θ ↦ ENNReal.ofReal ((Pac.rnDeriv Pbar θ).toReal)) =ᵐ[Q]
      Pac.rnDeriv Pbar := by
    filter_upwards [hPacPbar_lt_top] with θ hlt
    exact ENNReal.ofReal_toReal hlt.ne
  have hint : Integrable (fun θ ↦ (Pac.rnDeriv Pbar θ).toReal) Q := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((Measure.measurable_rnDeriv Pac Pbar).ennreal_toReal.aestronglyMeasurable)
      (ae_of_all Q fun _ ↦ ENNReal.toReal_nonneg)).mp ?_
    rwa [lintegral_congr_ae htoReal_ofReal]
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ θ, (Pac.rnDeriv Pbar θ).toReal ∂Q) =
      ENNReal.ofReal (lam⁻¹ * ∫ θ, (beta + L θ) ∂Pac) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all Q fun _ ↦ ENNReal.toReal_nonneg),
      lintegral_congr_ae htoReal_ofReal, hlint_eq,
      ← ofReal_integral_eq_lintegral_ofReal hdiv_int hdiv_nn, integral_div, div_eq_inv_mul]
  have hrhs_nn : 0 ≤ lam⁻¹ * ∫ θ, (beta + L θ) ∂Pac :=
    mul_nonneg (inv_nonneg.mpr h.1.le) (integral_nonneg_of_ae hposPac)
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) hrhs_nn).mp hofReal

private lemma lintegralType2Obj_eq_top_of_ac_bound {Q σ : Measure M} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure σ] {L : M → ℝ} {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hkl_top : InformationTheory.klDiv Q (type2Measure Q L lam beta) = ⊤)
    (hQσ : Q ≪ σ) (hL_meas : AEMeasurable L σ) (hL0_σ : 0 ≤ᵐ[σ] L)
    (hposPac : ∀ᵐ θ ∂(Q.withDensity (σ.rnDeriv Q)), 0 ≤ beta + L θ) :
    lintegralType2Obj Q L lam σ = ⊤ := by
  by_contra hne
  rw [lintegralType2Obj_def, ENNReal.add_eq_top, not_or] at hne
  rcases hne with ⟨hR_ne, hkl_mul_ne⟩
  have hL_int_σ : Integrable L σ :=
    (lintegral_ofReal_ne_top_iff_integrable hL_meas.aestronglyMeasurable hL0_σ).mp hR_ne
  have hkl_σ_ne : InformationTheory.klDiv Q σ ≠ ⊤ := by
    intro htop
    exact hkl_mul_ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨(ENNReal.ofReal_pos.mpr h.1).ne', htop⟩))
  set Pac := Q.withDensity (σ.rnDeriv Q)
  set Pbar := type2Measure Q L lam beta
  have : IsFiniteMeasure Pac := isFiniteMeasure_of_le σ (Measure.withDensity_rnDeriv_le σ Q)
  have : IsProbabilityMeasure Pbar := isProbabilityMeasure_type2Measure h
  have hPacQ : Pac ≪ Q := withDensity_absolutelyContinuous Q _
  have hQPac : Q ≪ Pac := Measure.absolutelyContinuous_withDensity_rnDeriv hQσ
  have hQPbar : Q ≪ Pbar := absolutelyContinuous_type2Measure h
  have hPacPbar : Pac ≪ Pbar := hPacQ.trans hQPbar
  have hL_Pac : Integrable L Pac := hL_int_σ.mono_measure (Measure.withDensity_rnDeriv_le σ Q)
  obtain ⟨hurn_int, -⟩ := integrable_rnDeriv_Pac_type2Measure h hposPac hL_Pac
  have hllr_σ_int : Integrable (llr Q σ) Q := (klDiv_ne_top_iff.mp hkl_σ_ne).2
  have hllr_Pac_int : Integrable (llr Q Pac) Q :=
    hllr_σ_int.congr (ae_llr_eq_of_ac_part hQσ)
  have hchain_llr : llr Q Pac + llr Pac Pbar =ᵐ[Q] llr Q Pbar :=
    TauCeti.llr_add_llr hQPac hQPbar
  have hbound : ∀ᵐ θ ∂Q, llr Q Pbar θ ≤
      llr Q Pac θ + ((Pac.rnDeriv Pbar θ).toReal - 1) := by
    filter_upwards [hchain_llr, hQPac.ae_le (Measure.rnDeriv_pos hPacPbar),
      hQPbar.ae_le (Measure.rnDeriv_lt_top Pac Pbar)] with θ hch hpos hlt
    have hu_pos : 0 < (Pac.rnDeriv Pbar θ).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    rw [← hch, Pi.add_apply]
    simp only [llr_def] at hlog ⊢
    linarith
  have hkl_fin : InformationTheory.klDiv Q Pbar ≠ ⊤ :=
    klDiv_ne_top hQPbar
      (TauCeti.integrable_llr_of_ae_le hQPbar
        (hllr_Pac_int.add (hurn_int.sub (integrable_const 1))) hbound)
  exact hkl_fin hkl_top

private lemma type2Obj_sub_type2Obj_type2Measure {Q σ : Measure M} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure σ] {L : M → ℝ} {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hQσ : Q ≪ σ) (hL_σ : Integrable L σ)
    (hpos_sing : ∀ᵐ θ ∂(σ.singularPart Q), 0 ≤ beta + L θ)
    (hposPac : ∀ᵐ θ ∂(Q.withDensity (σ.rnDeriv Q)), 0 ≤ beta + L θ)
    (hkl_σ : InformationTheory.klDiv Q σ ≠ ⊤)
    (hkl_Pbar : InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤) :
    type2Obj Q L lam σ - type2Obj Q L lam (type2Measure Q L lam beta) =
      ∫ θ, (beta + L θ) ∂(σ.singularPart Q) +
        lam * ∫ θ, (((Q.withDensity (σ.rnDeriv Q)).rnDeriv
          (type2Measure Q L lam beta) θ).toReal - 1 -
            llr (Q.withDensity (σ.rnDeriv Q)) (type2Measure Q L lam beta) θ) ∂Q ∧
      0 ≤ ∫ θ, (beta + L θ) ∂(σ.singularPart Q) ∧
      0 ≤ᵐ[Q] (fun θ ↦ ((Q.withDensity (σ.rnDeriv Q)).rnDeriv
        (type2Measure Q L lam beta) θ).toReal - 1 -
          llr (Q.withDensity (σ.rnDeriv Q)) (type2Measure Q L lam beta) θ) ∧
      Integrable (fun θ ↦ ((Q.withDensity (σ.rnDeriv Q)).rnDeriv
        (type2Measure Q L lam beta) θ).toReal - 1 -
          llr (Q.withDensity (σ.rnDeriv Q)) (type2Measure Q L lam beta) θ) Q := by
  set Pac := Q.withDensity (σ.rnDeriv Q)
  set Pbar := type2Measure Q L lam beta
  set Psing := σ.singularPart Q
  have : IsFiniteMeasure Pac := isFiniteMeasure_of_le σ (Measure.withDensity_rnDeriv_le σ Q)
  have : IsFiniteMeasure Psing := inferInstance
  have : IsProbabilityMeasure Pbar := isProbabilityMeasure_type2Measure h
  have hPacQ : Pac ≪ Q := withDensity_absolutelyContinuous Q _
  have hQPac : Q ≪ Pac := Measure.absolutelyContinuous_withDensity_rnDeriv hQσ
  have hQPbar : Q ≪ Pbar := absolutelyContinuous_type2Measure h
  have hPacPbar : Pac ≪ Pbar := hPacQ.trans hQPbar
  have hL_Pac : Integrable L Pac := hL_σ.mono_measure (Measure.withDensity_rnDeriv_le σ Q)
  have hL_Psing : Integrable L Psing := hL_σ.mono_measure (Measure.singularPart_le σ Q)
  have hbetaL_σ : Integrable (fun θ ↦ beta + L θ) σ := (integrable_const beta).add hL_σ
  have hbetaL_Pac : Integrable (fun θ ↦ beta + L θ) Pac := (integrable_const beta).add hL_Pac
  have hbetaL_Psing : Integrable (fun θ ↦ beta + L θ) Psing :=
    (integrable_const beta).add hL_Psing
  obtain ⟨hurn_int, hurn_eq⟩ := integrable_rnDeriv_Pac_type2Measure h hposPac hL_Pac
  have hR_Pac : ∫ θ, (beta + L θ) ∂Pac =
      lam * ∫ θ, (Pac.rnDeriv Pbar θ).toReal ∂Q := by
    rw [hurn_eq, ← mul_assoc, mul_inv_cancel₀ h.1.ne', one_mul]
  have hR_σ_eq : ∫ θ, (beta + L θ) ∂σ = beta + expectedEmpiricalRisk L σ := by
    rw [integral_add (integrable_const beta) hL_σ, integral_const, probReal_univ, smul_eq_mul,
      one_mul, expectedEmpiricalRisk_def]
  have hR_decomp : ∫ θ, (beta + L θ) ∂σ =
      ∫ θ, (beta + L θ) ∂Psing + ∫ θ, (beta + L θ) ∂Pac := by
    conv_lhs => rw [← Measure.singularPart_add_rnDeriv σ Q]
    exact integral_add_measure hbetaL_Psing hbetaL_Pac
  have hR_Pbar : expectedEmpiricalRisk L Pbar = lam - beta := expectedEmpiricalRisk_type2Measure h
  have hllr_σ_int : Integrable (llr Q σ) Q := (klDiv_ne_top_iff.mp hkl_σ).2
  have hllr_Pac_int : Integrable (llr Q Pac) Q := hllr_σ_int.congr (ae_llr_eq_of_ac_part hQσ)
  have hllr_Pbar_int : Integrable (llr Q Pbar) Q := (klDiv_ne_top_iff.mp hkl_Pbar).2
  have hchain : llr Q Pac + llr Pac Pbar =ᵐ[Q] llr Q Pbar :=
    TauCeti.llr_add_llr hQPac hQPbar
  have hllr_PacPbar_ae : llr Pac Pbar =ᵐ[Q] fun θ ↦ llr Q Pbar θ - llr Q Pac θ := by
    filter_upwards [hchain] with θ hch
    rw [← hch, Pi.add_apply]
    ring
  have hllr_PacPbar_int : Integrable (llr Pac Pbar) Q :=
    (hllr_Pbar_int.sub hllr_Pac_int).congr hllr_PacPbar_ae.symm
  have hkl_σ_val : (InformationTheory.klDiv Q σ).toReal = ∫ θ, llr Q Pac θ ∂Q := by
    rw [toReal_klDiv hQσ hllr_σ_int, probReal_univ, probReal_univ, add_sub_cancel_right]
    exact integral_congr_ae (ae_llr_eq_of_ac_part hQσ)
  have hkl_Pbar_val : (InformationTheory.klDiv Q Pbar).toReal = ∫ θ, llr Q Pbar θ ∂Q := by
    rw [toReal_klDiv hQPbar hllr_Pbar_int, probReal_univ, probReal_univ, add_sub_cancel_right]
  have hg_int : Integrable (fun θ ↦ (Pac.rnDeriv Pbar θ).toReal - 1 - llr Pac Pbar θ) Q :=
    ((hurn_int.sub (integrable_const 1)).congr (ae_of_all Q fun _ ↦ rfl)).sub hllr_PacPbar_int
  have hg_nn : 0 ≤ᵐ[Q] fun θ ↦ (Pac.rnDeriv Pbar θ).toReal - 1 - llr Pac Pbar θ := by
    filter_upwards [hQPac.ae_le (Measure.rnDeriv_pos hPacPbar),
      hQPbar.ae_le (Measure.rnDeriv_lt_top Pac Pbar)] with θ hpos hlt
    have hu_pos : 0 < (Pac.rnDeriv Pbar θ).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    simp only [llr_def]
    change 0 ≤ (Pac.rnDeriv Pbar θ).toReal - 1 - Real.log ((Pac.rnDeriv Pbar θ).toReal)
    linarith
  have hg_int_val :
      ∫ θ, ((Pac.rnDeriv Pbar θ).toReal - 1 - llr Pac Pbar θ) ∂Q =
        ∫ θ, (Pac.rnDeriv Pbar θ).toReal ∂Q - 1 -
          (∫ θ, llr Q Pbar θ ∂Q - ∫ θ, llr Q Pac θ ∂Q) := by
    have h1 : Integrable (fun θ ↦ (Pac.rnDeriv Pbar θ).toReal - 1) Q :=
      (hurn_int.sub (integrable_const 1)).congr (ae_of_all Q fun _ ↦ rfl)
    rw [integral_sub h1 hllr_PacPbar_int,
      show ∫ θ, ((Pac.rnDeriv Pbar θ).toReal - 1) ∂Q =
          ∫ θ, (Pac.rnDeriv Pbar θ).toReal ∂Q - 1 by
        rw [integral_sub hurn_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
          one_mul],
      integral_congr_ae hllr_PacPbar_ae, integral_sub hllr_Pbar_int hllr_Pac_int]
  refine ⟨?_, integral_nonneg_of_ae hpos_sing, hg_nn, hg_int⟩
  rw [type2Obj_def, type2Obj_def, hg_int_val, ← hkl_σ_val, ← hkl_Pbar_val]
  linarith

private theorem le_and_eq_iff_of_variational {Q σ : Measure M} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure σ] {L : M → ℝ} {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hL0P : 0 ≤ᵐ[type2Measure Q L lam beta] L) (hQσ : Q ≪ σ) (hL_meas : AEMeasurable L σ)
    (hL0_σ : 0 ≤ᵐ[σ] L) (hpos_sing : ∀ᵐ θ ∂(σ.singularPart Q), 0 ≤ beta + L θ)
    (hposPac : ∀ᵐ θ ∂(Q.withDensity (σ.rnDeriv Q)), 0 ≤ beta + L θ) :
    lintegralType2Obj Q L lam (type2Measure Q L lam beta) ≤ lintegralType2Obj Q L lam σ ∧
      (InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤ →
        (lintegralType2Obj Q L lam (type2Measure Q L lam beta) = lintegralType2Obj Q L lam σ ↔
          σ = type2Measure Q L lam beta)) := by
  set Pbar := type2Measure Q L lam beta
  set Pac := Q.withDensity (σ.rnDeriv Q)
  set Psing := σ.singularPart Q
  by_cases hkl_top : InformationTheory.klDiv Q Pbar = ⊤
  · refine ⟨?_, fun hne ↦ absurd hkl_top hne⟩
    rw [lintegralType2Obj_eq_top_of_ac_bound h hkl_top hQσ hL_meas hL0_σ hposPac]
    exact le_top
  have hPbar_prob : IsProbabilityMeasure Pbar := isProbabilityMeasure_type2Measure h
  have hLPbar : Integrable L Pbar := integrable_type2Measure h
  have hObjPbar_ne : lintegralType2Obj Q L lam Pbar ≠ ⊤ := by
    rw [lintegralType2Obj_def]
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl_top⟩
    rw [← ofReal_expectedEmpiricalRisk_eq_lintegral hLPbar hL0P]
    exact ENNReal.ofReal_ne_top
  have hineq : lintegralType2Obj Q L lam Pbar ≤ lintegralType2Obj Q L lam σ := by
    by_cases hσ_top : lintegralType2Obj Q L lam σ = ⊤
    · exact hσ_top ▸ le_top
    rw [lintegralType2Obj_def, ENNReal.add_eq_top, not_or] at hσ_top
    have hL_σ : Integrable L σ :=
      (lintegral_ofReal_ne_top_iff_integrable hL_meas.aestronglyMeasurable hL0_σ).mp hσ_top.1
    have hkl_σ : InformationTheory.klDiv Q σ ≠ ⊤ := by
      intro htop
      exact hσ_top.2 (ENNReal.mul_eq_top.mpr (Or.inl ⟨(ENNReal.ofReal_pos.mpr h.1).ne', htop⟩))
    obtain ⟨hdiff, hsing_nn, hg_nn, hg_int⟩ :=
      type2Obj_sub_type2Obj_type2Measure h hQσ hL_σ hpos_sing hposPac hkl_σ hkl_top
    have hle_real : type2Obj Q L lam Pbar ≤ type2Obj Q L lam σ := by
      have hg0 : 0 ≤ ∫ θ, ((Pac.rnDeriv Pbar θ).toReal - 1 - llr Pac Pbar θ) ∂Q :=
        integral_nonneg_of_ae hg_nn
      linarith [mul_nonneg h.1.le hg0]
    have hObjσ_ne : lintegralType2Obj Q L lam σ ≠ ⊤ := by
      rw [lintegralType2Obj_def]
      exact ENNReal.add_ne_top.mpr hσ_top
    rw [← ENNReal.ofReal_toReal hObjPbar_ne, ← ENNReal.ofReal_toReal hObjσ_ne,
      ← type2Obj_eq_toReal_lintegralType2Obj hL0P hLPbar h.1 hkl_top,
      ← type2Obj_eq_toReal_lintegralType2Obj hL0_σ hL_σ h.1 hkl_σ]
    exact ENNReal.ofReal_le_ofReal hle_real
  refine ⟨hineq, fun _ ↦ ⟨fun heq ↦ ?_, fun hσeq ↦ by rw [hσeq]⟩⟩
  have hσ_ne : lintegralType2Obj Q L lam σ ≠ ⊤ := heq ▸ hObjPbar_ne
  rw [lintegralType2Obj_def, ne_eq, ENNReal.add_eq_top, not_or] at hσ_ne
  have hL_σ : Integrable L σ :=
    (lintegral_ofReal_ne_top_iff_integrable hL_meas.aestronglyMeasurable hL0_σ).mp hσ_ne.1
  have hkl_σ : InformationTheory.klDiv Q σ ≠ ⊤ := by
    intro htop
    exact hσ_ne.2 (ENNReal.mul_eq_top.mpr (Or.inl ⟨(ENNReal.ofReal_pos.mpr h.1).ne', htop⟩))
  obtain ⟨hdiff, hsing_nn, hg_nn, hg_int⟩ :=
    type2Obj_sub_type2Obj_type2Measure h hQσ hL_σ hpos_sing hposPac hkl_σ hkl_top
  have hObj_eq : type2Obj Q L lam σ = type2Obj Q L lam Pbar := by
    rw [type2Obj_eq_toReal_lintegralType2Obj hL0_σ hL_σ h.1 hkl_σ,
      type2Obj_eq_toReal_lintegralType2Obj hL0P hLPbar h.1 hkl_top, heq]
  have hg_int_nn : 0 ≤ ∫ θ, ((Pac.rnDeriv Pbar θ).toReal - 1 - llr Pac Pbar θ) ∂Q :=
    integral_nonneg_of_ae hg_nn
  have hg_zero : ∫ θ, ((Pac.rnDeriv Pbar θ).toReal - 1 - llr Pac Pbar θ) ∂Q = 0 := by
    nlinarith [h.1]
  have hae_g0 : (fun θ ↦ (Pac.rnDeriv Pbar θ).toReal - 1 - llr Pac Pbar θ) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_zero
  have : IsFiniteMeasure Pac := isFiniteMeasure_of_le σ (Measure.withDensity_rnDeriv_le σ Q)
  have hPacQ : Pac ≪ Q := withDensity_absolutelyContinuous Q _
  have hQPac : Q ≪ Pac := Measure.absolutelyContinuous_withDensity_rnDeriv hQσ
  have hQPbar : Q ≪ Pbar := absolutelyContinuous_type2Measure h
  have hPacPbar : Pac ≪ Pbar := hPacQ.trans hQPbar
  have hrn_ae_one : Pac.rnDeriv Pbar =ᵐ[Pbar] 1 := by
    refine (type2Measure_absolutelyContinuous Q L lam beta).ae_le ?_
    filter_upwards [hae_g0, hQPac.ae_le (Measure.rnDeriv_pos hPacPbar),
      hQPbar.ae_le (Measure.rnDeriv_lt_top Pac Pbar)] with θ hg0 hpos hlt
    have hu_pos : 0 < (Pac.rnDeriv Pbar θ).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
    have hu_one : (Pac.rnDeriv Pbar θ).toReal = 1 := by
      by_contra hne
      have hlt_log := Real.log_lt_sub_one_of_pos hu_pos hne
      simp only [llr_def, Pi.zero_apply] at hg0 hlt_log
      linarith
    exact (ENNReal.toReal_eq_one_iff _).mp hu_one
  have hPac_eq : Pac = Pbar := (Measure.rnDeriv_eq_one_iff_eq hPacPbar).mp hrn_ae_one
  have hsing_univ : Psing Set.univ = 0 := by
    have huniv : Psing Set.univ + Pbar Set.univ = 1 := by
      rw [← hPac_eq, ← add_apply, Measure.singularPart_add_rnDeriv σ Q, measure_univ]
    rw [measure_univ (μ := Pbar)] at huniv
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa only [zero_add] using huniv)
  have hsing_zero : Psing = 0 := Measure.measure_univ_eq_zero.mp hsing_univ
  calc
    σ = Psing + Pac := (Measure.singularPart_add_rnDeriv σ Q).symm
    _ = Pbar := by rw [hsing_zero, zero_add, hPac_eq]

end BregmanVariationalProofs

section CircleVariational

/-- Ancillary optimality inequality over `circleSet Q`: under `IsType2Param Q L lam beta` and
`0 ≤ᵐ[Q] L`, `type2Measure Q L lam beta` minimizes `lintegralType2Obj Q L lam` among all
`σ ∈ circleSet Q`, requiring no integrability on `L` or `log (beta + L)`. -/
theorem lintegralType2Obj_type2Measure_le_of_mem_circleSet {Q σ : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) (hσ : σ ∈ circleSet Q) :
    lintegralType2Obj Q L lam (type2Measure Q L lam beta) ≤ lintegralType2Obj Q L lam σ := by
  obtain ⟨hσP, hQσ, hσQ⟩ := mem_circleSet_iff.mp hσ
  have hL0P : 0 ≤ᵐ[type2Measure Q L lam beta] L :=
    (type2Measure_absolutelyContinuous Q L lam beta).ae_le hL0
  have hsing0 : σ.singularPart Q = 0 := Measure.singularPart_eq_zero_of_ac hσQ
  have hPac_ac : Q.withDensity (σ.rnDeriv Q) ≪ Q := withDensity_absolutelyContinuous Q _
  exact (le_and_eq_iff_of_variational h hL0P hQσ (h.2.1.mono_ac hσQ) (hσQ.ae_le hL0)
    (by simp [hsing0]) (hPac_ac.ae_le (h.2.2.1.mono fun _ hθ ↦ hθ.le))).1

/-- `type2Measure Q L lam beta` is a minimizer of the ancillary problem over `circleSet Q`. -/
theorem isType2CircleMinimizer_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hL0 : 0 ≤ᵐ[Q] L) {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    IsType2CircleMinimizer Q L lam (type2Measure Q L lam beta) :=
  ⟨type2Measure_mem_circleSet h, fun _ hσ ↦
    lintegralType2Obj_type2Measure_le_of_mem_circleSet hL0 h hσ⟩

/-- Sharp uniqueness of the ancillary minimizer over `circleSet Q`: when
`klDiv Q (type2Measure Q L lam beta) ≠ ⊤`, a measure minimizes `lintegralType2Obj Q L lam` over
`circleSet Q` if and only if it equals `type2Measure Q L lam beta`. -/
theorem isType2CircleMinimizer_iff_eq_type2Measure {Q P : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hkl : InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤) :
    IsType2CircleMinimizer Q L lam P ↔ P = type2Measure Q L lam beta := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸ isType2CircleMinimizer_type2Measure hL0 h⟩
  obtain ⟨hPP, hQP, hPQ⟩ := mem_circleSet_iff.mp hP.1
  have hL0Pbar : 0 ≤ᵐ[type2Measure Q L lam beta] L :=
    (type2Measure_absolutelyContinuous Q L lam beta).ae_le hL0
  have hsing0 : P.singularPart Q = 0 := Measure.singularPart_eq_zero_of_ac hPQ
  have hPac_ac : Q.withDensity (P.rnDeriv Q) ≪ Q := withDensity_absolutelyContinuous Q _
  obtain ⟨hle, heq⟩ := le_and_eq_iff_of_variational h hL0Pbar hQP
    (h.2.1.mono_ac hPQ) (hPQ.ae_le hL0)
    (by simp [hsing0]) (hPac_ac.ae_le (h.2.2.1.mono fun _ hθ ↦ hθ.le))
  exact (heq hkl).mp (le_antisymm hle (hP.2 _ (type2Measure_mem_circleSet h)))

/-- Corollary of `isType2CircleMinimizer_iff_eq_type2Measure` assuming `Integrable L Q`. -/
theorem isType2CircleMinimizer_iff_eq_type2Measure_of_integrable {Q P : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) (hLQ : Integrable L Q)
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    IsType2CircleMinimizer Q L lam P ↔ P = type2Measure Q L lam beta :=
  isType2CircleMinimizer_iff_eq_type2Measure hL0 h
    (klDiv_Q_type2Measure_ne_top_of_integrable h hLQ)

/-- Real-valued ancillary variational optimality over `circleSet Q`. -/
theorem type2Obj_type2Measure_le_of_mem_circleSet {Q σ : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hkl : InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤)
    (hσ : σ ∈ circleSet Q) (hLσ : Integrable L σ) (hklσ : InformationTheory.klDiv Q σ ≠ ⊤) :
    type2Obj Q L lam (type2Measure Q L lam beta) ≤ type2Obj Q L lam σ := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  have hLPbar : Integrable L (type2Measure Q L lam beta) := integrable_type2Measure h
  have hL0Pbar : 0 ≤ᵐ[type2Measure Q L lam beta] L :=
    (type2Measure_absolutelyContinuous Q L lam beta).ae_le hL0
  have hL0σ : 0 ≤ᵐ[σ] L := hσ.2.2.ae_le hL0
  rw [type2Obj_eq_toReal_lintegralType2Obj hL0Pbar hLPbar h.1 hkl,
    type2Obj_eq_toReal_lintegralType2Obj hL0σ hLσ h.1 hklσ]
  refine ENNReal.toReal_mono ?_ (lintegralType2Obj_type2Measure_le_of_mem_circleSet hL0 h hσ)
  rw [lintegralType2Obj_def]
  refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hklσ⟩
  rw [← ofReal_expectedEmpiricalRisk_eq_lintegral hLσ hL0σ]
  exact ENNReal.ofReal_ne_top

end CircleVariational

section GlobalType2Variational

/-- Global Type-II ERM-RER optimality over `triangleDownSet Q` ($\bigtriangledown_Q$): under
`IsType2Param Q L lam beta`, measurable nonnegative `L`, and global nonnegativity
`∀ θ, 0 ≤ beta + L θ`, `type2Measure Q L lam beta` achieves the minimum extended objective over
all `σ ∈ triangleDownSet Q`. -/
theorem lintegralType2Obj_type2Measure_le_of_mem_triangleDownSet {Q σ : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ)
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) (hbeta0 : ∀ θ, 0 ≤ beta + L θ)
    (hσ : σ ∈ triangleDownSet Q) :
    lintegralType2Obj Q L lam (type2Measure Q L lam beta) ≤ lintegralType2Obj Q L lam σ := by
  have : IsProbabilityMeasure σ := hσ.1
  have hQσ : Q ≪ σ := hσ.2
  have hL0Pbar : 0 ≤ᵐ[type2Measure Q L lam beta] L := ae_of_all _ hL0
  exact (le_and_eq_iff_of_variational h hL0Pbar hQσ hLm.aemeasurable (ae_of_all _ hL0)
    (ae_of_all _ hbeta0) (ae_of_all _ hbeta0)).1

/-- `type2Measure Q L lam beta` is a minimizer of the Type-II ERM-RER problem over
`triangleDownSet Q` under global nonnegativity of `beta + L`. -/
theorem isType2Minimizer_type2Measure {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hbeta0 : ∀ θ, 0 ≤ beta + L θ) :
    IsType2Minimizer Q L lam (type2Measure Q L lam beta) :=
  ⟨type2Measure_mem_triangleDownSet h, fun _ hσ ↦
    lintegralType2Obj_type2Measure_le_of_mem_triangleDownSet hLm hL0 h hbeta0 hσ⟩

/-- Characterization of infinite objective value when forward KL is infinite: if
`klDiv Q (type2Measure Q L lam beta) = ⊤`, then every `σ ∈ triangleDownSet Q` also achieves `⊤`. -/
theorem lintegralType2Obj_eq_top_of_klDiv_eq_top {Q σ : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) (hbeta0 : ∀ θ, 0 ≤ beta + L θ)
    (hkl_top : InformationTheory.klDiv Q (type2Measure Q L lam beta) = ⊤)
    (hσ : σ ∈ triangleDownSet Q) :
    lintegralType2Obj Q L lam σ = ⊤ := by
  have : IsProbabilityMeasure σ := hσ.1
  exact lintegralType2Obj_eq_top_of_ac_bound h hkl_top hσ.2 hLm.aemeasurable (ae_of_all _ hL0)
    (ae_of_all _ hbeta0)

/-- Sharp uniqueness of the Type-II ERM-RER minimizer over `triangleDownSet Q`: assuming global
nonnegativity `∀ θ, 0 ≤ beta + L θ` and finite forward KL `klDiv Q type2Measure ≠ ⊤`, a measure
minimizes `lintegralType2Obj Q L lam` over `triangleDownSet Q` iff it equals `type2Measure`. -/
theorem isType2Minimizer_iff_eq_type2Measure {Q P : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) (hbeta0 : ∀ θ, 0 ≤ beta + L θ)
    (hkl : InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤) :
    IsType2Minimizer Q L lam P ↔ P = type2Measure Q L lam beta := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸ isType2Minimizer_type2Measure hLm hL0 h hbeta0⟩
  have : IsProbabilityMeasure P := hP.1.1
  have hL0Pbar : 0 ≤ᵐ[type2Measure Q L lam beta] L := ae_of_all _ hL0
  obtain ⟨hle, heq⟩ := le_and_eq_iff_of_variational h hL0Pbar hP.1.2 hLm.aemeasurable
    (ae_of_all _ hL0) (ae_of_all _ hbeta0) (ae_of_all _ hbeta0)
  exact (heq hkl).mp (le_antisymm hle (hP.2 _ (type2Measure_mem_triangleDownSet h)))

/-- Sharp uniqueness of the Type-II ERM-RER minimizer over `triangleDownSet Q` under
`Integrable L Q`. -/
theorem isType2Minimizer_iff_eq_type2Measure_of_integrable {Q P : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ)
    (hLQ : Integrable L Q) {lam beta : ℝ} (h : IsType2Param Q L lam beta)
    (hbeta0 : ∀ θ, 0 ≤ beta + L θ) :
    IsType2Minimizer Q L lam P ↔ P = type2Measure Q L lam beta :=
  isType2Minimizer_iff_eq_type2Measure hLm hL0 h hbeta0
    (klDiv_Q_type2Measure_ne_top_of_integrable h hLQ)

/-- Real-valued global Type-II optimality inequality over `triangleDownSet Q`. -/
theorem type2Obj_type2Measure_le_of_mem_triangleDownSet {Q σ : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) (hbeta0 : ∀ θ, 0 ≤ beta + L θ)
    (hkl : InformationTheory.klDiv Q (type2Measure Q L lam beta) ≠ ⊤)
    (hσ : σ ∈ triangleDownSet Q) (hLσ : Integrable L σ) (hklσ : InformationTheory.klDiv Q σ ≠ ⊤) :
    type2Obj Q L lam (type2Measure Q L lam beta) ≤ type2Obj Q L lam σ := by
  have : IsProbabilityMeasure (type2Measure Q L lam beta) := isProbabilityMeasure_type2Measure h
  have hLPbar : Integrable L (type2Measure Q L lam beta) := integrable_type2Measure h
  have hL0_ae : 0 ≤ᵐ[type2Measure Q L lam beta] L := ae_of_all _ hL0
  have hL0σ : 0 ≤ᵐ[σ] L := ae_of_all _ hL0
  rw [type2Obj_eq_toReal_lintegralType2Obj hL0_ae hLPbar h.1 hkl,
    type2Obj_eq_toReal_lintegralType2Obj hL0σ hLσ h.1 hklσ]
  refine ENNReal.toReal_mono ?_
    (lintegralType2Obj_type2Measure_le_of_mem_triangleDownSet hLm hL0 h hbeta0 hσ)
  rw [lintegralType2Obj_def]
  refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hklσ⟩
  rw [← ofReal_expectedEmpiricalRisk_eq_lintegral hLσ hL0σ]
  exact ENNReal.ofReal_ne_top

/-- `IsLeast` characterization of the Type-II ERM-RER minimum over `circleSet Q`. -/
theorem isLeast_lintegralType2Obj_circleSet {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hL0 : 0 ≤ᵐ[Q] L) {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    IsLeast ((lintegralType2Obj Q L lam) '' circleSet Q)
      (lintegralType2Obj Q L lam (type2Measure Q L lam beta)) :=
  ⟨⟨type2Measure Q L lam beta, type2Measure_mem_circleSet h, rfl⟩,
    by rintro _ ⟨σ, hσ, rfl⟩; exact lintegralType2Obj_type2Measure_le_of_mem_circleSet hL0 h hσ⟩

/-- `IsLeast` characterization of the Type-II ERM-RER minimum over `triangleDownSet Q`. -/
theorem isLeast_lintegralType2Obj_triangleDownSet {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) (hbeta0 : ∀ θ, 0 ≤ beta + L θ) :
    IsLeast ((lintegralType2Obj Q L lam) '' triangleDownSet Q)
      (lintegralType2Obj Q L lam (type2Measure Q L lam beta)) :=
  ⟨⟨type2Measure Q L lam beta, type2Measure_mem_triangleDownSet h, rfl⟩,
    by
      rintro _ ⟨σ, hσ, rfl⟩
      exact lintegralType2Obj_type2Measure_le_of_mem_triangleDownSet hLm hL0 h hbeta0 hσ⟩

/-- Equality of infimal extended objectives over `triangleDownSet Q` ($\bigtriangledown_Q$) and
the mutually absolutely continuous restriction `circleSet Q` ($\bigcirc_Q$). -/
theorem sInf_lintegralType2Obj_triangleDownSet_eq_circleSet {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ)
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) (hbeta0 : ∀ θ, 0 ≤ beta + L θ) :
    sInf ((lintegralType2Obj Q L lam) '' triangleDownSet Q) =
      sInf ((lintegralType2Obj Q L lam) '' circleSet Q) := by
  rw [(isLeast_lintegralType2Obj_triangleDownSet hLm hL0 h hbeta0).csInf_eq,
    (isLeast_lintegralType2Obj_circleSet (ae_of_all _ hL0) h).csInf_eq]

end GlobalType2Variational

end Papers.arxiv_2410_02833
