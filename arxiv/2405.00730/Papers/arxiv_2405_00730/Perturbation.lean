module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00730.BoundedPositive
public import Papers.arxiv_2405_00730.Comparison

import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Perturbation Theorem and Kametaka-Type Dirac Potential

This module formalizes the second half of Section 4 (`\label{sec:cp-pt}`) of *Two-step
minimization approach to an $L^\infty$-constrained variational problem with a generalized
potential* (`arXiv:2405.00730`), proved unconditionally under standard Lean axioms:

1. **Perturbation theorem** (Theorem `\ref{limv}`, `\eqref{limFa}`):
   `mVal_add_eq_and_minimizersSet_subset` and `mVal_add_eq_and_minimizersSet_subset_toReal`,
   showing $m(V + \mu) = m(V)$ and $M(V + \mu) \subseteq M(V)$ for a bounded positive potential
   $V$ satisfying $m(V) = \lim_{a \to \pm\infty} F(a; V)$ and a nonnegative perturbation
   $\mu \in L^p(\mathbb{R}) + \mathcal{M}_1(\mathbb{R})$ ($1 \le p < \infty$).
2. **Constant plus Dirac delta potential** (Theorem `\ref{kam2}`):
   `kametaka_dirac_mVal` and `kametaka_dirac_sobolevIneq`, establishing
   $m(\alpha + \beta \delta_0) = 2\sqrt{\alpha} - \max(-\beta, 0)$ and the best constant
   $(2\sqrt{\alpha} - \max(-\beta, 0))^{-1/2}$ for the Sobolev-type inequality when
   $2\sqrt{\alpha} + \beta > 0$.

## Main declarations

* `Papers.«arxiv-2405.00730».mVal_add_eq_and_minimizersSet_subset` and
  `Papers.«arxiv-2405.00730».mVal_add_eq_and_minimizersSet_subset_toReal`: Theorem `\ref{limv}`
  (`\eqref{limFa}`).
* `Papers.«arxiv-2405.00730».kametaka_dirac_mVal` and
  `Papers.«arxiv-2405.00730».kametaka_dirac_sobolevIneq`: Theorem `\ref{kam2}`.

## Source correspondence

* Section 4 (`\label{sec:cp-pt}`, Theorem `\ref{limv}`, `\eqref{limFa}`, Theorem `\ref{kam2}`,
  `\eqref{e1}`, `\eqref{e2}`) of `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

private lemma zero_lt_mVal_of_isBoundedPositive {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) : 0 < mVal (ofLp ⊤ V₀) := by
  let v₀ : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  have hv₀ : 0 < v₀ := isBoundedPositive_iff.mp hV₀
  let c : ℝ := 2 * min 1 v₀
  have hc_pos : 0 < c := mul_pos two_pos (lt_min one_pos hv₀)
  have hle : ((c : ℝ) : EReal) ≤ mVal (ofLp ⊤ V₀) := by
    rw [le_mVal_iff]
    intro u hu
    rw [EReal.coe_le_coe_iff, rayleigh_def,
      le_div_iff₀ (sq_pos_of_pos ((realLineSupNorm_pos_iff u).mpr hu))]
    have h1 : min 1 v₀ * ‖u‖ ^ 2 ≤ energy u (ofLp ⊤ V₀) := by
      rw [energy_ofLp_top_eq]; exact min_one_essInf_mul_norm_sq_le_weightedInner hV₀ u
    have h2 : 2 * (realLineSupNorm u) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (realLineSupNorm_nonneg u)
        (realLineSupNorm_le_inv_sqrt_two_mul_norm u) 2
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith
    have hmin_nn : 0 ≤ min 1 v₀ := (lt_min one_pos hv₀).le
    calc c * (realLineSupNorm u) ^ 2
        = min 1 v₀ * (2 * (realLineSupNorm u) ^ 2) := by dsimp only [c]; ring
      _ ≤ min 1 v₀ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hmin_nn
      _ ≤ energy u (ofLp ⊤ V₀) := h1
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hc_pos) hle

private lemma tendsto_atTop_atBot_of_abs_lt {f : ℝ → ℝ}
    (hmain : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ a : ℝ, M < |a| → |f a| < ε) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hmain ε hε
    refine ⟨max M 0 + 1, fun a ha ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact hM a ((lt_of_le_of_lt (le_max_left M 0) (by linarith)).trans_le (le_abs_self a))
  · obtain ⟨M, hM⟩ := hmain ε hε
    refine eventually_atBot.mpr ⟨-(max M 0 + 1), fun a ha ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact hM a ((lt_of_le_of_lt (le_max_left M 0) (by linarith)).trans_le (neg_le_abs a))

private lemma tendsto_ofSignedMeasure_atTop_atBot (μ₁ : SignedMeasureBV) {c : ℝ}
    (hc : 0 < c) (u : ℝ → H1R)
    (hbd : ∀ a x : ℝ, |realLineEval (u a) x| ≤ Real.exp (-c * |x - a|)) :
    Tendsto (fun a : ℝ ↦ (ofSignedMeasure μ₁).val (u a) (u a)) atTop (𝓝 0) ∧
      Tendsto (fun a : ℝ ↦ (ofSignedMeasure μ₁).val (u a) (u a)) atBot (𝓝 0) := by
  let ν := μ₁.toSignedMeasure.variation
  let p := μ₁.toSignedMeasure.toJordanDecomposition.posPart
  let n := μ₁.toSignedMeasure.toJordanDecomposition.negPart
  have hvar := SignedMeasure.totalVariation_eq_variation μ₁.toSignedMeasure
  have hfin_var : IsFiniteMeasure ν := inferInstance
  have hfin_tot : IsFiniteMeasure (SignedMeasure.totalVariation μ₁.toSignedMeasure) := by
    rwa [hvar]
  have hfin_p : IsFiniteMeasure p :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ₁.toSignedMeasure)
      (Measure.le_add_right le_rfl)
  have hfin_n : IsFiniteMeasure n :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ₁.toSignedMeasure)
      (Measure.le_add_left le_rfl)
  have hsq_bd : ∀ a x : ℝ, (realLineEval (u a) x) ^ 2 ≤ Real.exp (-2 * c * |x - a|) :=
    fun a x ↦ by
      calc (realLineEval (u a) x) ^ 2 = |realLineEval (u a) x| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.exp (-c * |x - a|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd a x) 2
        _ = Real.exp (-2 * c * |x - a|) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_le_one : ∀ a x : ℝ, Real.exp (-2 * c * |x - a|) ≤ 1 := fun a x ↦
    Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hc.le)
        (abs_nonneg (x - a))
  have hint_sq_ν : ∀ a : ℝ, Integrable (fun x ↦ (realLineEval (u a) x) ^ 2) ν := fun a ↦
    Integrable.of_bound ((continuous_realLineEval (u a)).pow 2).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hsq_bd a x).trans (hexp_le_one a x))
  have hle_ν : ∀ a : ℝ, |(ofSignedMeasure μ₁).val (u a) (u a)| ≤
      ∫ x, (realLineEval (u a) x) ^ 2 ∂ν := fun a ↦ by
    have hint_vm : μ₁.toSignedMeasure.Integrable (fun x ↦ realLineEval (u a) x *
        realLineEval (u a) x) :=
      (hint_sq_ν a).congr (Eventually.of_forall fun x ↦ sq _)
    have hsplit := VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
      μ₁.toSignedMeasure hint_vm
    have hp_le_ν : p ≤ ν := by dsimp only [ν, p]; rw [← hvar]; exact Measure.le_add_right le_rfl
    have hn_le_ν : n ≤ ν := by dsimp only [ν, n]; rw [← hvar]; exact Measure.le_add_left le_rfl
    have hp_int := (hint_sq_ν a).mono_measure hp_le_ν
    have hn_int := (hint_sq_ν a).mono_measure hn_le_ν
    have heq_p : ∫ x, realLineEval (u a) x * realLineEval (u a) x ∂p =
        ∫ x, (realLineEval (u a) x) ^ 2 ∂p :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (sq _).symm)
    have heq_n : ∫ x, realLineEval (u a) x * realLineEval (u a) x ∂n =
        ∫ x, (realLineEval (u a) x) ^ 2 ∂n :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (sq _).symm)
    have hadd_ν : ∫ x, (realLineEval (u a) x) ^ 2 ∂p +
        ∫ x, (realLineEval (u a) x) ^ 2 ∂n = ∫ x, (realLineEval (u a) x) ^ 2 ∂ν := by
      have hν_eq : ν = p + n := hvar.symm
      rw [hν_eq, integral_add_measure hp_int hn_int]
    rw [ofSignedMeasure_apply, hsplit, heq_p, heq_n]
    calc |∫ x, (realLineEval (u a) x) ^ 2 ∂p - ∫ x, (realLineEval (u a) x) ^ 2 ∂n|
        ≤ |∫ x, (realLineEval (u a) x) ^ 2 ∂p| + |∫ x, (realLineEval (u a) x) ^ 2 ∂n| :=
          abs_sub _ _
      _ = ∫ x, (realLineEval (u a) x) ^ 2 ∂p + ∫ x, (realLineEval (u a) x) ^ 2 ∂n := by
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
            abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      _ = ∫ x, (realLineEval (u a) x) ^ 2 ∂ν := hadd_ν
  refine tendsto_atTop_atBot_of_abs_lt fun ε hε ↦ ?_
  let J : ℕ → Set ℝ := fun R ↦ (Icc (-(R : ℝ)) (R : ℝ))ᶜ
  have hJ_anti : Antitone J := fun R₁ R₂ hR x hx hmem ↦ hx (by
    have hle : (R₁ : ℝ) ≤ (R₂ : ℝ) := Nat.cast_le.mpr hR
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
  have hJ_inter : (⋂ R : ℕ, J R) = ∅ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_forall,
      not_not, J]
    obtain ⟨R, hR⟩ := exists_nat_gt |x|
    obtain ⟨hx1, hx2⟩ := abs_lt.mp hR
    exact ⟨R, hx1.le, hx2.le⟩
  have hJ_tend : Tendsto (fun R : ℕ ↦ ν (J R)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun R ↦ measurableSet_Icc.compl.nullMeasurableSet) hJ_anti ⟨0, measure_ne_top ν _⟩
    rwa [hJ_inter, measure_empty] at h
  obtain ⟨R, hR_lt⟩ := eventually_atTop.mp
    (hJ_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2))))
  have hJR_real : ν.real (J R) < ε / 2 := by
    rw [measureReal_def]
    calc (ν (J R)).toReal < (ENNReal.ofReal (ε / 2)).toReal :=
          (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr
            (hR_lt R le_rfl)
      _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
  have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-2 * c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hδ_lim : Tendsto (fun t : ℝ ↦ (ν.real Set.univ + 1) * Real.exp (-2 * c * t))
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hexp_tend
  obtain ⟨δ, hδ_lt⟩ := eventually_atTop.mp
    (hδ_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2)))
  let δ₀ : ℝ := max δ 0
  have hδ₀_lt : (ν.real Set.univ + 1) * Real.exp (-2 * c * δ₀) < ε / 2 :=
    hδ_lt δ₀ (le_max_left δ 0)
  refine ⟨(R : ℝ) + δ₀, fun a ha ↦ ?_⟩
  have h_tail : ∫ x in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, (realLineEval (u a) x) ^ 2 ∂ν < ε / 2 := by
    have hle_one : ∫ x in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, (realLineEval (u a) x) ^ 2 ∂ν ≤
        ∫ _ in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, (1 : ℝ) ∂ν :=
      setIntegral_mono_on (hint_sq_ν a).integrableOn (integrable_const 1).integrableOn
        measurableSet_Icc.compl fun x _ ↦ (hsq_bd a x).trans (hexp_le_one a x)
    have hconst : ∫ _ in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, (1 : ℝ) ∂ν = ν.real (J R) := by
      simp [J, measureReal_def]
    linarith only [hle_one, hconst, hJR_real]
  have h_core : ∫ x in Icc (-(R : ℝ)) (R : ℝ), (realLineEval (u a) x) ^ 2 ∂ν < ε / 2 := by
    have hpt_core : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ),
        (realLineEval (u a) x) ^ 2 ≤ Real.exp (-2 * c * δ₀) := fun x hx ↦ by
      have hxR : |x| ≤ (R : ℝ) := abs_le.mpr hx
      have hdist : δ₀ ≤ |x - a| := by
        have htri : |a| - |x| ≤ |a - x| := abs_sub_abs_le_abs_sub a x
        rw [abs_sub_comm] at htri
        linarith only [ha, hxR, htri]
      have hexp_arg : -2 * c * |x - a| ≤ -2 * c * δ₀ :=
        mul_le_mul_of_nonpos_left hdist (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hc.le)
      exact (hsq_bd a x).trans (Real.exp_le_exp.mpr hexp_arg)
    have hle_c : ∫ x in Icc (-(R : ℝ)) (R : ℝ), (realLineEval (u a) x) ^ 2 ∂ν ≤
        Real.exp (-2 * c * δ₀) * ν.real (Icc (-(R : ℝ)) (R : ℝ)) := by
      refine (setIntegral_mono_on (hint_sq_ν a).integrableOn (integrable_const _).integrableOn
        measurableSet_Icc hpt_core).trans_eq ?_
      simp [measureReal_def, mul_comm]
    have hmeas_le : ν.real (Icc (-(R : ℝ)) (R : ℝ)) ≤ ν.real Set.univ :=
      measureReal_mono (subset_univ _)
    have hexp_nn : 0 ≤ Real.exp (-2 * c * δ₀) := Real.exp_nonneg _
    have hmul : Real.exp (-2 * c * δ₀) * ν.real (Icc (-(R : ℝ)) (R : ℝ)) ≤
        (ν.real Set.univ + 1) * Real.exp (-2 * c * δ₀) := by
      have h1 : Real.exp (-2 * c * δ₀) * ν.real (Icc (-(R : ℝ)) (R : ℝ)) ≤
          Real.exp (-2 * c * δ₀) * (ν.real Set.univ + 1) :=
        mul_le_mul_of_nonneg_left (hmeas_le.trans (le_add_of_nonneg_right zero_le_one)) hexp_nn
      linarith only [h1]
    linarith only [hle_c, hmul, hδ₀_lt]
  calc |(ofSignedMeasure μ₁).val (u a) (u a)|
      ≤ ∫ x, (realLineEval (u a) x) ^ 2 ∂ν := hle_ν a
    _ = (∫ x in Icc (-(R : ℝ)) (R : ℝ), (realLineEval (u a) x) ^ 2 ∂ν) +
          ∫ x in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, (realLineEval (u a) x) ^ 2 ∂ν :=
        (integral_add_compl measurableSet_Icc (hint_sq_ν a)).symm
    _ < ε / 2 + ε / 2 := add_lt_add h_core h_tail
    _ = ε := add_halves ε

private lemma tendsto_ofLp_atTop_atBot {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (μ₀ : Lp ℝ p (volume : Measure ℝ)) {c : ℝ} (hc : 0 < c) (u : ℝ → H1R)
    (hbd : ∀ a x : ℝ, |realLineEval (u a) x| ≤ Real.exp (-c * |x - a|)) :
    Tendsto (fun a : ℝ ↦ (ofLp p μ₀).val (u a) (u a)) atTop (𝓝 0) ∧
      Tendsto (fun a : ℝ ↦ (ofLp p μ₀).val (u a) (u a)) atBot (𝓝 0) := by
  by_cases hp1 : p = 1
  · subst hp1
    simpa only [ofLp_one_eq_ofSignedMeasure] using
      tendsto_ofSignedMeasure_atTop_atBot (lpOneToSignedMeasure μ₀) hc u hbd
  · have hp_ge : 1 ≤ p := Fact.out
    have hp_gt : 1 < p := lt_of_le_of_ne hp_ge (Ne.symm hp1)
    have hp_pos : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp_gt).ne'
    have hp_real_gt : 1 < p.toReal := by
      simpa using ENNReal.toReal_strict_mono hp_top hp_gt
    have hp_real_pos : 0 < p.toReal := zero_lt_one.trans hp_real_gt
    let q_r : ℝ := p.toReal.conjExponent
    have hpq : p.toReal.HolderConjugate q_r := Real.HolderConjugate.conjExponent hp_real_gt
    have hq_pos : 0 < q_r := zero_lt_one.trans hpq.symm.lt
    have hsq_bd : ∀ a x : ℝ, (realLineEval (u a) x) ^ 2 ≤ Real.exp (-2 * c * |x - a|) :=
      fun a x ↦ by
        calc (realLineEval (u a) x) ^ 2 = |realLineEval (u a) x| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.exp (-c * |x - a|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd a x) 2
          _ = Real.exp (-2 * c * |x - a|) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h_int_full : ∀ a : ℝ,
        Integrable (fun x ↦ (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2) volume := fun a ↦
      (integrable_lp_mul_realLineEval μ₀ (u a) (u a)).congr
        (Eventually.of_forall fun x ↦ by ring)
    let cq : ℝ := q_r * c
    have hcq_pos : 0 < cq := mul_pos hq_pos hc
    have hLq_bound : ∀ a : ℝ,
        (∫⁻ x, ‖(realLineEval (u a) x) ^ 2‖ₑ ^ q_r) ^ (1 / q_r) ≤
          ENNReal.ofReal ((cq⁻¹) ^ (1 / q_r)) := fun a ↦ by
      have hexp_int : Integrable (fun x ↦ Real.exp (-2 * cq * |x - a|)) volume := by
        have heq : (fun x ↦ Real.exp (-2 * cq * |x - a|)) =
            fun x ↦ realLineEval (realLineExp a cq hcq_pos) x *
              realLineEval (realLineExp a cq hcq_pos) x := by
          ext x; rw [realLineEval_realLineExp, ← Real.exp_add]; congr 1; ring
        rw [heq]
        exact integrable_realLineEval_mul _ _
      have hexp_val : ∫ x, Real.exp (-2 * cq * |x - a|) = cq⁻¹ := by
        have h1 : ∫ x, Real.exp (-2 * cq * |x - a|) =
            ‖h1ValueL (realLineExp a cq hcq_pos)‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL (realLineExp a cq hcq_pos))]
          refine integral_congr_ae ?_
          filter_upwards [h1ValueL_ae_eq_realLineEval (realLineExp a cq hcq_pos)] with x hx
          rw [hx, realLineEval_realLineExp, Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add]
          congr 1; ring
        rw [h1, norm_h1ValueL_realLineExp_sq a cq hcq_pos]
      have hlint_le : ∫⁻ x, ‖(realLineEval (u a) x) ^ 2‖ₑ ^ q_r ≤ ENNReal.ofReal (cq⁻¹) := by
        have hmono : ∀ x : ℝ, ‖(realLineEval (u a) x) ^ 2‖ₑ ^ q_r ≤
            ENNReal.ofReal (Real.exp (-2 * cq * |x - a|)) := fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hq_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((realLineEval (u a) x) ^ 2) ^ q_r
              ≤ (Real.exp (-2 * c * |x - a|)) ^ q_r :=
                Real.rpow_le_rpow (sq_nonneg _) (hsq_bd a x) hq_pos.le
            _ = Real.exp (-2 * c * |x - a| * q_r) := by rw [← Real.exp_mul]
            _ = Real.exp (-2 * cq * |x - a|) := by dsimp only [cq]; ring_nf
        refine (lintegral_mono hmono).trans_eq ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
          (Eventually.of_forall fun _ ↦ Real.exp_nonneg _), hexp_val]
      calc (∫⁻ x, ‖(realLineEval (u a) x) ^ 2‖ₑ ^ q_r) ^ (1 / q_r)
          ≤ (ENNReal.ofReal (cq⁻¹)) ^ (1 / q_r) := ENNReal.rpow_le_rpow hlint_le (by positivity)
        _ = ENNReal.ofReal ((cq⁻¹) ^ (1 / q_r)) :=
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hcq_pos.le) (by positivity)
    let Cq : ℝ := (cq⁻¹) ^ (1 / q_r)
    have hCq_nn : 0 ≤ Cq := Real.rpow_nonneg (inv_nonneg.mpr hcq_pos.le) _
    let J : ℕ → Set ℝ := fun R ↦ (Icc (-(R : ℝ)) (R : ℝ))ᶜ
    have hμ₀_rpow_int : Integrable (fun x : ℝ ↦ |(μ₀ : ℝ → ℝ) x| ^ p.toReal) volume := by
      simpa only [Real.norm_eq_abs] using (Lp.memLp μ₀).integrable_norm_rpow hp_pos hp_top
    let ψ : ℕ → ℝ := fun R ↦ ∫ x, |(J R).indicator (μ₀ : ℝ → ℝ) x| ^ p.toReal
    have hψ_tend : Tendsto ψ atTop (𝓝 0) := by
      have h_ind_int : ∀ R : ℕ,
          AEStronglyMeasurable (fun x ↦ |(J R).indicator (μ₀ : ℝ → ℝ) x| ^ p.toReal) volume :=
        fun R ↦ (continuous_abs.rpow_const fun _ ↦ Or.inr hp_real_pos.le).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable μ₀).indicator measurableSet_Icc.compl)
      have h_bd : ∀ R : ℕ, ∀ᵐ x ∂volume,
          ‖|(J R).indicator (μ₀ : ℝ → ℝ) x| ^ p.toReal‖ ≤ |(μ₀ : ℝ → ℝ) x| ^ p.toReal :=
        fun R ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          by_cases hx : x ∈ J R
          · simp [hx]
          · simp [hx, Real.zero_rpow hp_real_pos.ne', Real.rpow_nonneg (abs_nonneg _) _]
      have h_pt : ∀ᵐ x ∂volume,
          Tendsto (fun R : ℕ ↦ |(J R).indicator (μ₀ : ℝ → ℝ) x| ^ p.toReal) atTop (𝓝 0) := by
        refine Eventually.of_forall fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt |x|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR ↦ ?_⟩)
        have hxR : x ∉ J R := by
          dsimp only [J]
          rw [notMem_compl_iff, mem_Icc]
          exact abs_le.mp (hN.le.trans (Nat.cast_le.mpr hR))
        dsimp only
        rw [indicator_of_notMem hxR, _root_.abs_zero, Real.zero_rpow hp_real_pos.ne']
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (fun x ↦ |(μ₀ : ℝ → ℝ) x| ^ p.toReal) h_ind_int hμ₀_rpow_int h_bd h_pt
    have hψ_rpow_tend : Tendsto (fun R : ℕ ↦ (ψ R) ^ (1 / p.toReal) * Cq) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (1 / p.toReal) * Cq = 0 := by
        rw [Real.zero_rpow (by positivity), zero_mul]
      rw [← h0]
      exact (hψ_tend.rpow_const (Or.inr (by positivity))).mul_const Cq
    refine tendsto_atTop_atBot_of_abs_lt fun ε hε ↦ ?_
    obtain ⟨R, hR_lt⟩ := eventually_atTop.mp
      (hψ_rpow_tend.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2)))
    have hR_lt' : (ψ R) ^ (1 / p.toReal) * Cq < ε / 2 := hR_lt R le_rfl
    have h_tail_le : ∀ a : ℝ,
        |∫ x in J R, (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| ≤
          (ψ R) ^ (1 / p.toReal) * Cq := fun a ↦ by
      have heq_ind : ∫ x in J R, (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2 =
          ∫ x, (J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2 := by
        rw [← integral_indicator measurableSet_Icc.compl]
        simp_rw [Set.indicator_mul_left]
        rfl
      have hint_ind : Integrable
          (fun x ↦ (J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2) volume :=
        ((integrable_indicator_iff measurableSet_Icc.compl).mpr
          (h_int_full a).integrableOn).congr
            (Eventually.of_forall fun _ ↦
              Set.indicator_mul_left (J R) (μ₀ : ℝ → ℝ) (fun x ↦ realLineEval (u a) x ^ 2))
      rw [heq_ind]
      have hnorm_le :
          ENNReal.ofReal |∫ x, (J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| ≤
            ENNReal.ofReal ((ψ R) ^ (1 / p.toReal) * Cq) := by
        have h1 :
            ENNReal.ofReal |∫ x, (J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| ≤
              ∫⁻ x, ‖(J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2‖ₑ := by
          rw [← Real.norm_eq_abs]
          calc ENNReal.ofReal
                ‖∫ x, (J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2‖
              ≤ ENNReal.ofReal
                  (∫ x, ‖(J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2‖) :=
                ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
            _ = ∫⁻ x, ‖(J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2‖ₑ :=
                ofReal_integral_norm_eq_lintegral_eNorm hint_ind
        have hmul_enorm :
            (fun x ↦ ‖(J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2‖ₑ) =
              (fun x ↦ ‖(J R).indicator (μ₀ : ℝ → ℝ) x‖ₑ) *
                (fun x ↦ ‖(realLineEval (u a) x) ^ 2‖ₑ) := by
          ext x; simp [eNorm_mul]
        have h_lp_eq :
            (∫⁻ x, ‖(J R).indicator (μ₀ : ℝ → ℝ) x‖ₑ ^ p.toReal) ^ (1 / p.toReal) =
              ENNReal.ofReal ((ψ R) ^ (1 / p.toReal)) := by
          have hint_ψ : Integrable (fun x : ℝ ↦ |(J R).indicator (μ₀ : ℝ → ℝ) x| ^ p.toReal)
              volume :=
            hμ₀_rpow_int.mono'
              ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_real_pos.le).comp_aestronglyMeasurable
                ((Lp.aestronglyMeasurable μ₀).indicator measurableSet_Icc.compl))
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
                by_cases hx : x ∈ J R <;>
                  simp [hx, Real.zero_rpow hp_real_pos.ne', Real.rpow_nonneg (abs_nonneg _) _])
          have hlint : ∫⁻ x, ‖(J R).indicator (μ₀ : ℝ → ℝ) x‖ₑ ^ p.toReal =
              ENNReal.ofReal (ψ R) := by
            have hfun : (fun x ↦ ‖(J R).indicator (μ₀ : ℝ → ℝ) x‖ₑ ^ p.toReal) =
                fun x ↦ ENNReal.ofReal (|(J R).indicator (μ₀ : ℝ → ℝ) x| ^ p.toReal) := by
              ext x
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
                hp_real_pos.le]
            rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint_ψ
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          have hψ_nn : 0 ≤ ψ R := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          rw [hlint, ENNReal.ofReal_rpow_of_nonneg hψ_nn (by positivity)]
        have hf_meas : AEMeasurable (fun x ↦ ‖(J R).indicator (μ₀ : ℝ → ℝ) x‖ₑ) volume :=
          ((Lp.aestronglyMeasurable μ₀).indicator measurableSet_Icc.compl).eNorm
        have hg_meas : AEMeasurable (fun x ↦ ‖(realLineEval (u a) x) ^ 2‖ₑ) volume :=
          ((continuous_realLineEval (u a)).pow 2).measurable.eNorm.aemeasurable
        calc ENNReal.ofReal
              |∫ x, (J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2|
            ≤ ∫⁻ x, ‖(J R).indicator (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2‖ₑ := h1
          _ = ∫⁻ x, ((fun x ↦ ‖(J R).indicator (μ₀ : ℝ → ℝ) x‖ₑ) *
                (fun x ↦ ‖(realLineEval (u a) x) ^ 2‖ₑ)) x := by rw [hmul_enorm]
          _ ≤ (∫⁻ x, ‖(J R).indicator (μ₀ : ℝ → ℝ) x‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
                (∫⁻ x, ‖(realLineEval (u a) x) ^ 2‖ₑ ^ q_r) ^ (1 / q_r) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf_meas hg_meas
          _ ≤ ENNReal.ofReal ((ψ R) ^ (1 / p.toReal)) * ENNReal.ofReal Cq := by
              rw [h_lp_eq]; exact mul_le_mul_of_nonneg_left (hLq_bound a) (by positivity)
          _ = ENNReal.ofReal ((ψ R) ^ (1 / p.toReal) * Cq) :=
              (ENNReal.ofReal_mul (Real.rpow_nonneg
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)).symm
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hCq_nn)).mp hnorm_le
    have h_core_int : IntegrableOn (μ₀ : ℝ → ℝ) (Icc (-(R : ℝ)) (R : ℝ)) volume := by
      have : IsFiniteMeasure (volume.restrict (Icc (-(R : ℝ)) (R : ℝ))) := ⟨by simp⟩
      exact ((Lp.memLp μ₀).restrict _).integrable hp_ge
    let CR : ℝ := ∫ x in Icc (-(R : ℝ)) (R : ℝ), ‖(μ₀ : ℝ → ℝ) x‖
    have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-2 * c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hδ_lim : Tendsto (fun t : ℝ ↦ (CR + 1) * Real.exp (-2 * c * t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hexp_tend
    obtain ⟨δ, hδ_lt⟩ := eventually_atTop.mp
      (hδ_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2)))
    let δ₀ : ℝ := max δ 0
    have hδ₀_lt : (CR + 1) * Real.exp (-2 * c * δ₀) < ε / 2 := hδ_lt δ₀ (le_max_left δ 0)
    refine ⟨(R : ℝ) + δ₀, fun a ha ↦ ?_⟩
    have heq_ofLp : (ofLp p μ₀).val (u a) (u a) =
        ∫ x, (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2 := by
      rw [ofLp_apply]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [heq_ofLp, ← integral_add_compl (s := Icc (-(R : ℝ)) (R : ℝ)) measurableSet_Icc
      (h_int_full a)]
    have h_core_le :
        |∫ x in Icc (-(R : ℝ)) (R : ℝ), (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| <
          ε / 2 := by
      have hpt : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ),
          ‖(μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2‖ ≤
            Real.exp (-2 * c * δ₀) * ‖(μ₀ : ℝ → ℝ) x‖ := fun x hx ↦ by
        rw [norm_mul, Real.norm_eq_abs ((realLineEval (u a) x) ^ 2),
          abs_of_nonneg (sq_nonneg (realLineEval (u a) x))]
        have hxR : |x| ≤ (R : ℝ) := abs_le.mpr hx
        have hdist : δ₀ ≤ |x - a| := by
          have htri : |a| - |x| ≤ |a - x| := abs_sub_abs_le_abs_sub a x
          rw [abs_sub_comm] at htri
          linarith
        have hexp_le : (realLineEval (u a) x) ^ 2 ≤ Real.exp (-2 * c * δ₀) :=
          (hsq_bd a x).trans (Real.exp_le_exp.mpr (by nlinarith))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      have hnorm_core :
          |∫ x in Icc (-(R : ℝ)) (R : ℝ), (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| ≤
            Real.exp (-2 * c * δ₀) * CR := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (setIntegral_mono_on (h_int_full a).integrableOn.norm
          (h_core_int.norm.const_mul (Real.exp (-2 * c * δ₀))) measurableSet_Icc hpt).trans_eq ?_
        rw [integral_const_mul]
      have hCR_nn : 0 ≤ CR := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
      have hexp_nn : 0 ≤ Real.exp (-2 * c * δ₀) := Real.exp_nonneg _
      nlinarith
    have h_tail_lt : |∫ x in J R, (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| < ε / 2 :=
      (h_tail_le a).trans_lt hR_lt'
    calc |(∫ x in Icc (-(R : ℝ)) (R : ℝ), (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2) +
          (∫ x in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2)|
        ≤ |∫ x in Icc (-(R : ℝ)) (R : ℝ), (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| +
            |∫ x in J R, (μ₀ : ℝ → ℝ) x * (realLineEval (u a) x) ^ 2| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h_core_le h_tail_lt
      _ = ε := by ring

/-- **Perturbation theorem** (Theorem `\ref{limv}`, `\eqref{limFa}`): if $V_0 \in L^\infty(\R)$
has $\mathrm{ess\,inf}_{\R} V_0 > 0$, $m(V_0) = \lim_{a \to \infty} F(a; V_0)$ or
$m(V_0) = \lim_{a \to -\infty} F(a; V_0)$, and $\mu = \mu_0 + \mu_1 \in L^p(\R) + \mathcal{M}_1(\R)$
($1 \le p < \infty$) satisfies $\mu(u, u) \ge 0$ for all $u \in H^1(\R)$, then
$m(V_0 + \mu) = m(V_0)$ and $M(V_0 + \mu) \subseteq M(V_0)$. -/
theorem mVal_add_eq_and_minimizersSet_subset
    {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)} (hV₀ : IsBoundedPositive V₀)
    (hlim : Filter.Tendsto (fun a : ℝ ↦ firstStepMin a (ofLp ⊤ V₀))
        Filter.atTop (𝓝 (mVal (ofLp ⊤ V₀))) ∨
      Filter.Tendsto (fun a : ℝ ↦ firstStepMin a (ofLp ⊤ V₀))
        Filter.atBot (𝓝 (mVal (ofLp ⊤ V₀))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (μ₀ : Lp ℝ p (volume : Measure ℝ)) (μ₁ : SignedMeasureBV)
    (hμ_nonneg : ∀ u : H1R, 0 ≤ (ofLp p μ₀ + ofSignedMeasure μ₁).val u u) :
    mVal (ofLp ⊤ V₀ + (ofLp p μ₀ + ofSignedMeasure μ₁)) = mVal (ofLp ⊤ V₀) ∧
      minimizersSet (ofLp ⊤ V₀ + (ofLp p μ₀ + ofSignedMeasure μ₁)) ⊆
        minimizersSet (ofLp ⊤ V₀) := by
  let V : PotentialSpace := ofLp ⊤ V₀
  let μ : PotentialSpace := ofLp p μ₀ + ofSignedMeasure μ₁
  have hmV_pos : 0 < mVal V := zero_lt_mVal_of_isBoundedPositive hV₀
  have hmV_ne_bot : mVal V ≠ ⊥ := ne_of_gt (bot_lt_of_lt hmV_pos)
  have hmV_coe : ((mVal V).toReal : EReal) = mVal V := EReal.coe_toReal (mVal_ne_top V) hmV_ne_bot
  have hm_le : mVal V ≤ mVal (V + μ) :=
    mVal_le_of_sub_nonneg (Or.inr hmV_ne_bot) fun u ↦ by
      rw [add_sub_cancel_left]; exact hμ_nonneg u
  have hex_u : ∀ a : ℝ, ∃ u_a : H1R,
      u_a ∈ constraintSet a ∧
      firstStepMin a V = (energy u_a V : EReal) ∧
      (∀ x : ℝ, |realLineEval u_a x| ≤
        Real.exp (-Real.sqrt (essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)) * |x - a|)) := by
    intro a
    obtain ⟨u_a, ⟨hu_mem, hF_eq, _, _, hexp, _⟩, _⟩ :=
      existsUnique_boundedPositive_firstStepMin hV₀ a
    refine ⟨u_a, hu_mem, hF_eq, fun x ↦ ?_⟩
    rw [abs_of_nonneg (lt_of_lt_of_le (Real.exp_pos _) (hexp x).1).le]
    exact (hexp x).2
  choose u_a hu_mem hF_eq hu_bd using hex_u
  have hc_pos : 0 < Real.sqrt (essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)) :=
    Real.sqrt_pos.mpr (isBoundedPositive_iff.mp hV₀)
  have hμ₀_lim := tendsto_ofLp_atTop_atBot hp_top μ₀ hc_pos u_a hu_bd
  have hμ₁_lim := tendsto_ofSignedMeasure_atTop_atBot μ₁ hc_pos u_a hu_bd
  have hμ_tend_top : Tendsto (fun a : ℝ ↦ μ.val (u_a a) (u_a a)) atTop (𝓝 0) := by
    simpa [μ, PotentialSpace.add_apply] using hμ₀_lim.1.add hμ₁_lim.1
  have hμ_tend_bot : Tendsto (fun a : ℝ ↦ μ.val (u_a a) (u_a a)) atBot (𝓝 0) := by
    simpa [μ, PotentialSpace.add_apply] using hμ₀_lim.2.add hμ₁_lim.2
  have hm_le_a : ∀ a : ℝ,
      mVal (V + μ) ≤ ((energy (u_a a) V + μ.val (u_a a) (u_a a) : ℝ) : EReal) :=
    fun a ↦ by
      have hu_ne : u_a a ≠ 0 := by
        rw [← realLineSupNorm_pos_iff, (mem_constraintSet_iff.mp (hu_mem a)).2]; exact zero_lt_one
      have hray : rayleigh (u_a a) (V + μ) = energy (u_a a) V + μ.val (u_a a) (u_a a) := by
        rw [rayleigh_eq_energy_of_norm_eq_one (mem_constraintSet_iff.mp (hu_mem a)).2,
          energy_add_potential]
      rw [← hray]
      exact mVal_le_rayleigh (V + μ) hu_ne
  have hm_ge : mVal (V + μ) ≤ mVal V := by
    rcases hlim with hlim_top | hlim_bot
    · have hF_real : Tendsto (fun a : ℝ ↦ energy (u_a a) V) atTop (𝓝 (mVal V).toReal) := by
        rw [← EReal.tendsto_coe]
        simpa only [← hF_eq, hmV_coe] using hlim_top
      have hg_ereal :
          Tendsto (fun a : ℝ ↦ ((energy (u_a a) V + μ.val (u_a a) (u_a a) : ℝ) : EReal))
            atTop (𝓝 (mVal V)) := by
        rw [← hmV_coe]
        exact EReal.tendsto_coe.mpr (by simpa only [add_zero] using hF_real.add hμ_tend_top)
      exact ge_of_tendsto' hg_ereal hm_le_a
    · have hF_real : Tendsto (fun a : ℝ ↦ energy (u_a a) V) atBot (𝓝 (mVal V).toReal) := by
        rw [← EReal.tendsto_coe]
        simpa only [← hF_eq, hmV_coe] using hlim_bot
      have hg_ereal :
          Tendsto (fun a : ℝ ↦ ((energy (u_a a) V + μ.val (u_a a) (u_a a) : ℝ) : EReal))
            atBot (𝓝 (mVal V)) := by
        rw [← hmV_coe]
        exact EReal.tendsto_coe.mpr (by simpa only [add_zero] using hF_real.add hμ_tend_bot)
      exact ge_of_tendsto' hg_ereal hm_le_a
  have hm_eq : mVal (V + μ) = mVal V := le_antisymm hm_ge hm_le
  refine ⟨hm_eq, fun u hu ↦ ?_⟩
  rw [mem_minimizersSet_iff] at hu ⊢
  refine ⟨hu.1, ?_⟩
  have hray_le : rayleigh u V ≤ rayleigh u (V + μ) := by
    rw [rayleigh_def, rayleigh_def, energy_add_potential]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (hμ_nonneg u)) (sq_nonneg _)
  exact le_antisymm (calc (rayleigh u V : EReal)
      ≤ (rayleigh u (V + μ) : EReal) := EReal.coe_le_coe_iff.mpr hray_le
    _ = mVal (V + μ) := hu.2
    _ = mVal V := hm_eq) (mVal_le_rayleigh V hu.1)

/-- Companion version of `mVal_add_eq_and_minimizersSet_subset` taking the `.toReal`-valued
limit hypothesis $\lim_{a \to \pm\infty} F(a; V_0).\mathrm{toReal} = m(V_0).\mathrm{toReal}$. -/
theorem mVal_add_eq_and_minimizersSet_subset_toReal
    {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)} (hV₀ : IsBoundedPositive V₀)
    (hlim : Filter.Tendsto (fun a : ℝ ↦ (firstStepMin a (ofLp ⊤ V₀)).toReal)
        Filter.atTop (𝓝 (mVal (ofLp ⊤ V₀)).toReal) ∨
      Filter.Tendsto (fun a : ℝ ↦ (firstStepMin a (ofLp ⊤ V₀)).toReal)
        Filter.atBot (𝓝 (mVal (ofLp ⊤ V₀)).toReal))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (μ₀ : Lp ℝ p (volume : Measure ℝ)) (μ₁ : SignedMeasureBV)
    (hμ_nonneg : ∀ u : H1R, 0 ≤ (ofLp p μ₀ + ofSignedMeasure μ₁).val u u) :
    mVal (ofLp ⊤ V₀ + (ofLp p μ₀ + ofSignedMeasure μ₁)) = mVal (ofLp ⊤ V₀) ∧
      minimizersSet (ofLp ⊤ V₀ + (ofLp p μ₀ + ofSignedMeasure μ₁)) ⊆
        minimizersSet (ofLp ⊤ V₀) := by
  let V : PotentialSpace := ofLp ⊤ V₀
  have hmV_pos : 0 < mVal V := zero_lt_mVal_of_isBoundedPositive hV₀
  have hmV_coe : ((mVal V).toReal : EReal) = mVal V :=
    EReal.coe_toReal (mVal_ne_top V) (ne_of_gt (bot_lt_of_lt hmV_pos))
  have hF_coe : ∀ a : ℝ, ((firstStepMin a V).toReal : EReal) = firstStepMin a V := fun a ↦ by
    obtain ⟨u_a, ⟨_, hF_eq, _, _, _, _⟩, _⟩ := existsUnique_boundedPositive_firstStepMin hV₀ a
    rw [hF_eq, EReal.toReal_coe]
  have hlim' : Filter.Tendsto (fun a : ℝ ↦ firstStepMin a (ofLp ⊤ V₀))
        Filter.atTop (𝓝 (mVal (ofLp ⊤ V₀))) ∨
      Filter.Tendsto (fun a : ℝ ↦ firstStepMin a (ofLp ⊤ V₀))
        Filter.atBot (𝓝 (mVal (ofLp ⊤ V₀))) := by
    rcases hlim with ht | hb
    · left; have h1 := EReal.tendsto_coe.mpr ht; simpa only [V, hF_coe, hmV_coe] using h1
    · right; have h1 := EReal.tendsto_coe.mpr hb; simpa only [V, hF_coe, hmV_coe] using h1
  exact mVal_add_eq_and_minimizersSet_subset hV₀ hlim' p hp_top μ₀ μ₁ hμ_nonneg

private lemma isBoundedPositive_const_lp (α : ℝ) (hα : 0 < α) :
    let V_α : Lp ℝ ⊤ (volume : Measure ℝ) := (memLp_top_const α).toLp (fun _ ↦ α)
    IsBoundedPositive V_α ∧ ((V_α : ℝ → ℝ) =ᵐ[volume] fun _ ↦ α) ∧
      essInf (V_α : ℝ → ℝ) (volume : Measure ℝ) = α := by
  dsimp only
  let V_α : Lp ℝ ⊤ (volume : Measure ℝ) := (memLp_top_const α).toLp (fun _ ↦ α)
  have hae : (V_α : ℝ → ℝ) =ᵐ[volume] fun _ ↦ α := (memLp_top_const α).coeFn_toLp
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae (volume : Measure ℝ)) (V_α : ℝ → ℝ) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨α, eventually_map.mpr (hae.mono fun _ hx ↦ hx.le)⟩
  have hess_ge : α ≤ essInf (V_α : ℝ → ℝ) (volume : Measure ℝ) :=
    le_essInf_of_ae_le α (hae.mono fun _ hx ↦ hx.ge) hcobdd
  have hess_le : essInf (V_α : ℝ → ℝ) (volume : Measure ℝ) ≤ α := by
    obtain ⟨x, hx1, hx2⟩ := ((ae_essInf_le_of_memLp_top V_α).and hae).exists
    linarith
  have hess_eq : essInf (V_α : ℝ → ℝ) (volume : Measure ℝ) = α := le_antisymm hess_le hess_ge
  rw [isBoundedPositive_iff]
  exact ⟨hα.trans_le hess_ge, hae, hess_eq⟩

private lemma kametaka_dirac_mVal_nonneg {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β)
    (V_α : Lp ℝ ⊤ (volume : Measure ℝ)) (hV_bp : IsBoundedPositive V_α)
    (hV_ae : (V_α : ℝ → ℝ) =ᵐ[volume] fun _ ↦ α)
    (hess : essInf (V_α : ℝ → ℝ) (volume : Measure ℝ) = α) :
    mVal (ofLp ⊤ V_α + β • ofSignedMeasure (diracBV 0)) =
      ((2 * Real.sqrt α : ℝ) : EReal) := by
  have hnd := nondecreasing_potential_properties
    (V := fun _ : ℝ ↦ α) monotone_const hV_ae hV_bp
  have hlim_bot := hnd.1.2
  have hconst := hnd.2.2
  obtain ⟨hm_c, _⟩ := hconst α (fun _ ↦ rfl) hα
  have hzero : ofLp 1 (0 : Lp ℝ 1 (volume : Measure ℝ)) + ofSignedMeasure (β • diracBV 0) =
      β • ofSignedMeasure (diracBV 0) := by
    calc ofLp 1 (0 : Lp ℝ 1 (volume : Measure ℝ)) + ofSignedMeasure (β • diracBV 0)
        = 0 + β • ofSignedMeasure (diracBV 0) :=
          congrArg₂ (· + ·) (map_zero (ofLp 1)) (map_smul ofSignedMeasure β (diracBV 0))
      _ = β • ofSignedMeasure (diracBV 0) := zero_add _
  have hμ_nn : ∀ u : H1R,
      0 ≤ (ofLp 1 (0 : Lp ℝ 1 (volume : Measure ℝ)) +
        ofSignedMeasure (β • diracBV 0)).val u u := fun u ↦ by
    have hval : (ofLp 1 (0 : Lp ℝ 1 (volume : Measure ℝ)) +
        ofSignedMeasure (β • diracBV 0)).val u u =
        β * (realLineEval u 0 * realLineEval u 0) :=
      (congrArg (fun W : PotentialSpace ↦ W.val u u) hzero).trans
        ((PotentialSpace.smul_apply β (ofSignedMeasure (diracBV 0)) u u).trans
          (congrArg (β * ·) (ofSignedMeasure_diracBV 0 u u)))
    exact (mul_nonneg hβ (mul_self_nonneg (realLineEval u 0))).trans_eq hval.symm
  have hlim_eq : 2 * Real.sqrt (essInf (V_α : ℝ → ℝ) (volume : Measure ℝ)) =
      (mVal (ofLp ⊤ V_α)).toReal :=
    (congrArg (fun r ↦ 2 * Real.sqrt r) hess).trans
      ((congrArg EReal.toReal hm_c).trans (EReal.toReal_coe _)).symm
  have hlim_toReal :
      Filter.Tendsto (fun a : ℝ ↦ (firstStepMin a (ofLp ⊤ V_α)).toReal)
        Filter.atBot (𝓝 (mVal (ofLp ⊤ V_α)).toReal) :=
    Eq.mp (congrArg (fun r ↦ Filter.Tendsto (fun a : ℝ ↦
      (firstStepMin a (ofLp ⊤ V_α)).toReal) Filter.atBot (𝓝 r)) hlim_eq) hlim_bot
  have hres := (mVal_add_eq_and_minimizersSet_subset_toReal hV_bp (Or.inr hlim_toReal)
    1 (by norm_num) (0 : Lp ℝ 1 (volume : Measure ℝ)) (β • diracBV 0) hμ_nn).1
  exact (congrArg (fun W ↦ mVal (ofLp ⊤ V_α + W)) hzero).symm.trans (hres.trans hm_c)

private lemma kametaka_dirac_mVal_neg {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ_neg : β < 0)
    (V_α : Lp ℝ ⊤ (volume : Measure ℝ)) (hV_bp : IsBoundedPositive V_α)
    (hV_ae : (V_α : ℝ → ℝ) =ᵐ[volume] fun _ ↦ α) :
    mVal (ofLp ⊤ V_α + β • ofSignedMeasure (diracBV 0)) =
      ((2 * Real.sqrt α + β : ℝ) : EReal) := by
  have hnd := nondecreasing_potential_properties
    (V := fun _ : ℝ ↦ α) monotone_const hV_ae hV_bp
  obtain ⟨hm_c, hmin_c⟩ := hnd.2.2 α (fun _ ↦ rfl) hα
  let V : PotentialSpace := ofLp ⊤ V_α + β • ofSignedMeasure (diracBV 0)
  have h_lo : ((2 * Real.sqrt α + β : ℝ) : EReal) ≤ mVal V := by
    have hm_ne_bot : mVal (ofLp ⊤ V_α) ≠ ⊥ := fun hbot ↦
      EReal.bot_ne_coe _ (hbot.symm.trans hm_c)
    have hcomp := (comparison_principle V (ofLp ⊤ V_α) (Or.inr hm_ne_bot)).1
    have hdiff : V - ofLp ⊤ V_α = β • ofSignedMeasure (diracBV 0) :=
      add_sub_cancel_left (ofLp ⊤ V_α) _
    have hsInf_ge : (β : EReal) ≤
        sInf ((fun u : H1R ↦
          (((V - ofLp ⊤ V_α).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
            {u : H1R | u ≠ 0}) := by
      refine le_sInf ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hval_eq : (V - ofLp ⊤ V_α).val u u = β * (realLineEval u 0 * realLineEval u 0) :=
        (congrArg (fun W : PotentialSpace ↦ W.val u u) hdiff).trans
          ((PotentialSpace.smul_apply β (ofSignedMeasure (diracBV 0)) u u).trans
            (congrArg (β * ·) (ofSignedMeasure_diracBV 0 u u)))
      rw [hval_eq, le_div_iff₀ (sq_pos_of_pos ((realLineSupNorm_pos_iff u).mpr hu))]
      have hsq_le : realLineEval u 0 * realLineEval u 0 ≤ (realLineSupNorm u) ^ 2 := by
        rw [← sq, ← sq_abs (realLineEval u 0), sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) (abs_realLineEval_le_realLineSupNorm u 0)
      exact mul_le_mul_of_nonpos_left hsq_le hβ_neg.le
    have hdiff_ge : (β : EReal) ≤ mVal V - ((2 * Real.sqrt α : ℝ) : EReal) :=
      (hsInf_ge.trans hcomp).trans_eq (congrArg (mVal V - ·) hm_c)
    have hV_ne_bot : mVal V ≠ ⊥ := fun hbot ↦ by
      have hbot' : (β : EReal) ≤ ⊥ - ((2 * Real.sqrt α : ℝ) : EReal) :=
        hdiff_ge.trans_eq (congrArg (· - ((2 * Real.sqrt α : ℝ) : EReal)) hbot)
      rw [EReal.bot_sub] at hbot'
      exact not_le_of_gt (EReal.bot_lt_coe _) hbot'
    have hV_coe : ((mVal V).toReal : EReal) = mVal V := EReal.coe_toReal (mVal_ne_top V) hV_ne_bot
    have hdiff_real : β ≤ (mVal V).toReal - 2 * Real.sqrt α := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_sub]
      exact hdiff_ge.trans_eq (congrArg (· - ((2 * Real.sqrt α : ℝ) : EReal)) hV_coe.symm)
    have hle_real : 2 * Real.sqrt α + β ≤ (mVal V).toReal := by linarith only [hdiff_real]
    exact (EReal.coe_le_coe_iff.mpr hle_real).trans_eq hV_coe
  have h_hi : mVal V ≤ ((2 * Real.sqrt α + β : ℝ) : EReal) := by
    let u₀ : H1R := realLineExp 0 (Real.sqrt α) (Real.sqrt_pos.mpr hα)
    have hu₀_ne : u₀ ≠ 0 := realLineExp_ne_zero 0 (Real.sqrt α) (Real.sqrt_pos.mpr hα)
    have hu₀_min : u₀ ∈ minimizersSet (ofLp ⊤ V_α) :=
      (Set.ext_iff.mp hmin_c u₀).mpr ⟨1, 0, one_ne_zero, (one_smul ℝ u₀).symm⟩
    have hu₀_ray : rayleigh u₀ (ofLp ⊤ V_α) = 2 * Real.sqrt α :=
      EReal.coe_eq_coe_iff.mp ((mem_minimizersSet_iff.mp hu₀_min).2.trans hm_c)
    have hu₀_sup : realLineSupNorm u₀ = 1 :=
      realLineSupNorm_realLineExp 0 (Real.sqrt α) (Real.sqrt_pos.mpr hα)
    have hu₀_en : energy u₀ (ofLp ⊤ V_α) = 2 * Real.sqrt α :=
      (rayleigh_eq_energy_of_norm_eq_one hu₀_sup (ofLp ⊤ V_α)).symm.trans hu₀_ray
    have hu₀_zero : realLineEval u₀ 0 = 1 :=
      (realLineEval_realLineExp 0 (Real.sqrt α) (Real.sqrt_pos.mpr hα) 0).trans
        (by rw [sub_self, _root_.abs_zero, mul_zero, Real.exp_zero])
    have hray_V : rayleigh u₀ V = 2 * Real.sqrt α + β := by
      calc rayleigh u₀ V
          = energy u₀ V := rayleigh_eq_energy_of_norm_eq_one hu₀_sup V
        _ = energy u₀ (ofLp ⊤ V_α) + (β • ofSignedMeasure (diracBV 0)).val u₀ u₀ :=
            energy_add_potential u₀ (ofLp ⊤ V_α) (β • ofSignedMeasure (diracBV 0))
        _ = 2 * Real.sqrt α + β * (realLineEval u₀ 0 * realLineEval u₀ 0) :=
            congrArg₂ (· + ·) hu₀_en
              ((PotentialSpace.smul_apply β (ofSignedMeasure (diracBV 0)) u₀ u₀).trans
                (congrArg (β * ·) (ofSignedMeasure_diracBV 0 u₀ u₀)))
        _ = 2 * Real.sqrt α + β :=
            congrArg (2 * Real.sqrt α + ·)
              (by rw [hu₀_zero, mul_one, mul_one])
    exact (mVal_le_rayleigh V hu₀_ne).trans_eq (congrArg (fun r : ℝ ↦ (r : EReal)) hray_V)
  exact le_antisymm h_hi h_lo

/-- **Constant plus Dirac delta potential** (Theorem `\ref{kam2}`): for $\alpha > 0$ and
$\beta \in \R$,
$$m(\alpha + \beta \delta_0) = 2\sqrt{\alpha} - \max(-\beta, 0).$$ -/
theorem kametaka_dirac_mVal {α : ℝ} (hα : 0 < α) (β : ℝ) :
    let V_α : Lp ℝ ⊤ (volume : Measure ℝ) := (memLp_top_const α).toLp (fun _ ↦ α)
    mVal (ofLp ⊤ V_α + β • ofSignedMeasure (diracBV 0)) =
      ((2 * Real.sqrt α - max (-β) 0 : ℝ) : EReal) := by
  dsimp only
  let V_α : Lp ℝ ⊤ (volume : Measure ℝ) := (memLp_top_const α).toLp (fun _ ↦ α)
  obtain ⟨hV_bp, hV_ae, hess⟩ := isBoundedPositive_const_lp α hα
  by_cases hβ : 0 ≤ β
  · have hmax : max (-β) 0 = 0 := max_eq_right (by linarith only [hβ])
    exact (kametaka_dirac_mVal_nonneg hα hβ V_α hV_bp hV_ae hess).trans
      (congrArg (fun r : ℝ ↦ (r : EReal)) (by rw [hmax, sub_zero]))
  · have hβ_neg : β < 0 := not_le.mp hβ
    have hmax : max (-β) 0 = -β := max_eq_left (by linarith only [hβ_neg])
    exact (kametaka_dirac_mVal_neg hα hβ_neg V_α hV_bp hV_ae).trans
      (congrArg (fun r : ℝ ↦ (r : EReal)) (by rw [hmax, sub_neg_eq_add]))

private lemma kametaka_dirac_energy_eq (α β : ℝ) (V_α : Lp ℝ ⊤ (volume : Measure ℝ))
    (hV_ae : (V_α : ℝ → ℝ) =ᵐ[volume] fun _ ↦ α) (u : H1R) :
    energy u (ofLp ⊤ V_α + β • ofSignedMeasure (diracBV 0)) =
      (∫ x, ((h1DerivL u : ℝ → ℝ) x ^ 2 + α * (realLineEval u x) ^ 2)) +
        β * (realLineEval u 0) ^ 2 := by
  have hderiv_int : Integrable (fun x ↦ (h1DerivL u : ℝ → ℝ) x ^ 2) volume :=
    ((Lp.memLp (h1DerivL u)).integrable_mul (Lp.memLp (h1DerivL u))).congr
      (Eventually.of_forall fun x ↦ (sq _).symm)
  have hval_int : Integrable (fun x ↦ α * (realLineEval u x) ^ 2) volume :=
    ((integrable_realLineEval_mul u u).congr
      (Eventually.of_forall fun x ↦ (sq _).symm)).const_mul α
  have hnorm_deriv : ‖h1DerivL u‖ ^ 2 = ∫ x, (h1DerivL u : ℝ → ℝ) x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hVα_eq : (ofLp ⊤ V_α).val u u = ∫ x, α * (realLineEval u x) ^ 2 := by
    refine (ofLp_apply ⊤ V_α u u).trans (integral_congr_ae ?_)
    filter_upwards [hV_ae] with x hx
    rw [hx]; ring
  calc energy u (ofLp ⊤ V_α + β • ofSignedMeasure (diracBV 0))
      = energy u (ofLp ⊤ V_α) + (β • ofSignedMeasure (diracBV 0)).val u u :=
        energy_add_potential u (ofLp ⊤ V_α) (β • ofSignedMeasure (diracBV 0))
    _ = (‖h1DerivL u‖ ^ 2 + (ofLp ⊤ V_α).val u u) +
          β * (realLineEval u 0 * realLineEval u 0) :=
        congrArg₂ (· + ·) (energy_def u (ofLp ⊤ V_α))
          ((PotentialSpace.smul_apply β (ofSignedMeasure (diracBV 0)) u u).trans
            (congrArg (β * ·) (ofSignedMeasure_diracBV 0 u u)))
    _ = ((∫ x, (h1DerivL u : ℝ → ℝ) x ^ 2) + ∫ x, α * (realLineEval u x) ^ 2) +
          β * (realLineEval u 0) ^ 2 := by
        rw [hnorm_deriv, hVα_eq, sq (realLineEval u 0)]
    _ = (∫ x, ((h1DerivL u : ℝ → ℝ) x ^ 2 + α * (realLineEval u x) ^ 2)) +
          β * (realLineEval u 0) ^ 2 := by
        rw [integral_add hderiv_int hval_int]

/-- **Kametaka-type Sobolev inequality with Dirac delta term** (Theorem `\ref{kam2}`):
for $\alpha > 0$ and $\beta \in \R$ with $2\sqrt{\alpha} + \beta > 0$,
$$\|u\|_\infty \le (2\sqrt{\alpha} - \max(-\beta, 0))^{-1/2}
  \left(\int_{\R} (|u'(x)|^2 + \alpha |u(x)|^2)\,dx + \beta |u(0)|^2\right)^{1/2}$$
holds for all $u \in H^1(\R)$ with optimal constant $(2\sqrt{\alpha} - \max(-\beta, 0))^{-1/2}$. -/
theorem kametaka_dirac_sobolevIneq {α : ℝ} (hα : 0 < α) {β : ℝ}
    (hαβ : 0 < 2 * Real.sqrt α + β) :
    0 < 2 * Real.sqrt α - max (-β) 0 ∧
      (∀ u : H1R, realLineSupNorm u ≤
        (Real.sqrt (2 * Real.sqrt α - max (-β) 0))⁻¹ *
          Real.sqrt ((∫ x, ((h1DerivL u : ℝ → ℝ) x ^ 2 + α * (realLineEval u x) ^ 2)) +
            β * (realLineEval u 0) ^ 2)) ∧
      (∀ C : ℝ, 0 < C →
        (∀ u : H1R, realLineSupNorm u ≤
          C * Real.sqrt ((∫ x, ((h1DerivL u : ℝ → ℝ) x ^ 2 + α * (realLineEval u x) ^ 2)) +
            β * (realLineEval u 0) ^ 2)) →
        (Real.sqrt (2 * Real.sqrt α - max (-β) 0))⁻¹ ≤ C) := by
  let V_α : Lp ℝ ⊤ (volume : Measure ℝ) := (memLp_top_const α).toLp (fun _ ↦ α)
  let V : PotentialSpace := ofLp ⊤ V_α + β • ofSignedMeasure (diracBV 0)
  have hm_eq : mVal V = ((2 * Real.sqrt α - max (-β) 0 : ℝ) : EReal) :=
    kametaka_dirac_mVal hα β
  have hconst_pos : 0 < 2 * Real.sqrt α - max (-β) 0 := by
    by_cases hβ : 0 ≤ β
    · rw [max_eq_right (by linarith only [hβ]), sub_zero]
      exact mul_pos two_pos (Real.sqrt_pos.mpr hα)
    · rw [max_eq_left (by linarith only [hβ]), sub_neg_eq_add]; exact hαβ
  have hm_pos : 0 < mVal V := (EReal.coe_pos.mpr hconst_pos).trans_eq hm_eq.symm
  have hm_toReal : (mVal V).toReal = 2 * Real.sqrt α - max (-β) 0 :=
    (congrArg EReal.toReal hm_eq).trans (EReal.toReal_coe _)
  have hV_ae : (V_α : ℝ → ℝ) =ᵐ[volume] fun _ ↦ α := (memLp_top_const α).coeFn_toLp
  have h_en_eq : ∀ u : H1R, energy u V =
      (∫ x, ((h1DerivL u : ℝ → ℝ) x ^ 2 + α * (realLineEval u x) ^ 2)) +
        β * (realLineEval u 0) ^ 2 :=
    kametaka_dirac_energy_eq α β V_α hV_ae
  obtain ⟨h_ineq, h_opt⟩ := sobolevIneq_bestConstant hm_pos
  refine ⟨hconst_pos, fun u ↦ ?_, fun C hC hC_ineq ↦ ?_⟩
  · exact (h_ineq u).trans_eq (congrArg₂ (fun m e ↦ (Real.sqrt m)⁻¹ * Real.sqrt e)
      hm_toReal (h_en_eq u))
  · calc (Real.sqrt (2 * Real.sqrt α - max (-β) 0))⁻¹
        = (Real.sqrt (mVal V).toReal)⁻¹ := congrArg (fun m ↦ (Real.sqrt m)⁻¹) hm_toReal.symm
      _ ≤ C := h_opt C hC fun u ↦ (hC_ineq u).trans_eq
          (congrArg (fun e ↦ C * Real.sqrt e) (h_en_eq u).symm)

end Papers.arxiv_2405_00730
