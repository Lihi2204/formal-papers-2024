module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TruncatedFirstMoment
public import Papers.arxiv_2406_01849.Conditioning

import PaperLib.Statistics.Survival.Defs
import TauCeti.Probability.ConditionalProbability

/-!
# Domain-Inclusion Rigidity and Random-Variable Truncated First-Moment Determinacy

This module formalizes one-dimensional truncated first-moment determinacy for real random variables
together with positivity-domain rigidity from one-way inclusion $\mathcal{K}^+_{P_2} \subseteq
\mathcal{K}^+_{P_1}$ across moment-free compact intervals $[a, b]$ and integrable half-bounded rays
$[t, \infty)$ and $(-\infty, t]$ (`arXiv:2406.01849`).

## Main declarations

* `condSetMean_map`, `map_eq_of_condExp_Icc_eq_of_iff`, `map_eq_of_condExp_Ici_eq_of_iff`,
  `map_eq_of_condExp_Iic_eq_of_iff`.
* `measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_eq`, `eq_of_condSetMean_Icc_eq`,
  `measure_Ici_ne_zero_iff_and_eq_of_condSetMean_Ici_eq`, `eq_of_condSetMean_Ici_eq`,
  `measure_Iic_ne_zero_iff_and_eq_of_condSetMean_Iic_eq`, `eq_of_condSetMean_Iic_eq`.
* `measure_preimage_Icc_ne_zero_iff_and_map_eq_of_condExp_eq`, `map_eq_of_condExp_Icc_eq`,
  `measure_preimage_Ici_ne_zero_iff_and_map_eq_of_condExp_eq`, `map_eq_of_condExp_Ici_eq`,
  `measure_preimage_Iic_ne_zero_iff_and_map_eq_of_condExp_eq`, `map_eq_of_condExp_Iic_eq`.

## Source correspondence

* `arXiv:2406.01849`: Section 3 (Lemma 1 and Observation 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### 1. Pushforward Conditional Means and Matching-Domain Random-Variable Determinacy -/

private lemma isProbabilityMeasure_map_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩

/-- For any measurable random variable `X : Ω → ℝ` and Borel set `A ⊆ ℝ`, the conditional set
mean `condSetMean (P.map X) A` of the pushforward law equals `∫ ω, X ω ∂(P[|X ⁻¹' A])`. -/
theorem condSetMean_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → ℝ}
    (hX : Measurable X) {A : Set ℝ} (hA : MeasurableSet A) :
    condSetMean (P.map X) A = ∫ ω, X ω ∂(P[|X ⁻¹' A]) := by
  rw [condSetMean_eq_div_measureReal, integral_cond_eq_div_measureReal, map_measureReal_apply hX hA,
    Measure.restrict_map hX hA,
    integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]

section MatchingDomainDeterminacy

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}

/-- Moment-free bounded-interval conditional-expectation determinacy for real random variables
`X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` with matching positive-probability compact intervals `[a, b]`
(`a < b`). -/
theorem map_eq_of_condExp_Icc_eq_of_iff (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hdom : ∀ a b : ℝ, a < b → (P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0 ↔ P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0))
    (hmean : ∀ a b : ℝ, a < b → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Icc a b])[X₂] = (P₁[|X₁ ⁻¹' Set.Icc a b])[X₁]) :
    P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  exact eq_of_condSetMean_Icc_eq_of_iff
    (fun a b hab ↦ by
      rw [Measure.map_apply hX₁ measurableSet_Icc, Measure.map_apply hX₂ measurableSet_Icc]
      exact hdom a b hab)
    (fun a b hab hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Icc] at hpos
      rw [condSetMean_map P₂ hX₂ measurableSet_Icc, condSetMean_map P₁ hX₁ measurableSet_Icc]
      exact hmean a b hab hpos)

/-- Upper-tail conditional-expectation determinacy for integrable real random variables
`X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` with matching positive-probability upper rays `[t, ∞)`. -/
theorem map_eq_of_condExp_Ici_eq_of_iff (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX₁_int : Integrable X₁ P₁) (hX₂_int : Integrable X₂ P₂)
    (hdom : ∀ t : ℝ, P₁ (X₁ ⁻¹' Set.Ici t) ≠ 0 ↔ P₂ (X₂ ⁻¹' Set.Ici t) ≠ 0)
    (hmean : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Ici t) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Ici t])[X₂] = (P₁[|X₁ ⁻¹' Set.Ici t])[X₁]) :
    P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  exact eq_of_condSetMean_Ici_eq_of_iff
    ((integrable_map_measure aestronglyMeasurable_id hX₁.aemeasurable).mpr hX₁_int)
    ((integrable_map_measure aestronglyMeasurable_id hX₂.aemeasurable).mpr hX₂_int)
    (fun t ↦ by
      rw [Measure.map_apply hX₁ measurableSet_Ici, Measure.map_apply hX₂ measurableSet_Ici]
      exact hdom t)
    (fun t hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Ici] at hpos
      rw [condSetMean_map P₂ hX₂ measurableSet_Ici, condSetMean_map P₁ hX₁ measurableSet_Ici]
      exact hmean t hpos)

/-- Lower-tail conditional-expectation determinacy for integrable real random variables
`X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` with matching positive-probability lower rays `(-∞, t]`. -/
theorem map_eq_of_condExp_Iic_eq_of_iff (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX₁_int : Integrable X₁ P₁) (hX₂_int : Integrable X₂ P₂)
    (hdom : ∀ t : ℝ, P₁ (X₁ ⁻¹' Set.Iic t) ≠ 0 ↔ P₂ (X₂ ⁻¹' Set.Iic t) ≠ 0)
    (hmean : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Iic t) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Iic t])[X₂] = (P₁[|X₁ ⁻¹' Set.Iic t])[X₁]) :
    P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  exact eq_of_condSetMean_Iic_eq_of_iff
    ((integrable_map_measure aestronglyMeasurable_id hX₁.aemeasurable).mpr hX₁_int)
    ((integrable_map_measure aestronglyMeasurable_id hX₂.aemeasurable).mpr hX₂_int)
    (fun t ↦ by
      rw [Measure.map_apply hX₁ measurableSet_Iic, Measure.map_apply hX₂ measurableSet_Iic]
      exact hdom t)
    (fun t hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Iic] at hpos
      rw [condSetMean_map P₂ hX₂ measurableSet_Iic, condSetMean_map P₁ hX₁ measurableSet_Iic]
      exact hmean t hpos)

end MatchingDomainDeterminacy

/-! ### 2. One-Way Positivity-Domain Rigidity on Compact Intervals and Half-Bounded Rays -/

private lemma inv_nat_succ_antitone {m n : ℕ} (hmn : m ≤ n) (c : ℕ) :
    1 / ((n : ℝ) + c.succ) ≤ 1 / ((m : ℝ) + c.succ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn c.succ)

private lemma tendsto_add_one_div_succ (x : ℝ) :
    Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
  simpa only [add_zero] using
    (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma isProbabilityMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map Neg.neg) :=
  ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma neg_preimage_Ici (t : ℝ) : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici t = Set.Iic (-t) := by
  ext x; simp

private lemma neg_preimage_Icc (a b : ℝ) :
    (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc a b = Set.Icc (-b) (-a) := by ext x; simp [and_comm]

private lemma map_neg_Icc (η : Measure ℝ) (a b : ℝ) :
    (η.map Neg.neg) (Set.Icc a b) = η (Set.Icc (-b) (-a)) := by
  rw [Measure.map_apply measurable_neg measurableSet_Icc, neg_preimage_Icc]

private lemma condSetMean_singleton {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ}
    (hpos : μ {a} ≠ 0) : condSetMean μ {a} = a := by
  have hpos_real : 0 < μ.real {a} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hpos (measure_ne_top μ {a})
  rw [condSetMean_eq_div_measureReal, integral_singleton, smul_eq_mul,
    mul_div_cancel_left₀ _ hpos_real.ne']

private lemma lt_condSetMean_of_subset_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Set ℝ}
    {c b : ℝ} (hA : MeasurableSet A) (hpos : μ A ≠ 0) (hsub : A ⊆ Set.Ioc c b) :
    c < condSetMean μ A := by
  let _ : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hpos
  have hint : Integrable (fun x : ℝ ↦ x) (μ[|A]) :=
    integrable_id_cond_of_subset_Icc μ (hsub.trans Set.Ioc_subset_Icc_self)
  have hae : ∀ᵐ x ∂(μ[|A]), 0 < x - c := (ae_cond_mem hA).mono fun _ hx ↦ sub_pos.mpr (hsub hx).1
  have hpos_int : 0 < ∫ x, (x - c) ∂(μ[|A]) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ hx ↦ hx.le)
      (hint.sub (integrable_const c))]
    have hA1 : (μ[|A]) A = 1 := cond_apply_self hpos (measure_ne_top μ A)
    exact zero_lt_one.trans_le (hA1 ▸ measure_mono fun _ hx ↦ (sub_pos.mpr (hsub hx).1).ne')
  rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul] at hpos_int
  rw [condSetMean_def]; linarith

private lemma false_of_measure_Icc_ne_zero_and_eq_zero_of_Ioi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : ∀ a b : ℝ, a < b → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b))
    {c d : ℝ} (hcd : c < d) (hμ_cd : μ (Set.Icc c d) ≠ 0) (hν_cd : ν (Set.Icc c d) = 0)
    (hν_Ioi : ν (Set.Ioi d) ≠ 0) : False := by
  let S : Set ℝ := {y : ℝ | d < y ∧ ν (Set.Icc c y) ≠ 0}
  have hS_nonempty : S.Nonempty := by
    have hsub : Set.Ioi d ⊆ ⋃ n : ℕ, Set.Icc c (d + n + 1) := fun y (hy : d < y) ↦
      let ⟨n, hn⟩ := exists_nat_gt (y - d); Set.mem_iUnion.mpr ⟨n, (hcd.trans hy).le, by linarith⟩
    have hne : ∃ n : ℕ, ν (Set.Icc c (d + n + 1)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hν_Ioi (measure_mono_null hsub (measure_iUnion_null hall))
    obtain ⟨n, hn⟩ := hne; exact ⟨d + n + 1, by linarith, hn⟩
  set x : ℝ := sInf S
  have hdx : d ≤ x := le_csInf hS_nonempty fun _ hy ↦ hy.1.le
  have hcx : c < x := hcd.trans_le hdx
  have hν_right_pos : ∀ h > 0, ν (Set.Icc c (x + h)) ≠ 0 := fun h hh ↦ by
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hS_nonempty (lt_add_of_pos_right x hh)
    exact fun h0 ↦ hyS.2 (measure_mono_null (Set.Icc_subset_Icc_right hy_lt.le) h0)
  have hν_Ico_cx : ν (Set.Ico c x) = 0 := by
    rcases hdx.eq_or_lt with hdx_eq | _
    · rw [← hdx_eq]; exact measure_mono_null Set.Ico_subset_Icc_self hν_cd
    · have hy0 : ∀ y < x, ν (Set.Icc c y) = 0 := fun y hyx ↦
        (le_or_gt y d).elim (fun hyd ↦ measure_mono_null (Set.Icc_subset_Icc_right hyd) hν_cd)
          fun hdy ↦ by by_contra hne; exact hyx.not_ge (csInf_le ⟨d, fun _ h ↦ h.1.le⟩ ⟨hdy, hne⟩)
      have hsub : Set.Ico c x ⊆ ⋃ n : ℕ, Set.Icc c (x - 1 / ((n : ℝ) + 1)) := fun z hz ↦
        let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz.2)
        Set.mem_iUnion.mpr ⟨n, hz.1, by linarith⟩
      exact measure_mono_null hsub (measure_iUnion_null fun n ↦
        hy0 _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  let A (n : ℕ) : Set ℝ := Set.Icc c (x + 1 / ((n : ℝ) + 1))
  have hlim_ν : Tendsto (fun n ↦ condSetMean ν (A n)) atTop (𝓝 x) := by
    have hbounds : ∀ n : ℕ, condSetMean ν (A n) ∈ Set.Icc x (x + 1 / ((n : ℝ) + 1)) := fun n ↦ by
      set h : ℝ := 1 / ((n : ℝ) + 1)
      have hh : 0 < h := by positivity
      have hae : A n =ᵐ[ν] Set.Icc x (x + h) := by
        dsimp only [A]; rw [← Set.Ico_union_Icc_eq_Icc hcx.le (le_add_of_nonneg_right hh.le)]
        exact union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.mpr hν_Ico_cx)
      rw [condSetMean_congr_ae hae]
      exact condSetMean_mem_Icc measurableSet_Icc
        (by rw [← measure_congr hae]; exact hν_right_pos h hh) Subset.rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_add_one_div_succ x) (fun n ↦ (hbounds n).1) (fun n ↦ (hbounds n).2)
  have hμ_cx : μ (Set.Icc c x) ≠ 0 := fun h0 ↦
    hμ_cd (measure_mono_null (Set.Icc_subset_Icc_right hdx) h0)
  have hlim_μ : Tendsto (fun n ↦ condSetMean μ (A n)) atTop (𝓝 (condSetMean μ (Set.Icc c x))) := by
    refine tendsto_condSetMean_of_antitone (fun _ ↦ measurableSet_Icc)
      (fun m n hmn ↦ Set.Icc_subset_Icc_right (by linarith [inv_nat_succ_antitone hmn 0])) ?_
      (integrableOn_id_of_subset_Icc Subset.rfl) hμ_cx
    ext z; simp only [A, Set.mem_iInter, Set.mem_Icc]
    refine ⟨fun hz ↦ ⟨(hz 0).1, ?_⟩, fun hz n ↦
      ⟨hz.1, hz.2.trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩⟩
    by_contra hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hlt))
    linarith [(hz n).2]
  have hseq_eq : (fun n ↦ condSetMean μ (A n)) = fun n ↦ condSetMean ν (A n) := funext fun n ↦ by
    have hh : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (hmean c _ (by linarith) (hν_right_pos _ hh)).symm
  have hμ_Ico_cx : μ (Set.Ico c x) = 0 :=
    (condSetMean_Icc_eq_right_iff hcx hμ_cx).mp (tendsto_nhds_unique hlim_μ (hseq_eq ▸ hlim_ν))
  have hxd : x = d := by
    by_contra hne
    exact hμ_cd (measure_mono_null (Set.Icc_subset_Ico_right (lt_of_le_of_ne hdx (Ne.symm hne)))
      hμ_Ico_cx)
  rw [hxd] at hμ_Ico_cx hν_Ico_cx hν_right_pos
  have hμ_d : μ {d} ≠ 0 := fun hd0 ↦
    hμ_cd (Set.Ico_union_right hcd.le ▸ measure_union_null hμ_Ico_cx hd0)
  have hν_d : ν {d} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr (⟨hcd.le, le_rfl⟩ : d ∈ Set.Icc c d)) hν_cd
  have hdu : ({d} : Set ℝ) ∪ Set.Ioc d (d + 1) = Set.Icc d (d + 1) := by
    ext y; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Icc]; grind
  have hν_Ioc_d1 : ν (Set.Ioc d (d + 1)) ≠ 0 := fun h0 ↦ hν_right_pos 1 zero_lt_one <| by
    rw [← Set.Ico_union_Icc_eq_Icc hcd.le (by linarith : d ≤ d + 1), ← hdu]
    exact measure_union_null hν_Ico_cx (measure_union_null hν_d h0)
  let B (n : ℕ) : Set ℝ := Set.Icc (d + 1 / ((n : ℝ) + 2)) (d + 1)
  have hB_mono : Monotone B := fun m n hmn ↦
    Set.Icc_subset_Icc_left (by linarith [inv_nat_succ_antitone hmn 1])
  have hB_union : (⋃ n, B n) = Set.Ioc d (d + 1) := by
    ext z; simp only [B, Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioc]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity], hn.2⟩,
      fun hz ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz.1)
    have hn2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨n, by linarith, hz.2⟩
  have hB_lt : ∀ n : ℕ, d + 1 / ((n : ℝ) + 2) < d + 1 := fun n ↦ by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
  have hB_exists : ∃ n : ℕ, ν (B n) ≠ 0 := by
    by_contra hall; push Not at hall; exact hν_Ioc_d1 (hB_union ▸ measure_iUnion_null hall)
  obtain ⟨N₀, hN₀⟩ := hB_exists
  have hμ_Ioc_d1 : μ (Set.Ioc d (d + 1)) ≠ 0 := fun h0 ↦
    hdom _ _ (hB_lt N₀) hN₀ (measure_mono_null (hB_union ▸ Set.subset_iUnion B N₀) h0)
  have hev_B : (fun n ↦ condSetMean ν (B n)) =ᶠ[atTop] fun n ↦ condSetMean μ (B n) := by
    filter_upwards [Ici_mem_atTop N₀] with n hn
    exact hmean _ _ (hB_lt n) (fun h0 ↦ hN₀ (measure_mono_null (hB_mono hn) h0))
  have hm_Ioc_eq : condSetMean ν (Set.Ioc d (d + 1)) = condSetMean μ (Set.Ioc d (d + 1)) :=
    tendsto_nhds_unique
      (tendsto_condSetMean_of_monotone (fun _ ↦ measurableSet_Icc) hB_mono hB_union
        (integrableOn_id_of_subset_Icc Set.Ioc_subset_Icc_self) hν_Ioc_d1)
      ((tendsto_condSetMean_of_monotone (fun _ ↦ measurableSet_Icc) hB_mono hB_union
        (integrableOn_id_of_subset_Icc Set.Ioc_subset_Icc_self) hμ_Ioc_d1).congr' hev_B.symm)
  have hm_ν_Icc : condSetMean ν (Set.Icc d (d + 1)) = condSetMean ν (Set.Ioc d (d + 1)) :=
    condSetMean_congr_ae (Ioc_ae_eq_Icc' hν_d).symm
  have hm_d1_eq := hmean d (d + 1) (by linarith)
    (fun h0 ↦ hν_Ioc_d1 (measure_mono_null Set.Ioc_subset_Icc_self h0))
  have hlt_strict : condSetMean μ {d} < condSetMean μ (Set.Ioc d (d + 1)) := by
    rw [condSetMean_singleton hμ_d]
    exact lt_condSetMean_of_subset_Ioc measurableSet_Ioc hμ_Ioc_d1 Subset.rfl
  have hconv := (lt_condSetMean_union_and_condSetMean_union_lt (A := {d})
    measurableSet_Ioc (Set.disjoint_singleton_left.mpr fun h ↦ h.1.ne' rfl)
    (integrableOn_id_of_subset_Icc (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩))
    (integrableOn_id_of_subset_Icc Set.Ioc_subset_Icc_self) hμ_d hμ_Ioc_d1 hlt_strict).2
  rw [hdu] at hconv; linarith

/-- Moment-free bounded-interval truncated first-moment determinacy and domain-inclusion rigidity
on compact intervals `[a, b]` (`a < b`). -/
theorem measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : ∀ a b : ℝ, a < b → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) :
    (∀ a b : ℝ, a < b → (μ (Set.Icc a b) ≠ 0 ↔ ν (Set.Icc a b) ≠ 0)) ∧ μ = ν := by
  have hdom_iff : ∀ a b : ℝ, a < b → (μ (Set.Icc a b) ≠ 0 ↔ ν (Set.Icc a b) ≠ 0) := by
    intro c d hcd; refine ⟨fun hμ_cd ↦ ?_, hdom c d hcd⟩
    by_contra hν_cd
    by_cases hν_Ioi : ν (Set.Ioi d) ≠ 0
    · exact false_of_measure_Icc_ne_zero_and_eq_zero_of_Ioi hdom hmean hcd hμ_cd hν_cd hν_Ioi
    · push Not at hν_Ioi
      have hν_Iio : ν (Set.Iio c) ≠ 0 := fun hν_Iio ↦ by
        have huniv : Set.Iio c ∪ (Set.Icc c d ∪ Set.Ioi d) = Set.univ := by ext z; simp; grind
        exact one_ne_zero ((measure_univ (μ := ν)).symm.trans
          (huniv ▸ measure_union_null hν_Iio (measure_union_null hν_cd hν_Ioi)))
      let _ : IsProbabilityMeasure (μ.map Neg.neg) := isProbabilityMeasure_map_neg μ
      let _ : IsProbabilityMeasure (ν.map Neg.neg) := isProbabilityMeasure_map_neg ν
      have hpre_Ioi : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (-c) = Set.Iio c := by ext z; simp
      exact false_of_measure_Icc_ne_zero_and_eq_zero_of_Ioi
        (fun a b hab hpos ↦ by
          rw [map_neg_Icc] at hpos ⊢; exact hdom (-b) (-a) (neg_lt_neg hab) hpos)
        (fun a b hab hpos ↦ by
          rw [map_neg_Icc] at hpos; rw [condSetMean_map_neg ν measurableSet_Icc,
            condSetMean_map_neg μ measurableSet_Icc, neg_preimage_Icc,
            hmean (-b) (-a) (neg_lt_neg hab) hpos])
        (neg_lt_neg hcd) (by rwa [map_neg_Icc, neg_neg, neg_neg])
        (by rwa [map_neg_Icc, neg_neg, neg_neg])
        (by rwa [Measure.map_apply measurable_neg measurableSet_Ioi, hpre_Ioi])
  exact ⟨hdom_iff, eq_of_condSetMean_Icc_eq_of_iff hdom_iff hmean⟩

/-- Standalone measure-equality projection of moment-free bounded-interval determinacy under
one-way positivity-domain inclusion. -/
theorem eq_of_condSetMean_Icc_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : ∀ a b : ℝ, a < b → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) : μ = ν :=
  (measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_eq hdom hmean).2

private lemma measure_Ici_eq_of_forall_lt {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℝ} (h : ∀ s < r, μ (Set.Ici s) = ν (Set.Ici s)) : μ (Set.Ici r) = ν (Set.Ici r) := by
  let s (n : ℕ) : ℝ := r - 1 / ((n : ℝ) + 1)
  have hanti : Antitone (fun n ↦ Set.Ici (s n)) := fun m n hmn ↦
    Set.Ici_subset_Ici.mpr (by linarith [inv_nat_succ_antitone hmn 0])
  have hinter : (⋂ n, Set.Ici (s n)) = Set.Ici r := by
    ext x; simp only [Set.mem_iInter, Set.mem_Ici, s]
    refine ⟨fun hx ↦ ?_, fun hrx n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    by_contra hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hlt))
    linarith [hx n]
  have ht : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      Tendsto (fun n ↦ η (Set.Ici (s n))) atTop (𝓝 (η (Set.Ici r))) := fun η _ ↦
    hinter ▸ tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ici.nullMeasurableSet) hanti
      ⟨0, measure_ne_top η _⟩
  exact tendsto_nhds_unique (ht μ) ((ht ν).congr fun n ↦
    (h (s n) (by simp only [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).symm)

/-- Upper-tail truncated first-moment determinacy and positivity-domain rigidity on `[t, ∞)` under
one-way domain inclusion. -/
theorem measure_Ici_ne_zero_iff_and_eq_of_condSetMean_Ici_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hdom : ∀ t : ℝ, ν (Set.Ici t) ≠ 0 → μ (Set.Ici t) ≠ 0)
    (hmean : ∀ t : ℝ, ν (Set.Ici t) ≠ 0 → condSetMean ν (Set.Ici t) = condSetMean μ (Set.Ici t)) :
    (∀ t : ℝ, μ (Set.Ici t) ≠ 0 ↔ ν (Set.Ici t) ≠ 0) ∧ μ = ν := by
  let U : Set ℝ := {t : ℝ | ν (Set.Ioi t) ≠ 0}
  have hU_down : ∀ {s t : ℝ}, s ≤ t → t ∈ U → s ∈ U := fun hst ht h0 ↦
    ht (measure_mono_null (Set.Ioi_subset_Ioi hst) h0)
  have hIci_U : ∀ b ∈ U, μ (Set.Ici b) = ν (Set.Ici b) := fun b hb ↦
    measure_Ici_eq_of_condSetMean_Ici_eq_below hμ hν hb
      (fun u hub ↦ hdom u fun h0 ↦ hU_down hub hb (measure_mono_null Set.Ioi_subset_Ici_self h0))
      (fun u hub ↦ hmean u fun h0 ↦ hU_down hub hb (measure_mono_null Set.Ioi_subset_Ici_self h0))
  have hU_nonempty : U.Nonempty := by
    obtain ⟨t, ht⟩ := ((tendsto_survivalFun_atBot ν).eventually
      (eventually_gt_nhds zero_lt_one)).exists
    rw [survivalFun_eq_measureReal_Ioi] at ht
    exact ⟨t, fun h0 ↦ by simp [measureReal_def, h0] at ht⟩
  have hdom_iff : ∀ t : ℝ, μ (Set.Ici t) ≠ 0 ↔ ν (Set.Ici t) ≠ 0 := fun t ↦ by
    refine ⟨fun hμt ↦ ?_, hdom t⟩
    by_cases hall : ∀ s < t, s ∈ U
    · rwa [← measure_Ici_eq_of_forall_lt fun s hs ↦ hIci_U s (hall s hs)]
    · push Not at hall; obtain ⟨s, hst, hsU⟩ := hall
      have hs_ub : ∀ u ∈ U, u ≤ s := fun u hu ↦ by
        by_contra hlt; exact hsU (hU_down (not_le.mp hlt).le hu)
      let β : ℝ := sSup U
      have hβt : β < t := (csSup_le hU_nonempty hs_ub).trans_lt hst
      have hIci_β : μ (Set.Ici β) = ν (Set.Ici β) := measure_Ici_eq_of_forall_lt fun r hr ↦ by
        obtain ⟨u, huU, hru⟩ := exists_lt_of_lt_csSup hU_nonempty hr
        exact hIci_U r (hU_down hru.le huU)
      have hβ_not_U : ν (Set.Ioi β) = 0 := by
        by_contra hβU
        have hpos : 0 < survivalFun ν β := by
          rw [survivalFun_eq_measureReal_Ioi]; exact ENNReal.toReal_pos hβU (measure_ne_top ν _)
        obtain ⟨c, hβc, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
          (rightContinuous_survivalFun ν β (Ioi_mem_nhds hpos))
        have hc_surv : 0 < survivalFun ν c := hsub ⟨hβc.le, le_rfl⟩
        rw [survivalFun_eq_measureReal_Ioi] at hc_surv
        linarith [le_csSup ⟨s, hs_ub⟩ (fun h0 ↦ by simp [measureReal_def, h0] at hc_surv : c ∈ U)]
      by_cases hνβ : ν (Set.Ici β) = 0
      · exact absurd (measure_mono_null (Set.Ici_subset_Ici.mpr hβt.le) (hIci_β.trans hνβ)) hμt
      · have hμβ : μ (Set.Ici β) ≠ 0 := hdom β hνβ
        have hμ_Ioi_β : μ (Set.Ioi β) = 0 := by
          by_contra hpos
          have hlt := (lt_condSetMean_Ici_iff hμ hμβ).mpr hpos
          rw [← hmean β hνβ, lt_condSetMean_Ici_iff hν hνβ] at hlt; exact hlt hβ_not_U
        exact absurd (measure_mono_null (fun _ hx ↦ hβt.trans_le hx) hμ_Ioi_β) hμt
  exact ⟨hdom_iff, eq_of_condSetMean_Ici_eq_of_iff hμ hν hdom_iff hmean⟩

/-- Standalone measure-equality projection of upper-tail truncated first-moment determinacy under
one-way positivity-domain inclusion. -/
theorem eq_of_condSetMean_Ici_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hdom : ∀ t : ℝ, ν (Set.Ici t) ≠ 0 → μ (Set.Ici t) ≠ 0)
    (hmean : ∀ t : ℝ, ν (Set.Ici t) ≠ 0 →
      condSetMean ν (Set.Ici t) = condSetMean μ (Set.Ici t)) : μ = ν :=
  (measure_Ici_ne_zero_iff_and_eq_of_condSetMean_Ici_eq hμ hν hdom hmean).2

/-- Lower-tail truncated first-moment determinacy and positivity-domain rigidity on `(-∞, t]` under
one-way domain inclusion. -/
theorem measure_Iic_ne_zero_iff_and_eq_of_condSetMean_Iic_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hdom : ∀ t : ℝ, ν (Set.Iic t) ≠ 0 → μ (Set.Iic t) ≠ 0)
    (hmean : ∀ t : ℝ, ν (Set.Iic t) ≠ 0 → condSetMean ν (Set.Iic t) = condSetMean μ (Set.Iic t)) :
    (∀ t : ℝ, μ (Set.Iic t) ≠ 0 ↔ ν (Set.Iic t) ≠ 0) ∧ μ = ν := by
  suffices h_eq : μ = ν by subst h_eq; exact ⟨fun _ ↦ Iff.rfl, rfl⟩
  let _ : IsProbabilityMeasure (μ.map Neg.neg) := isProbabilityMeasure_map_neg μ
  let _ : IsProbabilityMeasure (ν.map Neg.neg) := isProbabilityMeasure_map_neg ν
  have heq' : μ.map Neg.neg = ν.map Neg.neg := eq_of_condSetMean_Ici_eq
    ((integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hμ.neg)
    ((integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hν.neg)
    (fun t ht ↦ by
      rw [Measure.map_apply measurable_neg measurableSet_Ici, neg_preimage_Ici] at ht ⊢
      exact hdom (-t) ht)
    (fun t ht ↦ by
      rw [Measure.map_apply measurable_neg measurableSet_Ici, neg_preimage_Ici] at ht
      rw [condSetMean_map_neg ν measurableSet_Ici, condSetMean_map_neg μ measurableSet_Ici,
        neg_preimage_Ici, hmean (-t) ht])
  have hinv : ∀ η : Measure ℝ, (η.map Neg.neg).map Neg.neg = η := fun η ↦ by
    rw [Measure.map_map measurable_neg measurable_neg]
    have hcomp : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by ext x; simp
    rw [hcomp, Measure.map_id]
  rw [← hinv μ, heq', hinv ν]

/-- Standalone measure-equality projection of lower-tail truncated first-moment determinacy under
one-way positivity-domain inclusion. -/
theorem eq_of_condSetMean_Iic_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hdom : ∀ t : ℝ, ν (Set.Iic t) ≠ 0 → μ (Set.Iic t) ≠ 0)
    (hmean : ∀ t : ℝ, ν (Set.Iic t) ≠ 0 →
      condSetMean ν (Set.Iic t) = condSetMean μ (Set.Iic t)) : μ = ν :=
  (measure_Iic_ne_zero_iff_and_eq_of_condSetMean_Iic_eq hμ hν hdom hmean).2

/-! ### 3. Random-Variable Forms of Domain-Inclusion Rigidity and Determinacy -/

section RandomVariableDomainRigidity

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}

/-- Moment-free bounded-interval conditional-expectation determinacy and positivity-domain
rigidity for real random variables `X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` over `[a, b]` (`a < b`). -/
theorem measure_preimage_Icc_ne_zero_iff_and_map_eq_of_condExp_eq
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hdom : ∀ a b : ℝ, a < b → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 → P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Icc a b])[X₂] = (P₁[|X₁ ⁻¹' Set.Icc a b])[X₁]) :
    (∀ a b : ℝ, a < b → (P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0 ↔ P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0)) ∧
      P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  have hres := measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_eq
    (μ := P₁.map X₁) (ν := P₂.map X₂)
    (fun a b hab hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Icc] at hpos
      rw [Measure.map_apply hX₁ measurableSet_Icc]; exact hdom a b hab hpos)
    (fun a b hab hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Icc] at hpos
      rw [condSetMean_map P₂ hX₂ measurableSet_Icc, condSetMean_map P₁ hX₁ measurableSet_Icc]
      exact hmean a b hab hpos)
  refine ⟨fun a b hab ↦ ?_, hres.2⟩
  have h := hres.1 a b hab
  rwa [Measure.map_apply hX₁ measurableSet_Icc, Measure.map_apply hX₂ measurableSet_Icc] at h

/-- Moment-free bounded-interval conditional-expectation determinacy for real random variables
`X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` over `[a, b]` (`a < b`). -/
theorem map_eq_of_condExp_Icc_eq (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hdom : ∀ a b : ℝ, a < b → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 → P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Icc a b])[X₂] = (P₁[|X₁ ⁻¹' Set.Icc a b])[X₁]) :
    P₁.map X₁ = P₂.map X₂ :=
  (measure_preimage_Icc_ne_zero_iff_and_map_eq_of_condExp_eq hX₁ hX₂ hdom hmean).2

/-- Upper-tail conditional-expectation determinacy and positivity-domain rigidity for integrable
real random variables `X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` over `[t, ∞)`. -/
theorem measure_preimage_Ici_ne_zero_iff_and_map_eq_of_condExp_eq
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX₁_int : Integrable X₁ P₁) (hX₂_int : Integrable X₂ P₂)
    (hdom : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Ici t) ≠ 0 → P₁ (X₁ ⁻¹' Set.Ici t) ≠ 0)
    (hmean : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Ici t) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Ici t])[X₂] = (P₁[|X₁ ⁻¹' Set.Ici t])[X₁]) :
    (∀ t : ℝ, P₁ (X₁ ⁻¹' Set.Ici t) ≠ 0 ↔ P₂ (X₂ ⁻¹' Set.Ici t) ≠ 0) ∧
      P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  have hres := measure_Ici_ne_zero_iff_and_eq_of_condSetMean_Ici_eq
    (μ := P₁.map X₁) (ν := P₂.map X₂)
    ((integrable_map_measure aestronglyMeasurable_id hX₁.aemeasurable).mpr hX₁_int)
    ((integrable_map_measure aestronglyMeasurable_id hX₂.aemeasurable).mpr hX₂_int)
    (fun t hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Ici] at hpos
      rw [Measure.map_apply hX₁ measurableSet_Ici]; exact hdom t hpos)
    (fun t hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Ici] at hpos
      rw [condSetMean_map P₂ hX₂ measurableSet_Ici, condSetMean_map P₁ hX₁ measurableSet_Ici]
      exact hmean t hpos)
  refine ⟨fun t ↦ ?_, hres.2⟩
  have h := hres.1 t
  rwa [Measure.map_apply hX₁ measurableSet_Ici, Measure.map_apply hX₂ measurableSet_Ici] at h

/-- Upper-tail conditional-expectation determinacy for integrable real random variables
`X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` over `[t, ∞)`. -/
theorem map_eq_of_condExp_Ici_eq (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX₁_int : Integrable X₁ P₁) (hX₂_int : Integrable X₂ P₂)
    (hdom : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Ici t) ≠ 0 → P₁ (X₁ ⁻¹' Set.Ici t) ≠ 0)
    (hmean : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Ici t) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Ici t])[X₂] = (P₁[|X₁ ⁻¹' Set.Ici t])[X₁]) :
    P₁.map X₁ = P₂.map X₂ :=
  (measure_preimage_Ici_ne_zero_iff_and_map_eq_of_condExp_eq hX₁ hX₂ hX₁_int hX₂_int hdom hmean).2

/-- Lower-tail conditional-expectation determinacy and positivity-domain rigidity for integrable
real random variables `X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` over `(-∞, t]`. -/
theorem measure_preimage_Iic_ne_zero_iff_and_map_eq_of_condExp_eq
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX₁_int : Integrable X₁ P₁) (hX₂_int : Integrable X₂ P₂)
    (hdom : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Iic t) ≠ 0 → P₁ (X₁ ⁻¹' Set.Iic t) ≠ 0)
    (hmean : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Iic t) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Iic t])[X₂] = (P₁[|X₁ ⁻¹' Set.Iic t])[X₁]) :
    (∀ t : ℝ, P₁ (X₁ ⁻¹' Set.Iic t) ≠ 0 ↔ P₂ (X₂ ⁻¹' Set.Iic t) ≠ 0) ∧
      P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  have hres := measure_Iic_ne_zero_iff_and_eq_of_condSetMean_Iic_eq
    (μ := P₁.map X₁) (ν := P₂.map X₂)
    ((integrable_map_measure aestronglyMeasurable_id hX₁.aemeasurable).mpr hX₁_int)
    ((integrable_map_measure aestronglyMeasurable_id hX₂.aemeasurable).mpr hX₂_int)
    (fun t hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Iic] at hpos
      rw [Measure.map_apply hX₁ measurableSet_Iic]; exact hdom t hpos)
    (fun t hpos ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Iic] at hpos
      rw [condSetMean_map P₂ hX₂ measurableSet_Iic, condSetMean_map P₁ hX₁ measurableSet_Iic]
      exact hmean t hpos)
  refine ⟨fun t ↦ ?_, hres.2⟩
  have h := hres.1 t
  rwa [Measure.map_apply hX₁ measurableSet_Iic, Measure.map_apply hX₂ measurableSet_Iic] at h

/-- Lower-tail conditional-expectation determinacy for integrable real random variables
`X₁ : Ω₁ → ℝ` and `X₂ : Ω₂ → ℝ` over `(-∞, t]`. -/
theorem map_eq_of_condExp_Iic_eq (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX₁_int : Integrable X₁ P₁) (hX₂_int : Integrable X₂ P₂)
    (hdom : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Iic t) ≠ 0 → P₁ (X₁ ⁻¹' Set.Iic t) ≠ 0)
    (hmean : ∀ t : ℝ, P₂ (X₂ ⁻¹' Set.Iic t) ≠ 0 →
      (P₂[|X₂ ⁻¹' Set.Iic t])[X₂] = (P₁[|X₁ ⁻¹' Set.Iic t])[X₁]) :
    P₁.map X₁ = P₂.map X₂ :=
  (measure_preimage_Iic_ne_zero_iff_and_map_eq_of_condExp_eq hX₁ hX₂ hX₁_int hX₂_int hdom hmean).2

end RandomVariableDomainRigidity

end Papers.arxiv_2406_01849
