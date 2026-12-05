module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumExistence
import PaperLib.MeasureTheory.Integral.LogarithmicEnergy
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2405_05056.ConcentrationSets
import Papers.arxiv_2405_05056.EnsemblePartition
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Convolution Smoothing and Partition Function Lower Bound

This module establishes the convolution smoothing lower bound on the multi-trace partition
function `Z_N⁻¹ ≤ exp (N^2 * (E + η / 2))` for sufficiently large `N` (Section 3.2 of
Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*,
`arXiv:2405.05056`), proved under standard Lean axioms.

## Main declarations

* `eventually_inv_eigenvaluePartition_le_exp`: large-`N` upper bound on `(Z_N).toReal⁻¹` via
  uniform-interval convolution smoothing of the equilibrium measure and Jensen's inequality.

## Source correspondence

* Proof of Lemma `lem:expectation_values_restrict` (`main.tex`,
  lines 691–707).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section PartitionLowerBound

private theorem prod_ae_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure ν]
    {R₁ R₂ : ℝ} (h₁ : μ (Set.Icc (-R₁) R₁)ᶜ = 0) (h₂ : ν (Set.Icc (-R₂) R₂)ᶜ = 0) :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Set.Icc (-R₁) R₁ ∧ p.2 ∈ Set.Icc (-R₂) R₂ := by
  have hp1 : (μ.prod ν) ((Set.Icc (-R₁) R₁)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, h₁, zero_mul]
  have hp2 : (μ.prod ν) (Set.univ ×ˢ (Set.Icc (-R₂) R₂)ᶜ) = 0 := by
    rw [Measure.prod_prod, h₂, mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hp1, compl_mem_ae_iff.mpr hp2] with p h1 h2
  simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, true_and, not_not] at h1 h2
  exact ⟨h1, h2⟩

private def convUnitMeas (μ : Measure ℝ) (ε : ℝ) : Measure ℝ :=
  (μ.prod unitIntervalMeas).map (fun q : ℝ × ℝ ↦ q.1 + ε * q.2)

private theorem isProbabilityMeasure_convUnitMeas (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ε : ℝ) : IsProbabilityMeasure (convUnitMeas μ ε) :=
  let _ := isProbabilityMeasure_unitIntervalMeas
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.add (measurable_const.mul measurable_snd)).aemeasurable)).mpr inferInstance

private theorem convUnitMeas_le_smul_volume (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ}
    (hε : 0 < ε) : convUnitMeas μ ε ≤ ENNReal.ofReal (ε⁻¹) • volume := by
  let _ := isProbabilityMeasure_unitIntervalMeas
  rw [Measure.le_iff]
  intro s hs
  have hm : Measurable (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  rw [convUnitMeas, Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm), smul_apply,
    smul_eq_mul]
  refine (lintegral_mono fun x ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hpre : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 + ε * q.2) ⁻¹' s) =
      (ε • ·) ⁻¹' ((x + ·) ⁻¹' s) := by ext t; simp [smul_eq_mul]
  exact (unitIntervalMeas_le_volume _).trans_eq (by
    rw [hpre, Measure.addHaar_preimage_smul volume hε.ne', Module.finrank_self,
      pow_one, abs_of_pos (inv_pos.mpr hε), measure_preimage_add])

private theorem lintegral_pi_le_pow_lintegral_volume {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (hν : ν ≤ c • volume) :
    ∀ (N : ℕ) {G : (Fin N → ℝ) → ℝ≥0∞}, Measurable G →
      ∫⁻ x, G x ∂(Measure.pi fun _ : Fin N ↦ ν) ≤ c ^ N * ∫⁻ x, G x ∂volume
  | 0, G, _ => by
      have h1 : Measure.pi (fun _ : Fin 0 ↦ ν) = Measure.dirac isEmptyElim := Measure.pi_of_empty _
      have h2 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac isEmptyElim := Measure.pi_of_empty _
      rw [h1, h2, pow_zero, one_mul]
  | N + 1, G, hG => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
      have hGm : Measurable (G ∘ e.symm) := hG.comp e.symm.measurable
      have h1 : ∫⁻ x, G x ∂(Measure.pi fun _ : Fin (N + 1) ↦ ν) =
          ∫⁻ x₀, ∫⁻ x', G (e.symm (x₀, x')) ∂(Measure.pi fun _ : Fin N ↦ ν) ∂ν := by
        calc ∫⁻ x, G x ∂(Measure.pi fun _ : Fin (N + 1) ↦ ν)
            = ∫⁻ x, (G ∘ e.symm) (e x) ∂(Measure.pi fun _ : Fin (N + 1) ↦ ν) := by simp
          _ = ∫⁻ p, (G ∘ e.symm) p ∂(ν.prod (Measure.pi fun _ : Fin N ↦ ν)) :=
              (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν) 0).lintegral_comp_emb
                e.measurableEmbedding (G ∘ e.symm)
          _ = _ := lintegral_prod _ hGm.aemeasurable
      have h2 : ∫⁻ x, G x ∂(volume : Measure (Fin (N + 1) → ℝ)) =
          ∫⁻ x₀, ∫⁻ x', G (e.symm (x₀, x')) ∂(volume : Measure (Fin N → ℝ)) ∂volume := by
        calc ∫⁻ x, G x ∂(volume : Measure (Fin (N + 1) → ℝ))
            = ∫⁻ x, (G ∘ e.symm) (e x) ∂(Measure.pi fun _ : Fin (N + 1) ↦ (volume : Measure ℝ)) :=
              by simp; rfl
          _ = ∫⁻ p, (G ∘ e.symm) p ∂((volume : Measure ℝ).prod (volume : Measure (Fin N → ℝ))) :=
              (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ (volume : Measure ℝ)) 0
                ).lintegral_comp_emb e.measurableEmbedding (G ∘ e.symm)
          _ = _ := lintegral_prod _ hGm.aemeasurable
      rw [h1, h2]
      calc ∫⁻ x₀, ∫⁻ x', G (e.symm (x₀, x')) ∂(Measure.pi fun _ : Fin N ↦ ν) ∂ν
          ≤ ∫⁻ x₀, c ^ N * ∫⁻ x', G (e.symm (x₀, x')) ∂(volume : Measure (Fin N → ℝ)) ∂ν :=
            lintegral_mono fun x₀ ↦ lintegral_pi_le_pow_lintegral_volume hν N
              (hGm.comp (measurable_const.prodMk measurable_id))
        _ = c ^ N * ∫⁻ x₀, ∫⁻ x', G (e.symm (x₀, x')) ∂(volume : Measure (Fin N → ℝ)) ∂ν :=
            lintegral_const_mul _ hGm.lintegral_prod_right'
        _ ≤ c ^ N * (c * ∫⁻ x₀, ∫⁻ x', G (e.symm (x₀, x'))
              ∂(volume : Measure (Fin N → ℝ)) ∂volume) := by
            gcongr; exact (lintegral_mono' hν le_rfl).trans_eq (lintegral_smul_measure _ _)
        _ = c ^ (N + 1) * ∫⁻ x₀, ∫⁻ x', G (e.symm (x₀, x'))
              ∂(volume : Measure (Fin N → ℝ)) ∂volume := by rw [pow_succ, mul_assoc]

private theorem convUnitMeas_compl_Icc_eq_zero {μ : Measure ℝ}
    {R ε : ℝ} (hR : μ (Set.Icc (-R) R)ᶜ = 0) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    convUnitMeas μ ε (Set.Icc (-(R + 1)) (R + 1))ᶜ = 0 := by
  let _ := isProbabilityMeasure_unitIntervalMeas
  have hm : Measurable (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  rw [convUnitMeas, Measure.map_apply hm measurableSet_Icc.compl]
  have hsub : (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) ⁻¹' (Set.Icc (-(R + 1)) (R + 1))ᶜ ⊆
      (Set.Icc (-R) R)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ := fun q hq ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or,
      Set.mem_compl_iff, not_not, Set.mem_Icc] at hnot
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc] at hq
    exact hq ⟨by nlinarith [hnot.1.1, hnot.2.1], by nlinarith [hnot.1.2, hnot.2.2]⟩
  exact measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, hR, zero_mul])
    (by rw [Measure.prod_prod, unitIntervalMeas_compl_Icc, mul_zero]))

private theorem integral_neg_log_convUnitMeas_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R ε : ℝ} (_hR0 : 0 ≤ R) (hR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hlog : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
      ((convUnitMeas μ ε).prod (convUnitMeas μ ε)) ∧
    ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂((convUnitMeas μ ε).prod (convUnitMeas μ ε)) ≤
      ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ) := by
  let _ := isProbabilityMeasure_unitIntervalMeas
  let ν : Measure ℝ := convUnitMeas μ ε
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_convUnitMeas μ ε
  have hν_diag := prod_diag_eq_zero_of_le_smul_volume (convUnitMeas_le_smul_volume μ hε0)
  have hν_Icc := convUnitMeas_compl_Icc_eq_zero hR hε0.le hε1
  let C : ℝ := Real.log (2 * R + 3)
  let I_μ : ℝ := ∫ r : ℝ × ℝ, -Real.log |r.1 - r.2| ∂(μ.prod μ)
  have hm_sub : Measurable (fun p : ℝ × ℝ ↦ C - Real.log |p.1 - p.2|) :=
    measurable_const.sub (Real.measurable_log.comp
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)))
  have hshift : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 →
      ∫⁻ r : ℝ × ℝ, ENNReal.ofReal (C - Real.log |(r.1 + ε * s₁) - (r.2 + ε * s₂)|)
        ∂(μ.prod μ) ≤ ENNReal.ofReal (C + I_μ) := by
    intro s₁ s₂ hs₁ hs₂
    let μsh : ℝ → Measure ℝ := fun c ↦ μ.map (· + c)
    have hprob_sh : ∀ c, IsProbabilityMeasure (μsh c) := fun c ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const c).aemeasurable).mpr inferInstance
    have hIcc_sh : ∀ c : ℝ, |c| ≤ 1 → (μsh c) (Set.Icc (-(R + 1)) (R + 1))ᶜ = 0 := fun c hc ↦ by
      rw [Measure.map_apply (measurable_add_const c) measurableSet_Icc.compl]
      have hsub_c : (· + c) ⁻¹' (Set.Icc (-(R + 1)) (R + 1))ᶜ ⊆ (Set.Icc (-R) R)ᶜ :=
        fun x hx hxR ↦ hx (by
          rw [abs_le] at hc; rw [Set.mem_Icc] at hxR; exact ⟨by linarith, by linarith⟩)
      exact measure_mono_null hsub_c hR
    have hlog1_sh : ∀ c : ℝ, |c| ≤ 1 →
        Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (μsh c) := fun c hc ↦ by
      let _ := hprob_sh c
      have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ μsh c) 0
      rw [← hmp.map_eq]
      exact (integrable_map_measure (Continuous.aestronglyMeasurable
        (Continuous.log (by fun_prop) fun _ ↦ by positivity)) hmp.measurable.aemeasurable).mpr
        (integrable_pi_of_compl_Icc (n := 1) (Continuous.log (by fun_prop) fun _ ↦ by positivity :
          Continuous fun y : Fin 1 → ℝ ↦ Real.log (1 + (y 0) ^ 2)) (μsh c) (hIcc_sh c hc))
    have hself_prod : ∀ c : ℝ, ((μsh c).prod (μsh c)) =
        (μ.prod μ).map (Prod.map (· + c) (· + c)) := fun c ↦
      Measure.map_prod_map μ μ (measurable_add_const c) (measurable_add_const c)
    have hdiag_sh : ∀ c : ℝ, ((μsh c).prod (μsh c)) {p : ℝ × ℝ | p.1 = p.2} = 0 := fun c ↦ by
      rw [hself_prod c, Measure.map_apply
        ((measurable_add_const c).prodMap (measurable_add_const c))
        (measurableSet_eq_fun measurable_fst measurable_snd)]
      convert hdiag using 2; ext ⟨a, b⟩; simp
    have hm_log : Measurable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) :=
      Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
    have hlog2_sh : ∀ c : ℝ,
        Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) ((μsh c).prod (μsh c)) ∧
        ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂((μsh c).prod (μsh c)) = I_μ := fun c ↦ by
      have hm : Measurable (Prod.map (· + c) (· + c) : ℝ × ℝ → ℝ × ℝ) :=
        (measurable_add_const c).prodMap (measurable_add_const c)
      constructor
      · rw [hself_prod c, integrable_map_measure hm_log.stronglyMeasurable.aestronglyMeasurable
          hm.aemeasurable, show (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) ∘ Prod.map (· + c) (· + c) =
            fun r : ℝ × ℝ ↦ Real.log |r.1 - r.2| by ext ⟨a, b⟩; dsimp; ring_nf]
        exact hlog
      · rw [hself_prod c, integral_map hm.aemeasurable
          (f := fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|)
          hm_log.neg.stronglyMeasurable.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ ↦ by dsimp; ring_nf)
    let _ := hprob_sh (ε * s₁); let _ := hprob_sh (ε * s₂)
    have hc₁ : |ε * s₁| ≤ 1 := by rw [abs_of_nonneg (mul_nonneg hε0.le hs₁.1)]; nlinarith [hs₁.2]
    have hc₂ : |ε * s₂| ≤ 1 := by rw [abs_of_nonneg (mul_nonneg hε0.le hs₂.1)]; nlinarith [hs₂.2]
    have hint12 := MeasureTheory.integrable_log_abs_sub_prod
      (hlog1_sh _ hc₁) (hlog1_sh _ hc₂) (hdiag_sh _) (hdiag_sh _) (hlog2_sh _).1 (hlog2_sh _).1
    have hdiff := MeasureTheory.integral_neg_log_abs_diff_nonneg
      (hlog1_sh _ hc₁) (hlog1_sh _ hc₂) (hdiag_sh _) (hdiag_sh _) (hlog2_sh _).1 (hlog2_sh _).1
    rw [(hlog2_sh (ε * s₁)).2, (hlog2_sh (ε * s₂)).2] at hdiff
    have hae_nn : ∀ᵐ p : ℝ × ℝ ∂((μsh (ε * s₁)).prod (μsh (ε * s₂))),
        0 ≤ C - Real.log |p.1 - p.2| := by
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.prod_diag_eq_zero_of_self (hdiag_sh _)),
        prod_ae_mem_Icc (hIcc_sh _ hc₁) (hIcc_sh _ hc₂)] with p hne ⟨hp1, hp2⟩
      exact sub_nonneg.mpr (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne))
        (abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩))
    have hint_C : Integrable (fun p : ℝ × ℝ ↦ C - Real.log |p.1 - p.2|)
        ((μsh (ε * s₁)).prod (μsh (ε * s₂))) := (integrable_const C).sub hint12
    have hlint_eq : ∫⁻ r : ℝ × ℝ,
          ENNReal.ofReal (C - Real.log |(r.1 + ε * s₁) - (r.2 + ε * s₂)|) ∂(μ.prod μ) =
        ENNReal.ofReal (∫ p : ℝ × ℝ, (C - Real.log |p.1 - p.2|)
          ∂((μsh (ε * s₁)).prod (μsh (ε * s₂)))) := by
      conv_rhs => rw [ofReal_integral_eq_lintegral_ofReal hint_C hae_nn,
        Measure.map_prod_map μ μ (measurable_add_const _) (measurable_add_const _),
        lintegral_map hm_sub.ennreal_ofReal
          ((measurable_add_const _).prodMap (measurable_add_const _))]
      rfl
    have hint_split : ∫ p : ℝ × ℝ, (C - Real.log |p.1 - p.2|)
        ∂((μsh (ε * s₁)).prod (μsh (ε * s₂))) =
        C + ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂((μsh (ε * s₁)).prod (μsh (ε * s₂))) := by
      rw [integral_sub (integrable_const C) hint12, integral_const, probReal_univ, one_smul,
        integral_neg, sub_eq_add_neg]
    rw [hlint_eq, hint_split]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hm_add : Measurable (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  have hL_le : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (C - Real.log |p.1 - p.2|) ∂(ν.prod ν) ≤
      ENNReal.ofReal (C + I_μ) := by
    let G4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (C - Real.log |p.1 - p.2|)) ∘
        Prod.map (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) (fun q : ℝ × ℝ ↦ q.1 + ε * q.2)
    have hG4_m : Measurable G4 := hm_sub.ennreal_ofReal.comp (hm_add.prodMap hm_add)
    dsimp only [ν, convUnitMeas]
    rw [Measure.map_prod_map (μ.prod unitIntervalMeas) (μ.prod unitIntervalMeas) hm_add hm_add,
      lintegral_map hm_sub.ennreal_ofReal (hm_add.prodMap hm_add),
      show (fun a : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (C - Real.log
          |(Prod.map (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) a).1 -
            (Prod.map (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) a).2|)) =
        G4 from rfl,
      lintegral_prod _ hG4_m.aemeasurable,
      lintegral_congr fun q₁ ↦ lintegral_prod (fun q₂ ↦ G4 (q₁, q₂))
        (hG4_m.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    have hm1 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        ∫⁻ s₂, G4 (p.1, (p.2, s₂)) ∂unitIntervalMeas) :=
      (hG4_m.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
    rw [lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable,
      lintegral_congr fun x₁ ↦ lintegral_congr fun s₁ ↦
        lintegral_lintegral_swap (f := fun x₂ s₂ ↦ G4 ((x₁, s₁), (x₂, s₂)))
          (hG4_m.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    have hm2 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        ∫⁻ x₂, G4 ((p.1.1, p.1.2), (x₂, p.2)) ∂μ) :=
      (hG4_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
    rw [lintegral_lintegral_swap hm2.lintegral_prod_right'.aemeasurable,
      lintegral_congr fun s₁ ↦ lintegral_lintegral_swap
        (f := fun x₁ s₂ ↦ ∫⁻ x₂, G4 ((x₁, s₁), (x₂, s₂)) ∂μ) ((hG4_m.comp
          (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
          ).lintegral_prod_right'.aemeasurable)]
    have hae_u1 : ∀ᵐ s ∂unitIntervalMeas, s ∈ Set.Icc (0 : ℝ) 1 :=
      ae_mem_Icc_unitIntervalMeas
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (C + I_μ))
      (hae_u1.mono fun s₁ hs₁ ↦ (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (C + I_μ))
        (hae_u1.mono fun s₂ hs₂ ↦ ?_)).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one]))).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    rw [← lintegral_prod (fun r : ℝ × ℝ ↦ G4 ((r.1, s₁), (r.2, s₂)))
      (hG4_m.comp ((measurable_fst.prodMk measurable_const).prodMk
        (measurable_snd.prodMk measurable_const))).aemeasurable]
    exact hshift s₁ s₂ hs₁ hs₂
  have hae_ν_nn : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 ≤ C - Real.log |p.1 - p.2| := by
    filter_upwards [compl_mem_ae_iff.mpr hν_diag, prod_ae_mem_Icc hν_Icc hν_Icc] with p hne ⟨h1, h2⟩
    exact sub_nonneg.mpr (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne))
      (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩))
  have hint_sub : Integrable (fun p : ℝ × ℝ ↦ C - Real.log |p.1 - p.2|) (ν.prod ν) :=
    ⟨hm_sub.stronglyMeasurable.aestronglyMeasurable,
      (lintegral_congr_ae (hae_ν_nn.mono fun p hp ↦ Real.eNorm_of_nonneg hp)).trans_lt
        (hL_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_ν : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν) :=
    ((integrable_const C).sub hint_sub).congr (Eventually.of_forall fun p ↦ by dsimp; ring)
  refine ⟨hint_ν, ?_⟩
  have hCI_nn : 0 ≤ C + I_μ := by
    have hae_μ : ∀ᵐ r : ℝ × ℝ ∂(μ.prod μ), 0 ≤ C - Real.log |r.1 - r.2| := by
      filter_upwards [compl_mem_ae_iff.mpr hdiag, prod_ae_mem_Icc hR hR] with r hne ⟨hr1, hr2⟩
      exact sub_nonneg.mpr (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne))
        (abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩))
    have h0 := integral_nonneg_of_ae hae_μ
    rw [integral_sub (integrable_const C) hlog, integral_const, probReal_univ, one_smul] at h0
    dsimp [I_μ]; rw [integral_neg]; linarith
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL_le
  rw [← integral_eq_lintegral_of_nonneg_ae hae_ν_nn hm_sub.stronglyMeasurable.aestronglyMeasurable,
    integral_sub (integrable_const C) hint_ν, integral_const, probReal_univ, one_smul,
    ENNReal.toReal_ofReal hCI_nn] at hreal_le
  change ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν) ≤ I_μ
  rw [integral_neg]; linarith

private theorem pi_convUnitMeas_eq_map {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) :
    Measure.pi (fun _ : Fin k ↦ convUnitMeas μ ε) =
      (Measure.pi fun _ : Fin k ↦ μ.prod unitIntervalMeas).map
        (fun z : Fin k → ℝ × ℝ ↦ fun i : Fin k ↦ (z i).1 + ε * (z i).2) := by
  let _ := isProbabilityMeasure_unitIntervalMeas
  let _ : IsProbabilityMeasure (convUnitMeas μ ε) := isProbabilityMeasure_convUnitMeas μ ε
  have hm : Measurable (fun z : Fin k → ℝ × ℝ ↦ fun i : Fin k ↦ (z i).1 + ε * (z i).2) :=
    Measurable.of_eval fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).add
        (measurable_const.mul (measurable_snd.comp (measurable_pi_apply i)))
  have hm1 : Measurable (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  refine Measure.pi_eq
    (μ' := (Measure.pi fun _ : Fin k ↦ μ.prod unitIntervalMeas).map
      (fun z : Fin k → ℝ × ℝ ↦ fun i : Fin k ↦ (z i).1 + ε * (z i).2))
    (μ := fun _ : Fin k ↦ convUnitMeas μ ε) fun s hs ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun z : Fin k → ℝ × ℝ ↦ fun i : Fin k ↦ (z i).1 + ε * (z i).2) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i : Fin k ↦ (fun q : ℝ × ℝ ↦ q.1 + ε * q.2) ⁻¹' (s i)) by
      ext z; simp,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hm1 (hs i)).symm

/-- For every `η > 0`, the inverse partition function satisfies
`Z_N⁻¹ ≤ exp (N^2 * (E + η / 2))` for all sufficiently large `N`. -/
theorem eventually_inv_eigenvaluePartition_le_exp {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop,
      (eigenvaluePartition β k U N).toReal⁻¹ ≤
        Real.exp ((N : ℝ) ^ 2 * ((minEnergy β k U).toReal + η / 2)) := by
  let _ := isProbabilityMeasure_unitIntervalMeas
  let μ_E := equilibriumMeasure h
  let E := (minEnergy β k U).toReal
  obtain ⟨R, hR0, hR⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  have hdiag_E := equilibriumMeasure_prod_diag_eq_zero h
  have hlog_E := integrable_log_abs_sub_equilibriumMeasure h
  have hE_eq : E = ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)) +
      (β / 2) * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2|
        ∂((μ_E : Measure ℝ).prod (μ_E : Measure ℝ)) := by
    have h1 : (E : EReal) = multiTraceEnergy β k U μ_E :=
      (coe_toReal_minEnergy h).trans (multiTraceEnergy_equilibriumMeasure h).symm
    rw [multiTraceEnergy_eq_integral μ_E (Or.inr (equilibriumMeasure_pi_diagonalPairSet_eq_zero h))
      (integrable_U_equilibriumMeasure h)
      (integrable_permAvg_uVdm_of_log_abs β h.k_ge_two _ hdiag_E hlog_E),
      integral_permAvg_uVdm β h.k_ge_two _ hdiag_E hlog_E] at h1
    have h2 := EReal.coe_eq_coe_iff.mp h1; rw [integral_neg]; linarith
  have htend_ε : Tendsto (fun ε : ℝ ↦
      ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ convUnitMeas (μ_E : Measure ℝ) ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)))) := by
    let P : Measure (Fin k → ℝ × ℝ) :=
      Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ).prod unitIntervalMeas
    let Φ : ℝ → (Fin k → ℝ × ℝ) → (Fin k → ℝ) := fun ε z i ↦ (z i).1 + ε * (z i).2
    have hΦ_m : ∀ ε : ℝ, Measurable (Φ ε) := fun ε ↦ Measurable.of_eval fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).add
        (measurable_const.mul (measurable_snd.comp (measurable_pi_apply i)))
    obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin k ↦
        isCompact_Icc (a := -(R + 1)) (b := R + 1)).exists_bound_of_continuousOn
      h.continuous_U.continuousOn
    have hae_P : ∀ᵐ z : Fin k → ℝ × ℝ ∂P,
        ∀ i : Fin k, (z i).1 ∈ Set.Icc (-R) R ∧ (z i).2 ∈ Set.Icc (0 : ℝ) 1 := by
      have hsub_P : {z : Fin k → ℝ × ℝ |
          ¬ ∀ i : Fin k, (z i).1 ∈ Set.Icc (-R) R ∧ (z i).2 ∈ Set.Icc (0 : ℝ) 1} ⊆
          ⋃ i : Fin k, Function.eval i ⁻¹'
            ((Set.Icc (-R) R)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) := fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, not_forall] at hz
        rcases hz with ⟨i, hi⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        by_contra hnot
        simp only [Set.mem_preimage, Function.eval, Set.mem_union, Set.mem_prod, Set.mem_univ,
          and_true, true_and, not_or, Set.mem_compl_iff, not_not] at hnot
        exact hi hnot
      exact ae_iff.mpr (measure_mono_null hsub_P (measure_iUnion_null fun i ↦
        ((measurePreserving_eval (fun _ : Fin k ↦ (μ_E : Measure ℝ).prod unitIntervalMeas) i
          ).measure_preimage ((measurableSet_Icc.compl.prod MeasurableSet.univ).union
            (MeasurableSet.univ.prod measurableSet_Icc.compl)).nullMeasurableSet).trans
          (measure_union_null (by rw [Measure.prod_prod, hR, zero_mul])
            (by rw [Measure.prod_prod, unitIntervalMeas_compl_Icc, mul_zero]))))
    have hdct : Tendsto (fun ε : ℝ ↦ ∫ z, U (Φ ε z) ∂P) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ z, U (Φ 0 z) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max 0 M)
        (Eventually.of_forall fun ε ↦ (h.continuous_U.comp (continuous_pi fun i ↦
          (continuous_fst.comp (continuous_apply i)).add
            (continuous_const.mul (continuous_snd.comp (continuous_apply i)))
          )).aestronglyMeasurable)
        ?_ (integrable_const (max 0 M))
        (Eventually.of_forall fun z ↦ (h.continuous_U.comp (continuous_pi fun i ↦
          continuous_const.add (continuous_id.mul continuous_const)
          )).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact hae_P.mono fun z hz ↦ (hM (Φ ε z) fun i _ ↦ ⟨by nlinarith [(hz i).1.1, (hz i).2.1,
        hε.1, hε.2], by nlinarith [(hz i).1.2, (hz i).2.2, hε.1, hε.2]⟩).trans (le_max_right 0 M)
    have hmap_eq : ∀ ε : ℝ,
        ∫ y, U y ∂(Measure.pi fun _ : Fin k ↦ convUnitMeas (μ_E : Measure ℝ) ε) =
          ∫ z, U (Φ ε z) ∂P := fun ε ↦ by
      rw [pi_convUnitMeas_eq_map (μ_E : Measure ℝ) ε,
        integral_map (hΦ_m ε).aemeasurable h.continuous_U.aestronglyMeasurable]
    have h0_meas : convUnitMeas (μ_E : Measure ℝ) 0 = (μ_E : Measure ℝ) := by
      rw [convUnitMeas, show (fun q : ℝ × ℝ ↦ q.1 + (0 : ℝ) * q.2) = Prod.fst by ext q; simp,
        Measure.map_fst_prod, measure_univ, one_smul]
    simpa [hmap_eq, show ∫ z, U (Φ 0 z) ∂P =
        ∫ y, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)) by rw [← hmap_eq 0, h0_meas]]
      using hdct
  obtain ⟨ε, hU_lt, hε0, hε1'⟩ := ((htend_ε.eventually (gt_mem_nhds (by linarith :
      ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)) <
        ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)) + η / 8))).and
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  let ν : Measure ℝ := convUnitMeas (μ_E : Measure ℝ) ε
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_convUnitMeas (μ_E : Measure ℝ) ε
  have hν_le := convUnitMeas_le_smul_volume (μ_E : Measure ℝ) hε0
  have hν_diag := prod_diag_eq_zero_of_le_smul_volume hν_le
  have hν_Icc := convUnitMeas_compl_Icc_eq_zero hR hε0.le hε1'.le
  rcases integral_neg_log_convUnitMeas_le hR0 hR hdiag_E hlog_E hε0 hε1'.le with
    ⟨hν_log, hν_log_le⟩
  let I_Uν : ℝ := ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ ν)
  let V_ν : ℝ := (β / 2) * ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(ν.prod ν)
  have hIν_lt : I_Uν - V_ν < E + η / 8 := by
    have h1 : -V_ν = (β / 2) * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν) := by
      dsimp [V_ν]; rw [integral_neg]; ring
    linarith [mul_le_mul_of_nonneg_left hν_log_le (by linarith [h.β_pos] : (0 : ℝ) ≤ β / 2)]
  have htend_symm := tendsto_integral_symmAvg_of_compl_Icc_eq_zero h.continuous_U ν hν_Icc
  have htend_err : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (|V_ν| + |Real.log (ε⁻¹)|)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const
      (|V_ν| + |Real.log (ε⁻¹)|)
  filter_upwards [eventually_ge_atTop 2,
    htend_symm.eventually (gt_mem_nhds (by linarith : I_Uν < I_Uν + η / 8)),
    htend_err.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4))] with
    N hN2 hsymm_lt herr_lt
  let νN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ν
  have hdiagN : νN (diagonalPairSet N) = 0 := (pi_diagonalPairSet_eq_zero_iff hN2 ν).mpr hν_diag
  have hsymm_int := integrable_pi_of_compl_Icc (continuous_symmAvg h.continuous_U) ν hν_Icc (n := N)
  have hvdm_int := integrable_permAvg_uVdm_of_log_abs β hN2 ν hν_diag hν_log
  have hact_int : Integrable (fun x : Fin N → ℝ ↦ -eigenvalueAction β k U N x) νN := by
    rw [show (fun x : Fin N → ℝ ↦ -eigenvalueAction β k U N x) = fun x ↦
        -((N : ℝ) ^ 2 * symmAvg k N U x - (N : ℝ) * ((N : ℝ) - 1) * permAvg 2 N (uVdm β) x) by
      ext x; rw [eigenvalueAction_apply]]
    exact ((hsymm_int.const_mul _).sub (hvdm_int.const_mul _)).neg
  have hexp_ae : (fun x : Fin N → ℝ ↦ Real.exp (-eigenvalueAction β k U N x)) =ᵐ[νN]
      eigenvalueWeight β k U N :=
    eventuallyEq_iff_exists_mem.mpr ⟨(diagonalPairSet N)ᶜ, compl_mem_ae_iff.mpr hdiagN,
      fun x hx ↦ (eigenvalueWeight_eq_exp_neg_action β k U N hx).symm⟩
  have hw_int_νN := integrable_pi_of_compl_Icc
    (continuous_eigenvalueWeight h.β_pos h.continuous_U N) ν hν_Icc
  have hjensen : Real.exp (∫ x, -eigenvalueAction β k U N x ∂νN) ≤
      ∫ x, eigenvalueWeight β k U N x ∂νN :=
    (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ trivial) hact_int (hw_int_νN.congr hexp_ae.symm)).trans_eq
      (integral_congr_ae hexp_ae)
  have hlint_le := lintegral_pi_le_pow_lintegral_volume hν_le N
    ((measurable_eigenvalueWeight (β := β) h.continuous_U.measurable N).ennreal_ofReal)
  rw [← eigenvaluePartition_apply, ← ENNReal.ofReal_pow (inv_nonneg.mpr hε0.le)] at hlint_le
  have hreal_Z : ∫ x, eigenvalueWeight β k U N x ∂νN ≤
      (ε⁻¹) ^ N * (eigenvaluePartition β k U N).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (eigenvalueWeight_nonneg β k U N)) hw_int_νN.aestronglyMeasurable]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (eigenvaluePartition_ne_top h N)) hlint_le).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
  have hact_val : ∫ x, eigenvalueAction β k U N x ∂νN =
      (N : ℝ) ^ 2 * (∫ x, symmAvg k N U x ∂νN) - (N : ℝ) * ((N : ℝ) - 1) * V_ν := by
    rw [show eigenvalueAction β k U N = fun x : Fin N → ℝ ↦
        (N : ℝ) ^ 2 * symmAvg k N U x - (N : ℝ) * ((N : ℝ) - 1) * permAvg 2 N (uVdm β) x by
      ext x; exact eigenvalueAction_apply β k U N x,
      integral_sub (hsymm_int.const_mul _) (hvdm_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_permAvg_uVdm β hN2 ν hν_diag hν_log]
  have hpow_exp : (ε⁻¹) ^ N = Real.exp ((N : ℝ) * Real.log (ε⁻¹)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.mpr hε0), mul_comm]
  have hexp_prod : Real.exp (∫ x, -eigenvalueAction β k U N x ∂νN) ≤
      Real.exp ((N : ℝ) * Real.log (ε⁻¹)) * (eigenvaluePartition β k U N).toReal :=
    hjensen.trans (hreal_Z.trans_eq (by rw [hpow_exp]))
  have hinv_le : (eigenvaluePartition β k U N).toReal⁻¹ ≤
      Real.exp ((∫ x, eigenvalueAction β k U N x ∂νN) + (N : ℝ) * Real.log (ε⁻¹)) := by
    rw [integral_neg] at hexp_prod
    have hmul := mul_le_mul_of_nonneg_left hexp_prod
      (Real.exp_pos (∫ x, eigenvalueAction β k U N x ∂νN)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← mul_assoc, ← Real.exp_add] at hmul
    exact (inv_le_iff_one_le_mul₀' (eigenvaluePartition_toReal_pos h N)).mpr (by rwa [mul_comm])
  refine hinv_le.trans (Real.exp_le_exp.mpr ?_)
  change _ ≤ (N : ℝ) ^ 2 * (E + η / 2)
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr_mul := mul_lt_mul_of_pos_left herr_lt (sq_pos_of_pos hN0)
  rw [show (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * (|V_ν| + |Real.log (ε⁻¹)|)) =
      (N : ℝ) * (|V_ν| + |Real.log (ε⁻¹)|) by field_simp [hN0.ne'], mul_add] at herr_mul
  have h1 := mul_lt_mul_of_pos_left hIν_lt (sq_pos_of_pos hN0)
  have h2 := mul_lt_mul_of_pos_left hsymm_lt (sq_pos_of_pos hN0)
  rw [mul_sub, mul_add] at h1; rw [mul_add] at h2
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self V_ν) hN0.le
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (ε⁻¹))) hN0.le
  rw [hact_val, show (N : ℝ) * ((N : ℝ) - 1) * V_ν = (N : ℝ) ^ 2 * V_ν - (N : ℝ) * V_ν by ring,
    show (N : ℝ) ^ 2 * (E + η / 2) =
      (N : ℝ) ^ 2 * E + (N : ℝ) ^ 2 * (η / 8) + (N : ℝ) ^ 2 * (η / 8) + (N : ℝ) ^ 2 * (η / 4) by
      ring]
  dsimp only [νN]; linarith

end PartitionLowerBound

end Papers.arxiv_2405_05056
