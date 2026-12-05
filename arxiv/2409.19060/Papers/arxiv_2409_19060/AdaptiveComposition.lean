module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.AdvancedComposition
import TauCeti.MeasureTheory.Integral.Bind

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-!
# Adaptive Advanced Composition Theorem for Pure Differential Privacy

Formalizes the adaptive `k`-fold Advanced Composition theorem (Dwork–Rothblum–Vadhan 2010;
Dwork–Roth 2014, Theorem 3.20; Bhattacharjee and Tandon 2024, Section 3.1) on canonical
`MeasureTheory` and `InformationTheory` carriers under standard Lean axioms:
1. `integral_exp_mul_llr_composeAdaptiveK_le`: inductive moment-generating function bound
   `∫ y, exp(t * llr P_k Q_k y) ∂P_k ≤ exp(k * t * (t + 1) * ε² / 2)` for `k`-step adaptive pure
   `ε`-DP kernels.
2. `adaptive_pureDP_advanced_composition`: `k`-step adaptive composition of pure `ε`-DP mechanisms
   satisfies `(orderCurateEps k ε δ', δ')`-differential privacy for every `0 < δ' ≤ 1`.
-/

section Helpers

private def snocMeasurableEquiv (Y : Type*) [MeasurableSpace Y] (k : ℕ) :
    (Fin k → Y) × Y ≃ᵐ (Fin (k + 1) → Y) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last k))
  left_inv p := by
    ext <;> simp
  right_inv z := Fin.snoc_init_self z
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    refine Fin.lastCases ?_ ?_ r
    · convert measurable_snd (α := Fin k → Y) (β := Y) using 2 with p
      exact Fin.snoc_last (α := fun _ : Fin (k + 1) ↦ Y) p.2 p.1
    · intro j
      convert (measurable_pi_apply j).comp (measurable_fst (α := Fin k → Y) (β := Y)) using 2
        with p
      exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1) ↦ Y) p.2 p.1 j
  measurable_invFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last k))
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact measurable_pi_apply j.castSucc

private lemma measurable_bind_map_prodMk
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {κ : α → Measure γ} (hκm : Measurable κ) (hκp : ∀ a, IsProbabilityMeasure (κ a)) :
    Measurable (fun a : α ↦ (κ a).map (Prod.mk a)) := by
  let K : Kernel α γ := ⟨κ, hκm⟩
  have _ : IsMarkovKernel K := ⟨fun a ↦ hκp a⟩
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heq :
      (fun a : α ↦ ((κ a).map (Prod.mk a)) E) =
        fun a : α ↦ ∫⁻ y : γ, E.indicator (1 : α × γ → ℝ≥0∞) (a, y) ∂(K a) := by
    ext a
    rw [Measure.map_apply measurable_prodMk_left hE]
    have hind :
        (fun y : γ ↦ E.indicator (1 : α × γ → ℝ≥0∞) (a, y)) =
          (Prod.mk a ⁻¹' E).indicator 1 := by
      ext y; by_cases hy : (a, y) ∈ E <;> simp [hy]
    rw [hind, lintegral_indicator (measurable_prodMk_left hE)]
    simp [K]
  rw [heq]
  have hm :
      Measurable (Function.uncurry (fun x z ↦ E.indicator (1 : α × γ → ℝ≥0∞) (x, z))) :=
    measurable_const.indicator hE
  exact hm.lintegral_kernel_prod_right

private lemma isProbabilityMeasure_bind_map_prodMk
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure α) [IsProbabilityMeasure P]
    {κ : α → Measure γ} (hκm : Measurable κ) (hκp : ∀ a, IsProbabilityMeasure (κ a)) :
    IsProbabilityMeasure (P.bind fun a ↦ (κ a).map (Prod.mk a)) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ (measurable_bind_map_prodMk hκm hκp).aemeasurable]
  have huniv : ∀ a : α, ((κ a).map (Prod.mk a)) Set.univ = 1 := by
    intro a
    have _ := hκp a
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
    simp
  simp [huniv]

private lemma bind_map_snoc_eq
    {Y : Type*} [MeasurableSpace Y] {k : ℕ}
    (P : Measure (Fin k → Y))
    {κ : (Fin k → Y) → Measure Y} (hκm : Measurable κ)
    (hκp : ∀ prev, IsProbabilityMeasure (κ prev)) :
    (P.bind fun prev ↦ (κ prev).map (Fin.snoc prev)) =
      (P.bind fun prev ↦ (κ prev).map (Prod.mk prev)).map (snocMeasurableEquiv Y k) := by
  have hm_prod := measurable_bind_map_prodMk hκm hκp
  rw [Measure.map_bind hm_prod.aemeasurable (snocMeasurableEquiv Y k).measurable.aemeasurable]
  congr 1
  funext prev
  rw [Measure.map_map (snocMeasurableEquiv Y k).measurable measurable_prodMk_left]
  rfl

private lemma integrable_exp_mul_llr_of_pure
    {Y : Type*} [MeasurableSpace Y] {ε t : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P]
    (hPQ : IsApproxIndistinguishable ε 0 P Q) (ht : 0 ≤ t) :
    Integrable (fun y ↦ Real.exp (t * MeasureTheory.llr P Q y)) P := by
  refine (integrable_const (Real.exp (t * ε))).mono'
    ((MeasureTheory.measurable_llr P Q).const_mul t).exp.aestronglyMeasurable ?_
  filter_upwards [hPQ.ae_abs_llr_le] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ht

private lemma bind_prod_integral_exp_mul_llr_le
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ η : α → Measure γ} (hκm : Measurable κ) (hηm : Measurable η)
    (hκp : ∀ a, IsProbabilityMeasure (κ a)) (hηp : ∀ a, IsProbabilityMeasure (η a))
    {ε₁ ε t : ℝ} (_hε₁ : 0 ≤ ε₁) (_hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hPQ : IsApproxIndistinguishable ε₁ 0 P Q)
    (hκη : ∀ a, IsApproxIndistinguishable ε 0 (κ a) (η a)) :
    ∫ p, Real.exp (t * MeasureTheory.llr
      (P.bind fun a ↦ (κ a).map (Prod.mk a))
      (Q.bind fun a ↦ (η a).map (Prod.mk a)) p)
      ∂(P.bind fun a ↦ (κ a).map (Prod.mk a)) ≤
      (∫ a, Real.exp (t * MeasureTheory.llr P Q a) ∂P) *
        Real.exp (t * (t + 1) * ε ^ 2 / 2) := by
  let μ := P.bind fun a ↦ (κ a).map (Prod.mk a)
  let ν := Q.bind fun a ↦ (η a).map (Prod.mk a)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_bind_map_prodMk P hκm hκp
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_bind_map_prodMk Q hηm hηp
  have hm_κ : Measurable (fun a : α ↦ (κ a).map (Prod.mk a)) :=
    measurable_bind_map_prodMk hκm hκp
  have hm_η : Measurable (fun a : α ↦ (η a).map (Prod.mk a)) :=
    measurable_bind_map_prodMk hηm hηp
  have hμν_ind : IsApproxIndistinguishable (ε₁ + ε) 0 μ ν := by
    have hb := IsApproxIndistinguishable.bindProd_of_isProbabilityMeasure
      hκm.aemeasurable hηm.aemeasurable hκp hηp hPQ hκη
    simpa using hb
  have hμν : μ ≪ ν := hμν_ind.absolutelyContinuous
  let r : α × γ → ℝ≥0∞ := μ.rnDeriv ν
  let r₀ : α → ℝ≥0∞ := P.rnDeriv Q
  let q : α × γ → ℝ≥0∞ := fun p ↦ r p / r₀ p.1
  have hr_meas : Measurable r := Measure.measurable_rnDeriv μ ν
  have hr₀_meas : Measurable r₀ := Measure.measurable_rnDeriv P Q
  have hq_meas : Measurable q := hr_meas.div (hr₀_meas.comp measurable_fst)
  have hwd_μ : ν.withDensity r = μ := Measure.withDensity_rnDeriv_eq μ ν hμν
  let H : Kernel α γ := ⟨η, hηm⟩
  have _ : IsMarkovKernel H := ⟨fun a ↦ hηp a⟩
  have h_r_bounds :
      ∀ᵐ p ∂ν, r p ≤ ENNReal.ofReal (Real.exp ε) * r₀ p.1 ∧
        r₀ p.1 ≤ ENNReal.ofReal (Real.exp ε) * r p := by
    have hlam_eval : ∀ E : Set (α × γ), MeasurableSet E →
        ∫⁻ p in E, r₀ p.1 ∂ν = ∫⁻ a, ((η a).map (Prod.mk a)) E ∂P := by
      intro E hE
      have hf_m : Measurable (fun p : α × γ ↦ E.indicator (fun p : α × γ ↦ r₀ p.1) p) :=
        (hr₀_meas.comp measurable_fst).indicator hE
      rw [← lintegral_indicator hE, Measure.lintegral_bind hm_η.aemeasurable hf_m.aemeasurable]
      have hinner : ∀ a : α,
          ∫⁻ z, E.indicator (fun p : α × γ ↦ r₀ p.1) z ∂((η a).map (Prod.mk a)) =
            r₀ a * ((η a).map (Prod.mk a)) E := by
        intro a
        have _ := hηp a
        rw [lintegral_map hf_m measurable_prodMk_left]
        have hind :
            (fun y : γ ↦ E.indicator (fun p : α × γ ↦ r₀ p.1) (a, y)) =
              fun y : γ ↦ r₀ a * (Prod.mk a ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
          ext y; by_cases hy : (a, y) ∈ E <;> simp [hy]
        rw [hind, lintegral_const_mul _ (measurable_const.indicator (measurable_prodMk_left hE)),
          lintegral_indicator (measurable_prodMk_left hE),
          Measure.map_apply measurable_prodMk_left hE]
        simp
      simp_rw [hinner]
      have hm_map : Measurable (fun a : α ↦ ((η a).map (Prod.mk a)) E) :=
        (Measure.measurable_coe hE).comp hm_η
      calc
        ∫⁻ a, r₀ a * ((η a).map (Prod.mk a)) E ∂Q
          = ∫⁻ a, ((η a).map (Prod.mk a)) E ∂(Q.withDensity r₀) := by
              simpa [Pi.mul_apply] using
                (lintegral_withDensity_eq_lintegral_mul Q hr₀_meas hm_map).symm
        _ = ∫⁻ a, ((η a).map (Prod.mk a)) E ∂P := by
              rw [Measure.withDensity_rnDeriv_eq P Q hPQ.absolutelyContinuous]
    have h1 : r ≤ᵐ[ν] fun p ↦ ENNReal.ofReal (Real.exp ε) * r₀ p.1 := by
      refine MeasureTheory.ae_le_of_forall_setLIntegral_le_of_sigmaFinite hr_meas
        fun E hE _ ↦ ?_
      have hm_r₀ : Measurable (fun p : α × γ ↦ r₀ p.1) := hr₀_meas.comp measurable_fst
      calc
        ∫⁻ p in E, r p ∂ν = μ E := by rw [← withDensity_apply r hE, hwd_μ]
        _ = ∫⁻ a, ((κ a).map (Prod.mk a)) E ∂P := Measure.bind_apply hE hm_κ.aemeasurable
        _ ≤ ∫⁻ a, ENNReal.ofReal (Real.exp ε) * ((η a).map (Prod.mk a)) E ∂P := by
              refine lintegral_mono fun a ↦ ?_
              rw [Measure.map_apply measurable_prodMk_left hE,
                Measure.map_apply measurable_prodMk_left hE]
              exact (hκη a).le_smul (Prod.mk a ⁻¹' E)
        _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ a, ((η a).map (Prod.mk a)) E ∂P :=
              lintegral_const_mul _ ((Measure.measurable_coe hE).comp hm_η)
        _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ p in E, r₀ p.1 ∂ν := by rw [hlam_eval E hE]
        _ = ∫⁻ p in E, ENNReal.ofReal (Real.exp ε) * r₀ p.1 ∂ν := by
              rw [← lintegral_indicator hE, ← lintegral_indicator hE,
                ← lintegral_const_mul _ (hm_r₀.indicator hE)]
              congr 1; funext p; by_cases hp : p ∈ E <;> simp [hp]
    have h2 : (fun p : α × γ ↦ r₀ p.1) ≤ᵐ[ν]
        fun p ↦ ENNReal.ofReal (Real.exp ε) * r p := by
      refine MeasureTheory.ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        (hr₀_meas.comp measurable_fst) fun E hE _ ↦ ?_
      calc
        ∫⁻ p in E, r₀ p.1 ∂ν = ∫⁻ a, ((η a).map (Prod.mk a)) E ∂P := hlam_eval E hE
        _ ≤ ∫⁻ a, ENNReal.ofReal (Real.exp ε) * ((κ a).map (Prod.mk a)) E ∂P := by
              refine lintegral_mono fun a ↦ ?_
              rw [Measure.map_apply measurable_prodMk_left hE,
                Measure.map_apply measurable_prodMk_left hE]
              exact (hκη a).symm.le_smul (Prod.mk a ⁻¹' E)
        _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ a, ((κ a).map (Prod.mk a)) E ∂P :=
              lintegral_const_mul _ ((Measure.measurable_coe hE).comp hm_κ)
        _ = ENNReal.ofReal (Real.exp ε) * μ E := by
              rw [← Measure.bind_apply hE hm_κ.aemeasurable]
        _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ p in E, r p ∂ν := by
              rw [← withDensity_apply r hE, hwd_μ]
        _ = ∫⁻ p in E, ENNReal.ofReal (Real.exp ε) * r p ∂ν := by
              rw [← lintegral_indicator hE, ← lintegral_indicator hE,
                ← lintegral_const_mul _ (hr_meas.indicator hE)]
              congr 1; funext p; by_cases hp : p ∈ E <;> simp [hp]
    exact h1.and h2
  have hae_q_bounds :
      ∀ᵐ a ∂P, ∀ᵐ y ∂(η a),
        r (a, y) ≤ ENNReal.ofReal (Real.exp ε) * r₀ a ∧
          r₀ a ≤ ENNReal.ofReal (Real.exp ε) * r (a, y) := by
    have hbind := Measure.ae_ae_of_ae_bind hm_η.aemeasurable h_r_bounds
    refine hPQ.absolutelyContinuous ?_
    filter_upwards [hbind] with a ha
    exact ae_of_ae_map measurable_prodMk_left.aemeasurable ha
  have hae_lintegral_q : ∀ᵐ a ∂P, ∫⁻ y, q (a, y) ∂(η a) = 1 := by
    have hr_uncurry : Measurable (Function.uncurry fun a y ↦ r (a, y)) := hr_meas
    have h_eq_Q : (fun a : α ↦ ∫⁻ y, r (a, y) ∂(η a)) =ᵐ[Q] r₀ := by
      refine MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (hr_uncurry.lintegral_kernel_prod_right (κ := H)) hr₀_meas fun A hA _ ↦ ?_
      have hind_m : Measurable ((A ×ˢ Set.univ).indicator r) :=
        hr_meas.indicator (hA.prod MeasurableSet.univ)
      have hset :
          ∫⁻ a in A, (∫⁻ y, r (a, y) ∂(η a)) ∂Q =
            ∫⁻ p, (A ×ˢ Set.univ).indicator r p ∂ν := by
        rw [← lintegral_indicator hA, Measure.lintegral_bind hm_η.aemeasurable hind_m.aemeasurable]
        refine lintegral_congr fun a ↦ ?_
        have _ := hηp a
        rw [lintegral_map hind_m measurable_prodMk_left]
        by_cases haA : a ∈ A
        · simp [haA]
        · simp [haA]
      rw [hset, lintegral_indicator (hA.prod MeasurableSet.univ),
        ← withDensity_apply r (hA.prod MeasurableSet.univ), hwd_μ,
        Measure.bind_apply (hA.prod MeasurableSet.univ) hm_κ.aemeasurable]
      have hmap_univ : ∀ a : α,
          ((κ a).map (Prod.mk a)) (A ×ˢ Set.univ) = A.indicator (1 : α → ℝ≥0∞) a := by
        intro a
        have _ := hκp a
        rw [Measure.map_apply measurable_prodMk_left (hA.prod MeasurableSet.univ)]
        by_cases haA : a ∈ A
        · have hpre : (Prod.mk a : γ → α × γ) ⁻¹' (A ×ˢ (Set.univ : Set γ)) = Set.univ := by
            ext y; simp [haA]
          simp [haA, hpre]
        · have hpre : (Prod.mk a : γ → α × γ) ⁻¹' (A ×ˢ (Set.univ : Set γ)) = ∅ := by
            ext y; simp [haA]
          simp [haA, hpre]
      simp_rw [hmap_univ]
      rw [lintegral_indicator hA, ← withDensity_apply r₀ hA,
        Measure.withDensity_rnDeriv_eq P Q hPQ.absolutelyContinuous]
      simp
    filter_upwards [hPQ.absolutelyContinuous h_eq_Q, hPQ.ae_toReal_rnDeriv_mem_Icc] with a ha1 ha2
    have hr₀_pos : 0 < (r₀ a).toReal := (Real.exp_pos _).trans_le ha2.1
    have hr₀_ne_zero : r₀ a ≠ 0 := by intro h0; simp [h0] at hr₀_pos
    have hr₀_ne_top : r₀ a ≠ ⊤ := by intro ht0; simp [ht0] at hr₀_pos
    have hdiv_eq :
        (fun y : γ ↦ q (a, y)) = fun y : γ ↦ (r₀ a)⁻¹ * r (a, y) := by
      funext y
      dsimp [q]
      rw [div_eq_mul_inv, mul_comm]
    have hmul := lintegral_const_mul (r₀ a)⁻¹
      (hr_meas.comp (@measurable_prodMk_left α γ _ _ a)) (μ := η a)
    calc
      ∫⁻ y, q (a, y) ∂(η a) = ∫⁻ y, (r₀ a)⁻¹ * r (a, y) ∂(η a) := by simp_rw [hdiv_eq]
      _ = (r₀ a)⁻¹ * ∫⁻ y, r (a, y) ∂(η a) := hmul
      _ = (r₀ a)⁻¹ * r₀ a := by rw [ha1]
      _ = 1 := ENNReal.inv_mul_cancel hr₀_ne_zero hr₀_ne_top
  let g : α × γ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (t * MeasureTheory.llr μ ν p))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((MeasureTheory.measurable_llr μ ν).const_mul t).exp
  have hae_step_lintegral :
      ∀ᵐ a ∂P,
        (∫⁻ y, q (a, y) * g (a, y) ∂(η a)) ≤
          ENNReal.ofReal (Real.exp (t * MeasureTheory.llr P Q a) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2)) := by
    filter_upwards [hPQ.ae_toReal_rnDeriv_mem_Icc, hae_q_bounds, hae_lintegral_q] with
      a ha_pos ha_bnds ha_one
    have _ := hηp a
    have hr₀_pos : 0 < (r₀ a).toReal := (Real.exp_pos _).trans_le ha_pos.1
    have hr₀_ne_zero : r₀ a ≠ 0 := by intro h0; simp [h0] at hr₀_pos
    have hr₀_ne_top : r₀ a ≠ ⊤ := by intro ht0; simp [ht0] at hr₀_pos
    let qa : γ → ℝ≥0∞ := fun y ↦ q (a, y)
    have hqa_meas : Measurable qa := hq_meas.comp measurable_prodMk_left
    let κ' : Measure γ := (η a).withDensity qa
    have hκ'_prob : IsProbabilityMeasure κ' := by
      refine ⟨?_⟩
      rw [withDensity_apply qa MeasurableSet.univ, setLIntegral_univ]
      exact ha_one
    have hκ'_ind : IsApproxIndistinguishable ε 0 κ' (η a) := by
      rw [isApproxIndistinguishable_iff]
      refine ⟨measure_ne_top _ _, measure_ne_top _ _, fun B hB ↦ ?_⟩
      rw [approxIndistinguishableReal_iff]
      have hle1 : κ' B ≤ ENNReal.ofReal (Real.exp ε) * (η a) B := by
        rw [withDensity_apply qa hB]
        have hae_le : ∀ᵐ y ∂(η a), y ∈ B → qa y ≤ ENNReal.ofReal (Real.exp ε) := by
          filter_upwards [ha_bnds] with y hy _
          dsimp [qa, q]
          exact ENNReal.div_le_of_le_mul' (by simpa [mul_comm] using hy.1)
        calc
          ∫⁻ y in B, qa y ∂(η a) ≤ ∫⁻ _ in B, ENNReal.ofReal (Real.exp ε) ∂(η a) :=
            setLIntegral_mono_ae' hB hae_le
          _ = ENNReal.ofReal (Real.exp ε) * (η a) B := by simp
      have hle2 : (η a) B ≤ ENNReal.ofReal (Real.exp ε) * κ' B := by
        rw [withDensity_apply qa hB]
        have hmul_eq :
            ENNReal.ofReal (Real.exp ε) * ∫⁻ y in B, qa y ∂(η a) =
              ∫⁻ y, ENNReal.ofReal (Real.exp ε) * B.indicator qa y ∂(η a) := by
          rw [← lintegral_indicator hB, ← lintegral_const_mul _ (hqa_meas.indicator hB)]
        have hae_le :
            (fun y : γ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ≤ᵐ[η a]
              fun y : γ ↦ ENNReal.ofReal (Real.exp ε) * B.indicator qa y := by
          filter_upwards [ha_bnds] with y hy
          by_cases hyB : y ∈ B
          · simp only [Set.indicator_of_mem hyB, qa, q]
            have hdiv := ENNReal.div_le_div_right hy.2 (r₀ a)
            rw [ENNReal.div_self hr₀_ne_zero hr₀_ne_top, mul_div_assoc] at hdiv
            exact hdiv
          · simp [hyB]
        calc
          (η a) B = ∫⁻ y, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂(η a) := by
            rw [lintegral_indicator hB]
            simp
          _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp ε) * B.indicator qa y ∂(η a) :=
            lintegral_mono_ae hae_le
          _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ y in B, qa y ∂(η a) := hmul_eq.symm
      have hr1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (η a) B)) hle1
      have hr2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top κ' B)) hle2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at hr1 hr2
      exact ⟨by simpa [Measure.real] using hr1, by simpa [Measure.real] using hr2⟩
    have hrn_κ' : κ'.rnDeriv (η a) =ᵐ[κ'] qa :=
      hκ'_ind.absolutelyContinuous (Measure.rnDeriv_withDensity (η a) hqa_meas)
    have hae_llr :
        ∀ᵐ y ∂κ',
          MeasureTheory.llr μ ν (a, y) =
            MeasureTheory.llr P Q a + MeasureTheory.llr κ' (η a) y := by
      filter_upwards [hκ'_ind.ae_toReal_rnDeriv_mem_Icc, hrn_κ'] with y hy_pos hy_rn
      have hkb_pos : 0 < (κ'.rnDeriv (η a) y).toReal := (Real.exp_pos _).trans_le hy_pos.1
      have hr_eq : r (a, y) = r₀ a * κ'.rnDeriv (η a) y := by
        rw [hy_rn]
        dsimp [qa, q]
        exact (ENNReal.mul_div_cancel hr₀_ne_zero hr₀_ne_top).symm
      dsimp [MeasureTheory.llr]
      change Real.log (r (a, y)).toReal =
        Real.log (r₀ a).toReal + Real.log (κ'.rnDeriv (η a) y).toReal
      rw [hr_eq, ENNReal.toReal_mul, Real.log_mul hr₀_pos.ne' hkb_pos.ne']
    have hint_κ' :
        ∫ y, Real.exp (t * MeasureTheory.llr μ ν (a, y)) ∂κ' ≤
          Real.exp (t * MeasureTheory.llr P Q a) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2) := by
      have hae_exp :
          (fun y ↦ Real.exp (t * MeasureTheory.llr μ ν (a, y))) =ᵐ[κ']
            fun y ↦ Real.exp (t * MeasureTheory.llr P Q a) *
              Real.exp (t * MeasureTheory.llr κ' (η a) y) := by
        filter_upwards [hae_llr] with y hy
        rw [hy, mul_add, Real.exp_add]
      rw [integral_congr_ae hae_exp, integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (IsApproxIndistinguishable.integral_exp_mul_llr_le hκ'_ind ht) (Real.exp_pos _).le
    have hint_κ'_int :
        Integrable (fun y ↦ Real.exp (t * MeasureTheory.llr μ ν (a, y))) κ' := by
      have hint_base := integrable_exp_mul_llr_of_pure hκ'_ind ht
      refine (hint_base.const_mul (Real.exp (t * MeasureTheory.llr P Q a))).congr ?_
      filter_upwards [hae_llr] with y hy
      rw [hy, mul_add, Real.exp_add]
    calc
      ∫⁻ y, q (a, y) * g (a, y) ∂(η a)
        = ∫⁻ y, g (a, y) ∂κ' := by
            dsimp [κ', qa]
            exact (lintegral_withDensity_eq_lintegral_mul (η a) hqa_meas
              (hg_meas.comp measurable_prodMk_left)).symm
      _ = ENNReal.ofReal (∫ y, Real.exp (t * MeasureTheory.llr μ ν (a, y)) ∂κ') :=
            (ofReal_integral_eq_lintegral_ofReal hint_κ'_int
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal (Real.exp (t * MeasureTheory.llr P Q a) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2)) :=
            ENNReal.ofReal_le_ofReal hint_κ'
  have hlintegral_bound :
      ENNReal.ofReal (∫ p, Real.exp (t * MeasureTheory.llr μ ν p) ∂μ) ≤
        ENNReal.ofReal ((∫ a, Real.exp (t * MeasureTheory.llr P Q a) ∂P) *
          Real.exp (t * (t + 1) * ε ^ 2 / 2)) := by
    have hq_uncurry : Measurable (Function.uncurry fun a y ↦ q (a, y) * g (a, y)) :=
      hq_meas.mul hg_meas
    have hkern : Measurable (fun a : α ↦ ∫⁻ y, q (a, y) * g (a, y) ∂(η a)) :=
      hq_uncurry.lintegral_kernel_prod_right (κ := H)
    calc
      ENNReal.ofReal (∫ p, Real.exp (t * MeasureTheory.llr μ ν p) ∂μ)
        = ∫⁻ p, g p ∂μ :=
            ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_llr_of_pure hμν_ind ht)
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ = ∫⁻ p, r p * g p ∂ν := by
            conv_lhs => rw [← hwd_μ]
            exact lintegral_withDensity_eq_lintegral_mul ν hr_meas hg_meas
      _ = ∫⁻ a, ∫⁻ z, r z * g z ∂((η a).map (Prod.mk a)) ∂Q :=
            Measure.lintegral_bind hm_η.aemeasurable (hr_meas.mul hg_meas).aemeasurable
      _ = ∫⁻ a, ∫⁻ y, r (a, y) * g (a, y) ∂(η a) ∂Q := by
            refine lintegral_congr fun a ↦ ?_
            have _ := hηp a
            exact lintegral_map (hr_meas.mul hg_meas) measurable_prodMk_left
      _ = ∫⁻ a, r₀ a * (∫⁻ y, q (a, y) * g (a, y) ∂(η a)) ∂Q := by
            refine lintegral_congr_ae ?_
            filter_upwards [hPQ.symm.absolutelyContinuous hPQ.ae_toReal_rnDeriv_mem_Icc] with
              a ha
            have hr₀_pos : 0 < (r₀ a).toReal := (Real.exp_pos _).trans_le ha.1
            have hr₀_ne_zero : r₀ a ≠ 0 := by intro h0; simp [h0] at hr₀_pos
            have hr₀_ne_top : r₀ a ≠ ⊤ := by intro ht0; simp [ht0] at hr₀_pos
            have hm_qg : Measurable (fun y : γ ↦ q (a, y) * g (a, y)) :=
              (hq_meas.mul hg_meas).comp measurable_prodMk_left
            rw [← lintegral_const_mul _ hm_qg]
            refine lintegral_congr fun y ↦ ?_
            dsimp [q]
            rw [← mul_assoc, ENNReal.mul_div_cancel hr₀_ne_zero hr₀_ne_top]
      _ = ∫⁻ a, ∫⁻ y, q (a, y) * g (a, y) ∂(η a) ∂(Q.withDensity r₀) := by
            simpa [Pi.mul_apply] using
              (lintegral_withDensity_eq_lintegral_mul Q hr₀_meas hkern).symm
      _ = ∫⁻ a, ∫⁻ y, q (a, y) * g (a, y) ∂(η a) ∂P := by
            rw [Measure.withDensity_rnDeriv_eq P Q hPQ.absolutelyContinuous]
      _ ≤ ∫⁻ a, ENNReal.ofReal (Real.exp (t * MeasureTheory.llr P Q a) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2)) ∂P :=
            lintegral_mono_ae hae_step_lintegral
      _ = ENNReal.ofReal (∫ a, Real.exp (t * MeasureTheory.llr P Q a) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrable_exp_mul_llr_of_pure hPQ ht).mul_const _)
              (Filter.Eventually.of_forall fun _ ↦
                mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal ((∫ a, Real.exp (t * MeasureTheory.llr P Q a) ∂P) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2)) := by
            rw [integral_mul_const]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le)).mp
    hlintegral_bound

end Helpers

section MainTheorems

/-- **Inductive MGF Bound for Adaptive Pure-`ε` Composition**:
for any `k`-step adaptive sequence of measurable probability kernels `K_0, ..., K_{k-1}`, each
satisfying pure `ε`-differential privacy (`ε ≥ 0`) conditioned on the realized history, and any
`t ≥ 0`, the moment-generating function of the joint log-likelihood ratio on adjacent datasets
`D, D'` satisfies `∫ y, exp(t * llr P_k Q_k y) ∂P_k ≤ exp(k * t * (t + 1) * ε² / 2)`. -/
theorem integral_exp_mul_llr_composeAdaptiveK_le
    {Z Y : Type*} [MeasurableSpace Y] {n : ℕ} (k : ℕ)
    (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    {ε t : ℝ}
    (hKm : ∀ j < k, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (hDP : ∀ j < k, ∀ prev, IsPureDPMechanism (fun D ↦ K j D prev) ε)
    (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (D D' : Fin n → Z) (hAdj : AdjacentDatasets D D') :
    ∫ y, Real.exp (t * MeasureTheory.llr (composeAdaptiveK k K D)
      (composeAdaptiveK k K D') y) ∂(composeAdaptiveK k K D) ≤
      Real.exp ((k : ℝ) * (t * (t + 1) * ε ^ 2 / 2)) := by
  induction k with
  | zero =>
    have _ : IsProbabilityMeasure (composeAdaptiveK 0 K D) :=
      isProbabilityMeasure_composeAdaptiveK 0 K hKm hProb D
    have hae :
        (fun y ↦ Real.exp (t * MeasureTheory.llr (composeAdaptiveK 0 K D)
          (composeAdaptiveK 0 K D') y)) =ᵐ[composeAdaptiveK 0 K D] fun _ ↦ (1 : ℝ) := by
      have h0 : composeAdaptiveK 0 K D = composeAdaptiveK 0 K D' := rfl
      rw [← h0]
      filter_upwards [(composeAdaptiveK 0 K D).rnDeriv_self] with y hy
      simp [MeasureTheory.llr_def, hy]
    rw [integral_congr_ae hae]
    simp
  | succ k ih =>
    have hKm_k : ∀ j < k, ∀ D₀, Measurable (K j D₀) :=
      fun j hj ↦ hKm j (Nat.lt_succ_of_lt hj)
    have hProb_k : ∀ j < k, ∀ D₀ prev, IsProbabilityMeasure (K j D₀ prev) :=
      fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj)
    have hDP_k : ∀ j < k, ∀ prev, IsPureDPMechanism (fun D₀ ↦ K j D₀ prev) ε :=
      fun j hj ↦ hDP j (Nat.lt_succ_of_lt hj)
    let P := composeAdaptiveK k K D
    let Q := composeAdaptiveK k K D'
    let κ := K k D
    let η := K k D'
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_composeAdaptiveK k K hKm_k hProb_k D
    have _ : IsProbabilityMeasure Q := isProbabilityMeasure_composeAdaptiveK k K hKm_k hProb_k D'
    have hPQ_ind : IsApproxIndistinguishable ((k : ℝ) * ε) 0 P Q :=
      ((isDifferentiallyPrivate_iff _ _ _).mp
        ((isPureDPMechanism_iff _ _).mp
          (composeAdaptiveK_isPureDP k K hKm_k hProb_k hDP_k))) D D' hAdj
    have hκm : Measurable κ := hKm k (Nat.lt_succ_self k) D
    have hηm : Measurable η := hKm k (Nat.lt_succ_self k) D'
    have hκp : ∀ prev, IsProbabilityMeasure (κ prev) := hProb k (Nat.lt_succ_self k) D
    have hηp : ∀ prev, IsProbabilityMeasure (η prev) := hProb k (Nat.lt_succ_self k) D'
    have hκη_ind : ∀ prev, IsApproxIndistinguishable ε 0 (κ prev) (η prev) :=
      fun prev ↦
        ((isDifferentiallyPrivate_iff _ _ _).mp
          ((isPureDPMechanism_iff _ _).mp (hDP k (Nat.lt_succ_self k) prev))) D D' hAdj
    let μ := P.bind fun prev ↦ (κ prev).map (Prod.mk prev)
    let ν := Q.bind fun prev ↦ (η prev).map (Prod.mk prev)
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_bind_map_prodMk P hκm hκp
    have _ : IsProbabilityMeasure ν := isProbabilityMeasure_bind_map_prodMk Q hηm hηp
    let e := snocMeasurableEquiv Y k
    have hP1 : composeAdaptiveK (k + 1) K D = μ.map e :=
      (composeAdaptiveOrders_succ (fun _ ↦ Y) k K D).trans (bind_map_snoc_eq P hκm hκp)
    have hQ1 : composeAdaptiveK (k + 1) K D' = ν.map e :=
      (composeAdaptiveOrders_succ (fun _ ↦ Y) k K D').trans (bind_map_snoc_eq Q hηm hηp)
    have hμν_ind : IsApproxIndistinguishable ((k : ℝ) * ε + ε) 0 μ ν := by
      have hb := IsApproxIndistinguishable.bindProd_of_isProbabilityMeasure
        hκm.aemeasurable hηm.aemeasurable hκp hηp hPQ_ind hκη_ind
      simpa using hb
    have hμν : μ ≪ ν := hμν_ind.absolutelyContinuous
    have hmap_rn : ∀ᵐ p ∂μ,
        (μ.map e).rnDeriv (ν.map e) (e p) = μ.rnDeriv ν p :=
      hμν (e.measurableEmbedding.rnDeriv_map μ ν)
    have hae_exp :
        (fun p ↦ Real.exp (t * MeasureTheory.llr (μ.map e) (ν.map e) (e p))) =ᵐ[μ]
          fun p ↦ Real.exp (t * MeasureTheory.llr μ ν p) := by
      filter_upwards [hmap_rn] with p hp
      dsimp [MeasureTheory.llr]
      rw [hp]
    have hstep :=
      bind_prod_integral_exp_mul_llr_le hκm hηm hκp hηp
        (mul_nonneg (Nat.cast_nonneg k) hε) hε ht hPQ_ind hκη_ind
    have ih' := ih hKm_k hProb_k hDP_k
    have hbind :
        (∫ p, Real.exp (t * MeasureTheory.llr P Q p) ∂P) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2) ≤
          Real.exp ((k : ℝ) * (t * (t + 1) * ε ^ 2 / 2)) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right ih' (Real.exp_pos _).le
    rw [hP1, hQ1,
      integral_map e.measurable.aemeasurable
        ((MeasureTheory.measurable_llr (μ.map e) (ν.map e)).const_mul t).exp.aestronglyMeasurable,
      integral_congr_ae hae_exp]
    calc
      ∫ p, Real.exp (t * MeasureTheory.llr μ ν p) ∂μ
        ≤ (∫ p, Real.exp (t * MeasureTheory.llr P Q p) ∂P) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2) := hstep
      _ ≤ Real.exp ((k : ℝ) * (t * (t + 1) * ε ^ 2 / 2)) *
            Real.exp (t * (t + 1) * ε ^ 2 / 2) := hbind
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * (t * (t + 1) * ε ^ 2 / 2)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

private lemma adaptive_pureDP_advanced_composition_one_side
    {Z Y : Type*} [MeasurableSpace Y] {n : ℕ} (k : ℕ)
    (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    {ε δ' : ℝ}
    (hKm : ∀ j < k, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (hDP : ∀ j < k, ∀ prev, IsPureDPMechanism (fun D ↦ K j D prev) ε)
    (hε : 0 ≤ ε) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    {D D' : Fin n → Z} (hAdj : AdjacentDatasets D D')
    {E : Set (Fin k → Y)} (hE : MeasurableSet E) :
    (composeAdaptiveK k K D).real E ≤
      Real.exp (orderCurateEps (k : ℝ) ε δ') * (composeAdaptiveK k K D').real E + δ' := by
  let P := composeAdaptiveK k K D
  let Q := composeAdaptiveK k K D'
  let ε' := orderCurateEps (k : ℝ) ε δ'
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_composeAdaptiveK k K hKm hProb D
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_composeAdaptiveK k K hKm hProb D'
  have hPQ_ind : IsApproxIndistinguishable ((k : ℝ) * ε) 0 P Q :=
    ((isDifferentiallyPrivate_iff _ _ _).mp
      ((isPureDPMechanism_iff _ _).mp
        (composeAdaptiveK_isPureDP k K hKm hProb hDP))) D D' hAdj
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hε'0 : ε' = 0 := by simp [ε']
    have h0 : IsApproxIndistinguishable 0 0 P Q := by simpa using hPQ_ind
    have hmono := h0.mono (le_refl 0) hδ'0.le
    simpa [ε', hε'0] using (hmono.approxIndistinguishableReal hE).1
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have hε'0 : ε' = 0 := by simp [ε']
      have h0 : IsApproxIndistinguishable 0 0 P Q := by simpa using hPQ_ind
      have hmono := h0.mono (le_refl 0) hδ'0.le
      simpa [ε', hε'0] using (hmono.approxIndistinguishableReal hE).1
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hkε2_pos : 0 < (k : ℝ) * ε ^ 2 := mul_pos hk_pos (sq_pos_of_pos hε_pos)
      have hlog_nonneg : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (one_le_one_div hδ'0 hδ'1)
      let t : ℝ := Real.sqrt (2 * Real.log (1 / δ') / ((k : ℝ) * ε ^ 2))
      have ht : 0 ≤ t := Real.sqrt_nonneg _
      have ht_sq : t ^ 2 = 2 * Real.log (1 / δ') / ((k : ℝ) * ε ^ 2) :=
        Real.sq_sqrt (div_nonneg (by positivity) hkε2_pos.le)
      have hε'_eq : ε' = (1 + t) * ((k : ℝ) * ε ^ 2) := by
        dsimp [ε']
        rw [orderCurateEps_def]
        have hsqrt :
            Real.sqrt (2 * Real.log (1 / δ') * (k : ℝ) * ε ^ 2) = t * ((k : ℝ) * ε ^ 2) := by
          have h1 :
              2 * Real.log (1 / δ') * (k : ℝ) * ε ^ 2 =
                (2 * Real.log (1 / δ') / ((k : ℝ) * ε ^ 2)) * ((k : ℝ) * ε ^ 2) ^ 2 := by
            field_simp [hkε2_pos.ne']
          rw [h1, Real.sqrt_mul (div_nonneg (by positivity) hkε2_pos.le),
            Real.sqrt_sq hkε2_pos.le]
        rw [hsqrt]
        ring
      have hexp_bound :
          Real.exp ((k : ℝ) * (t * (t + 1) * ε ^ 2 / 2) - t * ε') ≤ δ' := by
        have hdiff :
            (k : ℝ) * (t * (t + 1) * ε ^ 2 / 2) - t * ε' ≤ -Real.log (1 / δ') := by
          have hlin :
              (k : ℝ) * (t * (t + 1) * ε ^ 2 / 2) - t * ε' =
                -(t ^ 2 / 2 * ((k : ℝ) * ε ^ 2) + t / 2 * ((k : ℝ) * ε ^ 2)) := by
            rw [hε'_eq]
            ring
          have hhalf : t ^ 2 / 2 * ((k : ℝ) * ε ^ 2) = Real.log (1 / δ') := by
            rw [ht_sq]
            field_simp [hkε2_pos.ne']
          have hnonneg : 0 ≤ t / 2 * ((k : ℝ) * ε ^ 2) := by positivity
          linarith
        calc
          Real.exp ((k : ℝ) * (t * (t + 1) * ε ^ 2 / 2) - t * ε')
            ≤ Real.exp (-Real.log (1 / δ')) := Real.exp_le_exp.mpr hdiff
          _ = δ' := by
              rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ'0]
      let B : Set (Fin k → Y) := {y | Real.exp ε' < (P.rnDeriv Q y).toReal}
      have hB : MeasurableSet B :=
        measurableSet_lt measurable_const (Measure.measurable_rnDeriv P Q).ennreal_toReal
      have hpart1 : P.real (E \ B) ≤ Real.exp ε' * Q.real E := by
        have hP_eq : P (E \ B) = ∫⁻ y in E \ B, P.rnDeriv Q y ∂Q := by
          conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q hPQ_ind.absolutelyContinuous]
          exact withDensity_apply _ (hE.diff hB)
        have hae_le :
            ∀ᵐ y ∂Q, y ∈ E \ B → P.rnDeriv Q y ≤ ENNReal.ofReal (Real.exp ε') := by
          filter_upwards [Measure.rnDeriv_ne_top P Q] with y htop hy
          have hle_real : (P.rnDeriv Q y).toReal ≤ Real.exp ε' := not_lt.mp hy.2
          rw [← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal hle_real
        have hle_enn : P (E \ B) ≤ ENNReal.ofReal (Real.exp ε') * Q E := by
          calc
            P (E \ B) = ∫⁻ y in E \ B, P.rnDeriv Q y ∂Q := hP_eq
            _ ≤ ∫⁻ _ in E \ B, ENNReal.ofReal (Real.exp ε') ∂Q :=
                setLIntegral_mono_ae' (hE.diff hB) hae_le
            _ = ENNReal.ofReal (Real.exp ε') * Q (E \ B) := by simp
            _ ≤ ENNReal.ofReal (Real.exp ε') * Q E :=
                mul_le_mul_right (measure_mono Set.sdiff_subset) _
        have htoReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E)) hle_enn
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε').le] at htoReal
      have hpart2 : P.real (E ∩ B) ≤ δ' := by
        have hsub : B ⊆ {y | Real.exp (t * ε') ≤ Real.exp (t * MeasureTheory.llr P Q y)} := by
          intro y hy
          have hlog : ε' < MeasureTheory.llr P Q y := by
            dsimp [MeasureTheory.llr]
            simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos ε') hy
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog.le ht)
        have hmarkov :=
          MeasureTheory.mul_meas_ge_le_integral_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (integrable_exp_mul_llr_of_pure hPQ_ind ht)
            (Real.exp (t * ε'))
        have hmgf := integral_exp_mul_llr_composeAdaptiveK_le k K hKm hProb hDP hε ht D D' hAdj
        have hPB : P.real B ≤ δ' := by
          calc
            P.real B ≤ P.real {y | Real.exp (t * ε') ≤ Real.exp (t * MeasureTheory.llr P Q y)} :=
              measureReal_mono hsub
            _ = Real.exp (-(t * ε')) *
                  (Real.exp (t * ε') *
                    P.real {y | Real.exp (t * ε') ≤ Real.exp (t * MeasureTheory.llr P Q y)}) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            _ ≤ Real.exp (-(t * ε')) *
                  ∫ y, Real.exp (t * MeasureTheory.llr P Q y) ∂P :=
              mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
            _ ≤ Real.exp (-(t * ε')) *
                  Real.exp ((k : ℝ) * (t * (t + 1) * ε ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
            _ = Real.exp ((k : ℝ) * (t * (t + 1) * ε ^ 2 / 2) - t * ε') := by
              rw [← Real.exp_add]
              congr 1
              ring
            _ ≤ δ' := hexp_bound
        exact (measureReal_mono Set.inter_subset_right).trans hPB
      have hunion : P.real E = P.real (E \ B) + P.real (E ∩ B) := by
        rw [← measureReal_union Set.disjoint_sdiff_inter (hE.inter hB), Set.sdiff_union_inter]
      linarith

/-- **Adaptive Advanced Composition Theorem for Pure Differential Privacy**
(Dwork–Rothblum–Vadhan 2010; Dwork–Roth 2014, Theorem 3.20; Bhattacharjee and Tandon 2024,
Section 3.1): if `k` adaptive mechanisms `K_0, ..., K_{k-1}` each satisfy pure `ε`-differential
privacy (`ε ≥ 0`) conditioned on the realized history, then for every `0 < δ' ≤ 1`, their `k`-fold
sequential adaptive composition `composeAdaptiveK k K` satisfies
`(k * ε² + √(2 * log(1 / δ') * k * ε²), δ')`-differential privacy. -/
theorem adaptive_pureDP_advanced_composition
    {Z Y : Type*} [MeasurableSpace Y] {n : ℕ} (k : ℕ)
    (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    {ε δ' : ℝ}
    (hKm : ∀ j < k, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (hDP : ∀ j < k, ∀ prev, IsPureDPMechanism (fun D ↦ K j D prev) ε)
    (hε : 0 ≤ ε) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    IsApproxDPMechanism (composeAdaptiveK k K) (orderCurateEps (k : ℝ) ε δ') δ' := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hAdj
  have _ : IsProbabilityMeasure (composeAdaptiveK k K D) :=
    isProbabilityMeasure_composeAdaptiveK k K hKm hProb D
  have _ : IsProbabilityMeasure (composeAdaptiveK k K D') :=
    isProbabilityMeasure_composeAdaptiveK k K hKm hProb D'
  rw [isApproxIndistinguishable_iff]
  refine ⟨measure_ne_top _ _, measure_ne_top _ _, fun E hE ↦ ?_⟩
  exact ⟨adaptive_pureDP_advanced_composition_one_side k K hKm hProb hDP hε hδ'0 hδ'1 hAdj hE,
    adaptive_pureDP_advanced_composition_one_side k K hKm hProb hDP hε hδ'0 hδ'1 hAdj.symm hE⟩

end MainTheorems

end

end Papers.arxiv_2409_19060
