module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17538.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_17538.TechnicalLemmas
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# OLS and NCE Spectral Representation Learning

Formalizes OLS and NCE representation learning objectives, optimality identities, and PAC
representation learning error bounds from `arXiv:2410.17538v1` under standard Lean axioms.

## Source correspondence & errata
* `sections/03-algorithm.tex` (§3.2) and `sections/A3-RepLearn.tex`.
* `sections/A3-RepLearn.tex` (ll. 60–64, 82, 224): $f \le B_P \sqrt{C_{\mathrm{cov}}}$,
  $d^{\pi_b}/P^\pi \le B_d C_P$, and $\hat{P}^\pi/d^{\pi_b} \le C_d$ require explicit upper bounds
  ($d^{\pi_b} \le B_d$ and $\hat{P}^\pi \le B_P$ on probability spaces, or $\le 1$ on super-unit
  reference measures; automatic on discrete `Measure.count`).
* `sections/A3-RepLearn.tex` (ll. 31, 55–73): Eq. (21) (`eq:OLS_objective`) samples from
  $d^{\pi_b}\times d^{\pi_b}$ and $d^{\pi_b}\otimes P^\pi$ rather than the unweighted reference
  measure (`ols_contrastive_learning_error` vs. `ols_learning_error_regression`).
* `sections/A3-RepLearn.tex` (l. 80): $\int Q^\pi(s',a',s',a')$ is a slip for
  $\int Q^\pi(s',a',s,a) = 1$.
-/

public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace
namespace Papers.arxiv_2410_17538

private lemma isProbDensity_le_one_of_count_prod {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] {p : S × A → ℝ}
    (hp : IsProbDensity (Measure.count.prod Measure.count) p) (sa : S × A) : p sa ≤ 1 := by
  have hm : MeasurableSet ({sa} : Set (S × A)) := measurableSet_singleton sa
  have h1 : (Measure.count.prod (Measure.count : Measure A)) {sa} = 1 := by
    rw [show ({sa} : Set (S × A)) = {sa.1} ×ˢ {sa.2} by ext ⟨_, _⟩; simp, Measure.prod_prod,
      Measure.count_singleton, Measure.count_singleton, mul_one]
  have hle := integral_mono ((integrable_indicator_iff hm).mpr <| integrableOn_const (C := p sa)
    (hs := by rw [h1]; exact ENNReal.one_ne_top)) hp.integrable fun x ↦ by
      by_cases hx : x = sa <;> simp [hx, hp.nonneg x]
  rwa [integral_indicator_const (p sa) hm, Measure.real, h1, ENNReal.toReal_one, one_smul,
    hp.integral_eq_one] at hle
private lemma isProbDensity_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) : IsProbDensity μ f :=
  ⟨hm, hnn, ENNReal.ofReal_eq_one.mp <| (ofReal_integral_eq_lintegral_ofReal
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr
      (hlint ▸ ENNReal.one_lt_top)⟩ (ae_of_all _ hnn)).trans hlint⟩
private lemma isFiniteMeasure_of_hasOLSRegularity {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] {ν : Measure (S × A)} {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ}
    {CP Ccov : ℝ} (hd : IsProbDensity ν dPib) (hOLS : HasOLSRegularity Ppi dPib CP Ccov) :
    IsFiniteMeasure ν := by
  obtain ⟨sa₀⟩ := hd.nonempty
  have hle : ENNReal.ofReal (dPib sa₀ / Ccov) * ν Set.univ ≤ 1 := by
    rw [← hd.lintegral_ofReal_eq_one, ← lintegral_const (ENNReal.ofReal (dPib sa₀ / Ccov))]
    exact lintegral_mono fun sa ↦ ENNReal.ofReal_le_ofReal <| (div_le_iff₀ hOLS.2.1).mpr <| by
      linarith [(div_le_iff₀ (hOLS.2.2.2.1 sa)).mp (hOLS.2.2.2.2 sa₀ sa)]
  refine ⟨lt_of_not_ge fun htop ↦ (not_le_of_gt ENNReal.one_lt_top) ?_⟩
  rwa [top_le_iff.mp htop, ENNReal.mul_top
    (ENNReal.ofReal_pos.mpr (div_pos (hOLS.2.2.2.1 sa₀) hOLS.2.1)).ne'] at hle
private lemma jointDensity_isProbDensity {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {p : α → ℝ} {q : α → α → ℝ} (hp : IsProbDensity ν p)
    (hq_m : Measurable (Function.uncurry q)) (hq : ∀ x, IsProbDensity ν (q x)) :
    IsProbDensity (ν.prod ν) (fun xy ↦ p xy.1 * q xy.1 xy.2) := by
  have hm := (hp.measurable.comp measurable_fst).mul hq_m
  refine isProbDensity_of_lintegral hm (fun _ ↦ mul_nonneg (hp.nonneg _) ((hq _).nonneg _)) ?_
  rw [lintegral_prod (fun xy ↦ ENNReal.ofReal (p xy.1 * q xy.1 xy.2))
    hm.ennreal_ofReal.aemeasurable]
  simp_rw [fun x ↦ show ∫⁻ y, ENNReal.ofReal (p x * q x y) ∂ν = ENNReal.ofReal (p x) from (by
    simp_rw [ENNReal.ofReal_mul (hp.nonneg x)]
    rw [lintegral_const_mul _ (hq x).measurable.ennreal_ofReal, (hq x).lintegral_ofReal_eq_one,
      mul_one])]
  exact hp.lintegral_ofReal_eq_one
private lemma measurable_uncurry_inner {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {d : ℕ} {rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)} (h1 : Measurable rep.1)
    (h2 : Measurable rep.2) : Measurable (fun p : (S × A) × (S × A) ↦ ⟪rep.1 p.1, rep.2 p.2⟫_ℝ) :=
  continuous_inner.measurable.comp ((h1.comp measurable_fst).prodMk (h2.comp measurable_snd))
private lemma log_card_image_div_le {α β : Type*} [DecidableEq β] {F : Finset α}
    (toFun : α → β) {x : α} (hx : x ∈ F) {δ : ℝ} (hδ : 0 < δ) :
    Real.log (((F.image toFun).card : ℝ) / δ) ≤ Real.log ((F.card : ℝ) / δ) :=
  Real.log_le_log (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _
    hx⟩)) hδ) (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_image_le) hδ.le)
private lemma hoeffding_pair_bad_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {pairs : Fin N → Ω → α}
    (hp_m : ∀ i, Measurable (pairs i)) (hp_indep : iIndepFun pairs P) {g : α → ℝ}
    (hg_m : Measurable g) {B : ℝ} (hB0 : 0 ≤ B) (hg_Icc : ∀ x, g x ∈ Set.Icc 0 B) {μVal : ℝ}
    (hmean : ∀ i, P[fun ω ↦ g (pairs i ω)] = μVal) {δ' : ℝ} (hδ' : 0 < δ') :
    let s := {ω | B * Real.sqrt (Real.log (2 / δ') / (2 * (N : ℝ))) <
      |((N : ℝ)⁻¹ * ∑ i : Fin N, g (pairs i ω)) - μVal|}
    MeasurableSet s ∧ P.real s ≤ δ' := by
  intro s
  have hm : MeasurableSet s := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦ hg_m.comp (hp_m i)).const_mul _).sub
      measurable_const))
  have hc := hoeffding_concentration hN (hp_indep.comp (fun _ ↦ g) fun _ ↦ hg_m) (fun i ↦
    (hg_m.comp (hp_m i)).aemeasurable) hB0 (fun i ↦ Eventually.of_forall fun ω ↦
    hg_Icc (pairs i ω)) hmean hδ'
  simp only [sub_zero, Function.comp_apply] at hc
  have h1 := (measureReal_add_measureReal_compl₀ (μ := P) hm.nullMeasurableSet).trans probReal_univ
  rw [show sᶜ = {ω | |((N : ℝ)⁻¹ * ∑ i : Fin N, g (pairs i ω)) - μVal| ≤
    B * Real.sqrt (Real.log (2 / δ') / (2 * (N : ℝ)))} by ext ω; simp [s, not_lt]] at h1
  exact ⟨hm, by linarith⟩
private lemma integral_prod_densityMeasure {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {p : α → ℝ} (hp : IsProbDensity ν p) {g : α × α → ℝ} (hm : Measurable g)
    {B : ℝ} (hb : ∀ z, |g z| ≤ B) : ∫ z, g z ∂((densityMeasure ν p).prod (densityMeasure ν p))
      = ∫ z, g z * (p z.1 * p z.2) ∂(ν.prod ν) := by
  have := hp.isProbabilityMeasure
  rw [integral_prod g (Integrable.of_bound (μ := (densityMeasure ν p).prod (densityMeasure ν p))
    hm.aestronglyMeasurable B (Eventually.of_forall fun z ↦ by
      simpa [Real.norm_eq_abs] using hb z)), integral_prod _ (((hp.prod hp).integrable_mul_of_bdd
      hm hb).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)),
    integral_densityMeasure hp.measurable hp.nonneg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [integral_densityMeasure hp.measurable hp.nonneg, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring))
private lemma inner_nonneg_of_prob {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    {ν : Measure (S × A)} {dPib : S × A → ℝ} {rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hd : ∀ sa, 0 < dPib sa) (hprob : ∀ sa, IsProbDensity ν (candidateSATransition dPib rep sa))
    (sa sa' : S × A) : 0 ≤ ⟪rep.1 sa, rep.2 sa'⟫_ℝ := nonneg_of_mul_nonneg_right
  (by simpa only [candidateSATransition_apply] using (hprob sa).nonneg sa') (hd sa')
private lemma l1_diff_prob_le_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hp_nn : ∀ x, 0 ≤ p x)
    (hq_nn : ∀ x, 0 ≤ q x) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1) :
    ∫ x, |p x - q x| ∂μ ≤ 2 := by
  have hadd : Integrable (fun x ↦ p x + q x) μ := hp_int.add hq_int
  exact (integral_mono (hp_int.sub hq_int).abs hadd fun x ↦ (abs_sub _ _).trans
    (by rw [abs_of_nonneg (hp_nn x), abs_of_nonneg (hq_nn x)])).trans_eq
    (by rw [integral_add hp_int hq_int, hp1, hq1]; norm_num)
private lemma sq_diff_meas_bdd_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g₁ g₂ : α → ℝ} {B : ℝ} (hm₁ : Measurable g₁) (hm₂ : Measurable g₂)
    (hb₁ : ∀ p, g₁ p ∈ Set.Icc 0 B) (hb₂ : ∀ p, g₂ p ∈ Set.Icc 0 B) :
    Measurable (fun p ↦ (g₁ p - g₂ p) ^ 2) ∧ (∀ p, |(g₁ p - g₂ p) ^ 2| ≤ B ^ 2) ∧
      Integrable (fun p ↦ (g₁ p - g₂ p) ^ 2) μ := by
  have hm := (hm₁.sub hm₂).pow_const 2
  have hbd : ∀ p, |(g₁ p - g₂ p) ^ 2| ≤ B ^ 2 := fun p ↦ (abs_of_nonneg (sq_nonneg _)).trans_le <|
    (sq_abs _).symm.trans_le (sq_le_sq'
      (by linarith [abs_nonneg (g₁ p - g₂ p), (hb₁ p).1, (hb₁ p).2])
      (abs_le.mpr ⟨by linarith [(hb₁ p).1, (hb₂ p).2], by linarith [(hb₁ p).2, (hb₂ p).1]⟩))
  exact ⟨hm, hbd, Integrable.of_mem_Icc 0 (B ^ 2) hm.aemeasurable (Eventually.of_forall fun p ↦
    ⟨sq_nonneg _, (abs_of_nonneg (sq_nonneg _)).symm.trans_le (hbd p)⟩)⟩

/-! ### Ordinary Least Squares (OLS) Representation Learning -/
section OLS
variable {S A : Type*} {d : ℕ}

/-- Rescaled OLS target
$\sqrt{d^{\pi_b}(sa) d^{\pi_b}(sa')} \langle \phi(sa), \mu^\pi(sa') \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def olsRepFunction (dPib : S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (sa sa' : S × A) : ℝ :=
  Real.sqrt (dPib sa * dPib sa') * ⟪rep.1 sa, rep.2 sa'⟫_ℝ
lemma olsRepFunction_def (dPib : S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : olsRepFunction dPib rep =
    fun sa sa' ↦ Real.sqrt (dPib sa * dPib sa') * ⟪rep.1 sa, rep.2 sa'⟫_ℝ := by rfl
@[simp] lemma olsRepFunction_apply (dPib : S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (sa sa' : S × A) :
    olsRepFunction dPib rep sa sa' =
      Real.sqrt (dPib sa * dPib sa') * ⟪rep.1 sa, rep.2 sa'⟫_ℝ := by rfl
private lemma measurable_olsRepFunction [MeasurableSpace S] [MeasurableSpace A] {dPib : S × A → ℝ}
    {rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hd : Measurable dPib)
    (h1 : Measurable rep.1) (h2 : Measurable rep.2) :
    Measurable (Function.uncurry (olsRepFunction dPib rep)) :=
  (Real.continuous_sqrt.measurable.comp ((hd.comp measurable_fst).mul
    (hd.comp measurable_snd))).mul (measurable_uncurry_inner h1 h2)
private lemma olsRepFunction_eq_sqrt_div_mul_candidate {dPib : S × A → ℝ}
    {rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)} {sa sa' : S × A} (h0 : 0 ≤ dPib sa)
    (hpos : 0 < dPib sa') : olsRepFunction dPib rep sa sa' =
    Real.sqrt (dPib sa / dPib sa') * candidateSATransition dPib rep sa sa' := by
  rw [olsRepFunction_apply, candidateSATransition_apply, show Real.sqrt (dPib sa * dPib sa') =
    Real.sqrt (dPib sa / dPib sa') * dPib sa' by rw [show dPib sa * dPib sa' = (dPib sa /
      dPib sa') * dPib sa' ^ 2 by field_simp [hpos.ne'], Real.sqrt_mul (div_nonneg h0 hpos.le),
      Real.sqrt_sq hpos.le]]; ring

/-- Population OLS squared-error risk. -/
@[nolint defsWithUnderscore]
noncomputable def olsPopulationRisk [MeasurableSpace S] [MeasurableSpace A] (νS : Measure S)
    (νA : Measure A) (dPib : S × A → ℝ) (Ppi : S × A → S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : ℝ :=
  ∫ p, (dPib p.1 * Ppi p.1 p.2 / Real.sqrt (dPib p.1 * dPib p.2) -
    olsRepFunction dPib rep p.1 p.2) ^ 2 ∂((νS.prod νA).prod (νS.prod νA))
lemma olsPopulationRisk_def [MeasurableSpace S] [MeasurableSpace A] (νS : Measure S)
    (νA : Measure A) (dPib : S × A → ℝ) (Ppi : S × A → S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : olsPopulationRisk νS νA dPib Ppi rep =
    ∫ p, (dPib p.1 * Ppi p.1 p.2 / Real.sqrt (dPib p.1 * dPib p.2) -
      olsRepFunction dPib rep p.1 p.2) ^ 2 ∂((νS.prod νA).prod (νS.prod νA)) := by rfl

/-- Population contrastive OLS objective. -/
@[nolint defsWithUnderscore]
noncomputable def olsPopulationContrastive [MeasurableSpace S] [MeasurableSpace A] (νS : Measure S)
    (νA : Measure A) (dPib : S × A → ℝ) (Ppi : S × A → S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : ℝ :=
  ∫ p, ⟪rep.1 p.1, rep.2 p.2⟫_ℝ ^ 2 * (dPib p.1 * dPib p.2) ∂((νS.prod νA).prod (νS.prod νA)) -
    2 * ∫ p, ⟪rep.1 p.1, rep.2 p.2⟫_ℝ * (dPib p.1 * Ppi p.1 p.2) ∂((νS.prod νA).prod (νS.prod νA))
lemma olsPopulationContrastive_def [MeasurableSpace S] [MeasurableSpace A] (νS : Measure S)
    (νA : Measure A) (dPib : S × A → ℝ) (Ppi : S × A → S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) :
    olsPopulationContrastive νS νA dPib Ppi rep =
      ∫ p, ⟪rep.1 p.1, rep.2 p.2⟫_ℝ ^ 2 * (dPib p.1 * dPib p.2) ∂((νS.prod νA).prod (νS.prod νA)) -
        2 * ∫ p, ⟪rep.1 p.1, rep.2 p.2⟫_ℝ * (dPib p.1 * Ppi p.1 p.2)
          ∂((νS.prod νA).prod (νS.prod νA)) := by rfl

/-- Empirical contrastive OLS objective over `N` positive and `N` negative pairs. -/
@[nolint defsWithUnderscore]
noncomputable def olsEmpiricalContrastive (N : ℕ) (posPairs negPairs : Fin N → (S × A) × (S × A))
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪rep.1 (negPairs i).1, rep.2 (negPairs i).2⟫_ℝ ^ 2 -
    2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ⟪rep.1 (posPairs i).1, rep.2 (posPairs i).2⟫_ℝ)
lemma olsEmpiricalContrastive_def (N : ℕ) (posPairs negPairs : Fin N → (S × A) × (S × A))
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) :
    olsEmpiricalContrastive N posPairs negPairs rep =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪rep.1 (negPairs i).1, rep.2 (negPairs i).2⟫_ℝ ^ 2 -
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ⟪rep.1 (posPairs i).1, rep.2 (posPairs i).2⟫_ℝ) := by rfl

/-- **Algebraic equivalence of OLS objectives** up to a representation-independent constant. -/
theorem olsPopulationContrastive_eq_olsPopulationRisk_sub [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} {νA : Measure A} {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ}
    {rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hdPib_pos : ∀ sa, 0 < dPib sa)
    (h_int_const : Integrable (fun p : (S × A) × (S × A) ↦ (dPib p.1 * Ppi p.1 p.2) ^ 2 /
      (dPib p.1 * dPib p.2)) ((νS.prod νA).prod (νS.prod νA)))
    (h_int_sq : Integrable (fun p : (S × A) × (S × A) ↦ ⟪rep.1 p.1, rep.2 p.2⟫_ℝ ^ 2 *
      (dPib p.1 * dPib p.2)) ((νS.prod νA).prod (νS.prod νA)))
    (h_int_cross : Integrable (fun p : (S × A) × (S × A) ↦ ⟪rep.1 p.1, rep.2 p.2⟫_ℝ *
      (dPib p.1 * Ppi p.1 p.2)) ((νS.prod νA).prod (νS.prod νA))) :
    olsPopulationContrastive νS νA dPib Ppi rep = olsPopulationRisk νS νA dPib Ppi rep -
      ∫ p, (dPib p.1 * Ppi p.1 p.2) ^ 2 / (dPib p.1 * dPib p.2)
        ∂((νS.prod νA).prod (νS.prod νA)) := by
  have hexp : (fun p : (S × A) × (S × A) ↦ (dPib p.1 * Ppi p.1 p.2 / Real.sqrt (dPib p.1 *
      dPib p.2) - olsRepFunction dPib rep p.1 p.2) ^ 2) = fun p ↦ (dPib p.1 * Ppi p.1 p.2) ^ 2 /
      (dPib p.1 * dPib p.2) - 2 * (⟪rep.1 p.1, rep.2 p.2⟫_ℝ * (dPib p.1 * Ppi p.1 p.2)) +
      ⟪rep.1 p.1, rep.2 p.2⟫_ℝ ^ 2 * (dPib p.1 * dPib p.2) := by
    ext p; have hp := mul_pos (hdPib_pos p.1) (hdPib_pos p.2)
    simp only [olsRepFunction_apply, sub_sq, div_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have h1 := integral_sub h_int_const (h_int_cross.const_mul 2)
  have h2 := integral_add (h_int_const.sub (h_int_cross.const_mul 2)) h_int_sq
  simp only [Pi.sub_apply] at h1 h2
  rw [olsPopulationRisk_def, hexp, h2, h1, integral_const_mul, olsPopulationContrastive_def]; ring

/-- Equivalence of minimizers between `olsPopulationContrastive` and `olsPopulationRisk`. -/
theorem olsPopulationContrastive_le_iff_olsPopulationRisk_le [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} {νA : Measure A} {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ}
    {rep₁ rep₂ : (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hdPib_pos : ∀ sa, 0 < dPib sa)
    (h_int_const : Integrable (fun p : (S × A) × (S × A) ↦ (dPib p.1 * Ppi p.1 p.2) ^ 2 /
      (dPib p.1 * dPib p.2)) ((νS.prod νA).prod (νS.prod νA)))
    (h_int_sq₁ : Integrable (fun p : (S × A) × (S × A) ↦ ⟪rep₁.1 p.1, rep₁.2 p.2⟫_ℝ ^ 2 *
      (dPib p.1 * dPib p.2)) ((νS.prod νA).prod (νS.prod νA)))
    (h_int_cross₁ : Integrable (fun p : (S × A) × (S × A) ↦ ⟪rep₁.1 p.1, rep₁.2 p.2⟫_ℝ *
      (dPib p.1 * Ppi p.1 p.2)) ((νS.prod νA).prod (νS.prod νA)))
    (h_int_sq₂ : Integrable (fun p : (S × A) × (S × A) ↦ ⟪rep₂.1 p.1, rep₂.2 p.2⟫_ℝ ^ 2 *
      (dPib p.1 * dPib p.2)) ((νS.prod νA).prod (νS.prod νA)))
    (h_int_cross₂ : Integrable (fun p : (S × A) × (S × A) ↦ ⟪rep₂.1 p.1, rep₂.2 p.2⟫_ℝ *
      (dPib p.1 * Ppi p.1 p.2)) ((νS.prod νA).prod (νS.prod νA))) :
    olsPopulationContrastive νS νA dPib Ppi rep₁ ≤ olsPopulationContrastive νS νA dPib Ppi rep₂ ↔
      olsPopulationRisk νS νA dPib Ppi rep₁ ≤ olsPopulationRisk νS νA dPib Ppi rep₂ := by
  rw [olsPopulationContrastive_eq_olsPopulationRisk_sub hdPib_pos h_int_const h_int_sq₁
    h_int_cross₁, olsPopulationContrastive_eq_olsPopulationRisk_sub hdPib_pos h_int_const h_int_sq₂
    h_int_cross₂]; exact sub_le_sub_iff_right _

private lemma ols_l1_error_le_sqrt_bd_cp_mul_l2 [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {dPib : S × A → ℝ}
    {Ppi : S × A → S × A → ℝ} {repStar rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Bd CP Ccov : ℝ} (hdPib : IsProbDensity (νS.prod νA) dPib) (hdPib_le : ∀ sa, dPib sa ≤ Bd)
    (hOLS : HasOLSRegularity Ppi dPib CP Ccov)
    (hrepStar_meas : Measurable repStar.1 ∧ Measurable repStar.2)
    (hrepStar_prob : ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib repStar sa))
    (hPpi_eq : Ppi = candidateSATransition dPib repStar)
    (hrep_meas : Measurable rep.1 ∧ Measurable rep.2)
    (hrep_prob : ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib rep sa))
    (hInt : Integrable (fun p : (S × A) × (S × A) ↦ (olsRepFunction dPib repStar p.1 p.2 -
      olsRepFunction dPib rep p.1 p.2) ^ 2) ((νS.prod νA).prod (νS.prod νA))) :
    ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' - candidateSATransition dPib rep sa sa'| ∂(νS.prod νA))
      ∂(νS.prod νA) ≤ Real.sqrt (Bd * CP * ∫ p, (olsRepFunction dPib repStar p.1 p.2 -
        olsRepFunction dPib rep p.1 p.2) ^ 2 ∂((νS.prod νA).prod (νS.prod νA))) := by
  let ν := νS.prod νA; let μ := ν.prod ν
  have hBd : 0 ≤ Bd := by
    obtain ⟨sa₀⟩ := hdPib.nonempty; exact (hdPib.nonneg sa₀).trans (hdPib_le sa₀)
  let Q : (S × A) × (S × A) → ℝ := fun p ↦ dPib p.1 * Ppi p.1 p.2
  let Qhat : (S × A) × (S × A) → ℝ := fun p ↦ dPib p.1 * candidateSATransition dPib rep p.1 p.2
  have hQ := jointDensity_isProbDensity hdPib (hPpi_eq ▸ measurable_uncurry_candidateSATransition
    hdPib.measurable hrepStar_meas.1 hrepStar_meas.2) (fun sa ↦ hPpi_eq ▸ hrepStar_prob sa)
  have hQh := jointDensity_isProbDensity hdPib
    (measurable_uncurry_candidateSATransition hdPib.measurable hrep_meas.1 hrep_meas.2) hrep_prob
  have hQp : ∀ p, 0 < Q p := fun p ↦
    mul_pos (hOLS.2.2.2.1 p.1) (lt_of_lt_of_le (by positivity [hOLS.1]) (hOLS.2.2.1 p.1 p.2))
  have hL1 : ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' - candidateSATransition dPib rep sa sa'| ∂ν) ∂ν =
      ∫ p, |Q p - Qhat p| ∂μ := by
    rw [integral_prod (fun p ↦ |Q p - Qhat p|) (hQ.integrable.sub hQh.integrable).abs]
    refine integral_congr_ae (ae_of_all _ fun sa ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun sa' ↦ by
      dsimp [Q, Qhat]; rw [← mul_sub, abs_mul, abs_of_nonneg (hdPib.nonneg sa)])
  let g : (S × A) × (S × A) → ℝ := fun p ↦ |Q p - Qhat p| / Real.sqrt (Q p)
  have hgsq : ∀ p, g p ^ 2 ≤ (Bd * CP) * (olsRepFunction dPib repStar p.1 p.2 -
      olsRepFunction dPib rep p.1 p.2) ^ 2 := fun p ↦ by
    have h1 := hOLS.2.2.2.1 p.1; have h2 := hOLS.2.2.2.1 p.2
    have hPp : 0 < Ppi p.1 p.2 := lt_of_lt_of_le (by positivity [hOLS.1]) (hOLS.2.2.1 p.1 p.2)
    have hsq : g p ^ 2 = (dPib p.2 / Ppi p.1 p.2) * (olsRepFunction dPib repStar p.1 p.2 -
        olsRepFunction dPib rep p.1 p.2) ^ 2 := by
      dsimp [g, Q, Qhat]; simp only [div_pow, sq_abs, Real.sq_sqrt (mul_pos h1 hPp).le,
        olsRepFunction_eq_sqrt_div_mul_candidate h1.le h2, ← hPpi_eq, ← mul_sub, mul_pow,
        Real.sq_sqrt (div_nonneg h1.le h2.le)]; field_simp [h1.ne', h2.ne', hPp.ne']
    rw [hsq]; exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (hdPib_le p.2)
      hPp.le).trans ((div_le_div_of_nonneg_left hBd (by positivity [hOLS.1])
      (hOLS.2.2.1 p.1 p.2)).trans_eq (by rw [div_div_eq_mul_div, div_one]))) (sq_nonneg _)
  have hgm : Measurable g := (continuous_abs.measurable.comp
    (hQ.measurable.sub hQh.measurable)).div (Real.continuous_sqrt.measurable.comp hQ.measurable)
  have hgi : Integrable (fun p ↦ g p ^ 2) μ := (hInt.const_mul (Bd * CP)).mono'
    (hgm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hgsq p)
  let sqQ : (S × A) × (S × A) → ℝ := fun p ↦ Real.sqrt (Q p)
  have hsm : Measurable sqQ := Real.continuous_sqrt.measurable.comp hQ.measurable
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr hgi)
    ((memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr (hQ.integrable.congr
      (Eventually.of_forall fun p ↦ (Real.sq_sqrt (hQp p).le).symm)))
  rw [show (fun p ↦ g p * sqQ p) = fun p ↦ |Q p - Qhat p| from funext fun p ↦
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hQp p)).ne', show (fun p ↦ sqQ p ^ 2) = Q from
    funext fun p ↦ Real.sq_sqrt (hQp p).le, hQ.integral_eq_one, mul_one] at hcs
  rw [hL1, ← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact Real.sqrt_le_sqrt (hcs.trans <| (integral_mono hgi (hInt.const_mul (Bd * CP))
    hgsq).trans_eq (integral_const_mul (Bd * CP) _))

/-- **Cauchy–Schwarz $L^1$-to-$L^2$ reduction for OLS**: expected $L^1$ error is
$\le \sqrt{C_P \int (f^\star-f)^2}$ under `HasOLSRegularity`, $d^{\pi_b} \le 1$, and
realizability. -/
theorem ols_l1_error_le_sqrt_cp_mul_l2 [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ}
    {repStar rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)} {CP Ccov : ℝ}
    (hdPib : IsProbDensity (νS.prod νA) dPib) (hdPib_le_one : ∀ sa, dPib sa ≤ 1)
    (hOLS : HasOLSRegularity Ppi dPib CP Ccov)
    (hrepStar_meas : Measurable repStar.1 ∧ Measurable repStar.2)
    (hrepStar_prob : ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib repStar sa))
    (hPpi_eq : Ppi = candidateSATransition dPib repStar)
    (hrep_meas : Measurable rep.1 ∧ Measurable rep.2)
    (hrep_prob : ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib rep sa))
    (hInt : Integrable (fun p : (S × A) × (S × A) ↦ (olsRepFunction dPib repStar p.1 p.2 -
      olsRepFunction dPib rep p.1 p.2) ^ 2) ((νS.prod νA).prod (νS.prod νA))) :
    ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' - candidateSATransition dPib rep sa sa'| ∂(νS.prod νA))
      ∂(νS.prod νA) ≤ Real.sqrt (CP * ∫ p, (olsRepFunction dPib repStar p.1 p.2 -
        olsRepFunction dPib rep p.1 p.2) ^ 2 ∂((νS.prod νA).prod (νS.prod νA))) := by
  simpa only [one_mul] using ols_l1_error_le_sqrt_bd_cp_mul_l2 hdPib hdPib_le_one hOLS
    hrepStar_meas hrepStar_prob hPpi_eq hrep_meas hrep_prob hInt

section OLSPAC
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ}
  {F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d))}
  {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)} {CP Ccov : ℝ}

private lemma ols_learning_error_regression_scaled {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {μX : Measure ((S × A) × (S × A))} [IsProbabilityMeasure μX]
    {scale Bd BP : ℝ} (hsn : 0 ≤ scale) (hs : ∀ g : (S × A) × (S × A) → ℝ, Measurable g →
      (∃ B, ∀ p, |g p| ≤ B) → ∫ p, g p ∂((νS.prod νA).prod (νS.prod νA)) = scale * ∫ p, g p ∂μX)
    (hdPib : IsProbDensity (νS.prod νA) dPib) (hdB : ∀ sa, dPib sa ≤ Bd)
    (hF : IsRealizableFamily νS νA dPib F repStar) (hPe : Ppi = candidateSATransition dPib repStar)
    (hOLS : HasOLSRegularity Ppi dPib CP Ccov)
    (hPB : ∀ rep ∈ F, ∀ sa sa', candidateSATransition dPib rep sa sa' ≤ BP) {N : ℕ} (hN : 0 < N)
    {XYseq : Fin N → Ω → ((S × A) × (S × A)) × ℝ} (hXYm : ∀ i, Measurable (XYseq i))
    (hind : iIndepFun XYseq P) (hlX : ∀ i, P.map (fun ω ↦ (XYseq i ω).1) = μX)
    (hdet : ∀ i, ∀ᵐ ω ∂P,
      (XYseq i ω).2 = olsRepFunction dPib repStar (XYseq i ω).1.1 (XYseq i ω).1.2)
    {repHat : Ω → (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hrHm : ∀ ω, repHat ω ∈ F)
    (herm : ∀ ω, ∀ rep ∈ F, ((N : ℝ)⁻¹ * ∑ i : Fin N, (olsRepFunction dPib (repHat ω)
      (XYseq i ω).1.1 (XYseq i ω).1.2 - (XYseq i ω).2) ^ 2) ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N,
      (olsRepFunction dPib rep (XYseq i ω).1.1 (XYseq i ω).1.2 - (XYseq i ω).2) ^ 2))
    {δ : ℝ} (hδ : 0 < δ) : 1 - δ ≤ P.real {ω | ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' -
      candidateSATransition dPib (repHat ω) sa sa'| ∂(νS.prod νA)) ∂(νS.prod νA) ≤
      Real.sqrt (scale * Bd * CP * (8 * BP ^ 2 * Ccov + (4 / 3) * BP * Real.sqrt Ccov)) *
        Real.sqrt (Real.log ((F.card : ℝ) / δ) / (N : ℝ))} := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  have hBd : 0 ≤ Bd := by
    obtain ⟨sa₀⟩ := hdPib.nonempty; exact (hdPib.nonneg sa₀).trans (hdB sa₀)
  have hBP : 0 ≤ BP := by
    obtain ⟨sa₀⟩ := hdPib.nonempty
    exact (((hF.2 repStar hF.1).2.2 sa₀).nonneg sa₀).trans (hPB repStar hF.1 sa₀ sa₀)
  let toO (r : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (p : (S × A) × (S × A)) : ℝ :=
    olsRepFunction dPib r p.1 p.2
  let tF := F.image toO; let fS := toO repStar
  have htFm : ∀ g ∈ tF, Measurable g := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨r, hr, rfl⟩
    exact measurable_olsRepFunction hdPib.measurable (hF.2 r hr).1 (hF.2 r hr).2.1
  have htFb : ∀ g ∈ tF, ∀ p, g p ∈ Set.Icc 0 (BP * Real.sqrt Ccov) := fun g hg p ↦ by
    rcases Finset.mem_image.mp hg with ⟨r, hr, rfl⟩; dsimp [toO]
    rw [olsRepFunction_eq_sqrt_div_mul_candidate (hOLS.2.2.2.1 p.1).le (hOLS.2.2.2.1 p.2)]
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (((hF.2 r hr).2.2 p.1).nonneg p.2),
      ((mul_le_mul_of_nonneg_left (hPB r hr p.1 p.2) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hOLS.2.2.2.2 p.1 p.2)) hBP)).trans_eq
        (mul_comm _ _)⟩
  have hfSm : fS ∈ tF := Finset.mem_image_of_mem toO hF.1
  have hpac := pac_regression_fast_rate_deterministic hN hXYm hind hlX
    (mul_nonneg hBP (Real.sqrt_nonneg Ccov)) (htFm fS hfSm) (htFb fS hfSm) hdet hfSm htFm htFb
    (fun ω ↦ Finset.mem_image_of_mem toO (hrHm ω))
    (fun ω g hg ↦ by rcases Finset.mem_image.mp hg with ⟨r, hr, rfl⟩; exact herm ω r hr) hδ
  have := isFiniteMeasure_of_hasOLSRegularity hdPib hOLS
  refine hpac.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [cRegOLS_def, sub_zero, mul_pow, Real.sq_sqrt hOLS.2.1.le] at hω
  have hrm := hF.2 (repHat ω) (hrHm ω); have hrsm := hF.2 repStar hF.1
  have hmb := sq_diff_meas_bdd_int (μ := (νS.prod νA).prod (νS.prod νA)) (htFm fS hfSm)
    (htFm _ (Finset.mem_image_of_mem toO (hrHm ω))) (htFb fS hfSm)
    (htFb _ (Finset.mem_image_of_mem toO (hrHm ω)))
  rw [mul_pow, Real.sq_sqrt hOLS.2.1.le] at hmb
  have hcR : 0 ≤ 8 * BP ^ 2 * Ccov + (4 / 3) * BP * Real.sqrt Ccov := by positivity [hOLS.2.1]
  have hcReq : 8 * (BP ^ 2 * Ccov) + 4 / 3 * (BP * Real.sqrt Ccov) =
      8 * BP ^ 2 * Ccov + (4 / 3) * BP * Real.sqrt Ccov := by ring
  rw [hcReq] at hω
  have hL2 : Bd * CP * ∫ p, (olsRepFunction dPib repStar p.1 p.2 - olsRepFunction dPib (repHat ω)
      p.1 p.2) ^ 2 ∂((νS.prod νA).prod (νS.prod νA)) ≤ (scale * Bd * CP * (8 * BP ^ 2 * Ccov +
      (4 / 3) * BP * Real.sqrt Ccov)) * (Real.log ((F.card : ℝ) / δ) / (N : ℝ)) := by
    rw [hs _ hmb.1 ⟨BP ^ 2 * Ccov, hmb.2.1⟩, show ∫ p, (fS p - toO (repHat ω) p) ^ 2 ∂μX = ∫ p,
      (toO (repHat ω) p - fS p) ^ 2 ∂μX from integral_congr_ae (ae_of_all _ fun _ ↦ by ring)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hω.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_card_image_div_le toO hF.1 hδ)
        hcR) (Nat.cast_nonneg N))) hsn) (mul_nonneg hBd hOLS.1.le)).trans_eq (by ring)
  exact (ols_l1_error_le_sqrt_bd_cp_mul_l2 hdPib hdB hOLS ⟨hrsm.1, hrsm.2.1⟩ hrsm.2.2 hPe
    ⟨hrm.1, hrm.2.1⟩ hrm.2.2 hmb.2.2).trans ((Real.sqrt_le_sqrt hL2).trans_eq
    (Real.sqrt_mul (by positivity [hOLS.1, hcR]) _))

/-- **Fast-rate PAC error bound for OLS (`thm:OLS_learning_error`)** on probability spaces
`(S, νS)` and `(A, νA)`: under `HasOLSRegularity` and explicit density upper bounds
$d^{\pi_b} \le B_d$ and $\hat{P}^\pi \le B_P$, ERM over `olsRepFunction` gives $L^1$ error
$\le \sqrt{B_d C_P (8 B_P^2 C_{\mathrm{cov}} + \frac{4}{3} B_P \sqrt{C_{\mathrm{cov}}})}
\sqrt{\log(|F|/\delta)/N}$ with probability $\ge 1 - \delta$. -/
theorem ols_learning_error_regression {νS : Measure S} [IsProbabilityMeasure νS] {νA : Measure A}
    [IsProbabilityMeasure νA] {Bd BP : ℝ} (hdPib : IsProbDensity (νS.prod νA) dPib)
    (hdPib_le : ∀ sa, dPib sa ≤ Bd) (hF : IsRealizableFamily νS νA dPib F repStar)
    (hPpi_eq : Ppi = candidateSATransition dPib repStar) (hOLS : HasOLSRegularity Ppi dPib CP Ccov)
    (hPhat_le : ∀ rep ∈ F, ∀ sa sa', candidateSATransition dPib rep sa sa' ≤ BP) {N : ℕ}
    (hN : 0 < N) {XYseq : Fin N → Ω → ((S × A) × (S × A)) × ℝ}
    (hXY_meas : ∀ i, Measurable (XYseq i)) (hindep : iIndepFun XYseq P)
    (hlawX : ∀ i, P.map (fun ω ↦ (XYseq i ω).1) = (νS.prod νA).prod (νS.prod νA))
    (hdet : ∀ i, ∀ᵐ ω ∂P,
      (XYseq i ω).2 = olsRepFunction dPib repStar (XYseq i ω).1.1 (XYseq i ω).1.2)
    {repHat : Ω → (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hrepHat_mem : ∀ ω, repHat ω ∈ F)
    (herm : ∀ ω, ∀ rep ∈ F, ((N : ℝ)⁻¹ * ∑ i : Fin N, (olsRepFunction dPib (repHat ω)
      (XYseq i ω).1.1 (XYseq i ω).1.2 - (XYseq i ω).2) ^ 2) ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N,
      (olsRepFunction dPib rep (XYseq i ω).1.1 (XYseq i ω).1.2 - (XYseq i ω).2) ^ 2))
    {δ : ℝ} (hδ : 0 < δ) : 1 - δ ≤ P.real {ω | ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' -
      candidateSATransition dPib (repHat ω) sa sa'| ∂(νS.prod νA)) ∂(νS.prod νA) ≤
      Real.sqrt (Bd * CP * (8 * BP ^ 2 * Ccov + (4 / 3) * BP * Real.sqrt Ccov)) *
        Real.sqrt (Real.log ((F.card : ℝ) / δ) / (N : ℝ))} := by
  simpa only [one_mul] using ols_learning_error_regression_scaled (scale := 1) (Bd := Bd) (BP := BP)
    zero_le_one (fun _ _ _ ↦ (one_mul _).symm) hdPib hdPib_le hF hPpi_eq hOLS hPhat_le hN hXY_meas
    hindep hlawX hdet hrepHat_mem herm hδ

/-- **Discrete `Measure.count` specialization of `ols_learning_error_regression`**. -/
theorem ols_learning_error_regression_count [Fintype S] [Fintype A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (hdPib : IsProbDensity (Measure.count.prod Measure.count) dPib)
    (hF : IsRealizableFamily Measure.count Measure.count dPib F repStar)
    (hPpi_eq : Ppi = candidateSATransition dPib repStar) (hOLS : HasOLSRegularity Ppi dPib CP Ccov)
    {N : ℕ} (hN : 0 < N) {XYseq : Fin N → Ω → ((S × A) × (S × A)) × ℝ}
    (hXY_meas : ∀ i, Measurable (XYseq i)) (hindep : iIndepFun XYseq P)
    (hlawX : ∀ i, P.map (fun ω ↦ (XYseq i ω).1) = (((Fintype.card S * Fintype.card A : ℕ) ^ 2 :
      ℝ≥0∞)⁻¹) • ((Measure.count.prod Measure.count).prod (Measure.count.prod Measure.count)))
    (hdet : ∀ i, ∀ᵐ ω ∂P,
      (XYseq i ω).2 = olsRepFunction dPib repStar (XYseq i ω).1.1 (XYseq i ω).1.2)
    {repHat : Ω → (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hrepHat_mem : ∀ ω, repHat ω ∈ F)
    (herm : ∀ ω, ∀ rep ∈ F, ((N : ℝ)⁻¹ * ∑ i : Fin N, (olsRepFunction dPib (repHat ω)
      (XYseq i ω).1.1 (XYseq i ω).1.2 - (XYseq i ω).2) ^ 2) ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N,
      (olsRepFunction dPib rep (XYseq i ω).1.1 (XYseq i ω).1.2 - (XYseq i ω).2) ^ 2))
    {δ : ℝ} (hδ : 0 < δ) : 1 - δ ≤ P.real {ω | ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' -
      candidateSATransition dPib (repHat ω) sa sa'| ∂(Measure.count.prod Measure.count))
        ∂(Measure.count.prod Measure.count) ≤
      Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) ^ 2 * CP *
        (8 * Ccov + (4 / 3) * Real.sqrt Ccov)) *
        Real.sqrt (Real.log ((F.card : ℝ) / δ) / (N : ℝ))} := by
  let ν : Measure ((S × A) × (S × A)) :=
    (Measure.count.prod Measure.count).prod (Measure.count.prod Measure.count)
  let μX := (((Fintype.card S * Fintype.card A : ℕ) ^ 2 : ℝ≥0∞)⁻¹) • ν
  obtain ⟨⟨s₀, a₀⟩⟩ := hdPib.nonempty
  have hs0 : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have ha0 : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hν : ν Set.univ = ((Fintype.card S * Fintype.card A : ℕ) ^ 2 : ℝ≥0∞) := by
    dsimp [ν]; rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      Measure.count_univ, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.card_eq_coe_fintype_card]; push_cast; ring
  have : IsProbabilityMeasure μX := ⟨by
    simp only [μX, smul_apply, smul_eq_mul, hν]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.pos_iff_ne_zero.mp (by positivity :
      0 < (Fintype.card S * Fintype.card A) ^ 2))) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))⟩
  have hscale : ∀ g : (S × A) × (S × A) → ℝ, Measurable g → (∃ B, ∀ p, |g p| ≤ B) →
      ∫ p, g p ∂ν = (Fintype.card S * Fintype.card A : ℝ) ^ 2 * ∫ p, g p ∂μX := fun g _ _ ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast]; push_cast
    field_simp [(Nat.cast_ne_zero.mpr hs0.ne'), (Nat.cast_ne_zero.mpr ha0.ne')]
  simpa only [mul_one, one_pow] using
    ols_learning_error_regression_scaled (μX := μX) (Bd := 1) (BP := 1) (by positivity) hscale hdPib
      (isProbDensity_le_one_of_count_prod hdPib) hF hPpi_eq hOLS
      (fun rep hrep sa ↦ isProbDensity_le_one_of_count_prod ((hF.2 rep hrep).2.2 sa))
      hN hXY_meas hindep hlawX hdet hrepHat_mem herm hδ

/-- **Hoeffding concentration bound for `olsEmpiricalContrastive` (`eq:OLS_objective`)**:
under `HasOLSRegularity`, $d^{\pi_b} \le 1$, and $\langle \phi(sa), \mu^\pi(sa') \rangle \le M$,
contrastive ERM gives $L^1$ error $\le \sqrt{C_P \cdot 2(M^2 + 2M)\sqrt{\log(4|F|/\delta)/(2N)}}$
with probability $\ge 1 - \delta$. -/
theorem ols_contrastive_learning_error {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {M : ℝ} (hdPib : IsProbDensity (νS.prod νA) dPib)
    (hdPib_le_one : ∀ sa, dPib sa ≤ 1) (hF : IsRealizableFamily νS νA dPib F repStar)
    (hPpi_eq : Ppi = candidateSATransition dPib repStar) (hOLS : HasOLSRegularity Ppi dPib CP Ccov)
    (hInner_le : ∀ rep ∈ F, ∀ sa sa', ⟪rep.1 sa, rep.2 sa'⟫_ℝ ≤ M) {N : ℕ} (hN : 0 < N)
    {posPairs negPairs : Fin N → Ω → (S × A) × (S × A)} (hpos_meas : ∀ i, Measurable (posPairs i))
    (hneg_meas : ∀ i, Measurable (negPairs i)) (hpos_indep : iIndepFun posPairs P)
    (hneg_indep : iIndepFun negPairs P) (hpos_law : ∀ i, P.map (posPairs i) = densityMeasure
      ((νS.prod νA).prod (νS.prod νA)) (fun p ↦ dPib p.1 * Ppi p.1 p.2))
    (hneg_law : ∀ i, P.map (negPairs i) =
      (densityMeasure (νS.prod νA) dPib).prod (densityMeasure (νS.prod νA) dPib))
    {repHat : Ω → (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hrepHat_mem : ∀ ω, repHat ω ∈ F)
    (herm : ∀ ω, ∀ rep ∈ F,
      olsEmpiricalContrastive N (fun i ↦ posPairs i ω) (fun i ↦ negPairs i ω) (repHat ω) ≤
        olsEmpiricalContrastive N (fun i ↦ posPairs i ω) (fun i ↦ negPairs i ω) rep)
    {δ : ℝ} (hδ : 0 < δ) : 1 - δ ≤ P.real {ω | ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' -
      candidateSATransition dPib (repHat ω) sa sa'| ∂(νS.prod νA)) ∂(νS.prod νA) ≤
      Real.sqrt (CP * (2 * (M ^ 2 + 2 * M) *
        Real.sqrt (Real.log (4 * (F.card : ℝ) / δ) / (2 * (N : ℝ)))))} := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  let ν := νS.prod νA; let μ := ν.prod ν; have := isFiniteMeasure_of_hasOLSRegularity hdPib hOLS
  have hQ := jointDensity_isProbDensity hdPib (hPpi_eq ▸ measurable_uncurry_candidateSATransition
    hdPib.measurable (hF.2 repStar hF.1).1 (hF.2 repStar hF.1).2.1)
    (fun sa ↦ hPpi_eq ▸ (hF.2 repStar hF.1).2.2 sa)
  have hInn : ∀ rep ∈ F, ∀ sa sa', 0 ≤ ⟪rep.1 sa, rep.2 sa'⟫_ℝ :=
    fun rep hrep ↦ inner_nonneg_of_prob hOLS.2.2.2.1 (hF.2 rep hrep).2.2
  obtain ⟨sa₀⟩ := hdPib.nonempty
  have hM0 : 0 ≤ M := (hInn repStar hF.1 sa₀ sa₀).trans (hInner_le repStar hF.1 sa₀ sa₀)
  have hFp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨repStar, hF.1⟩)
  let δ' := δ / (2 * (F.card : ℝ)); have hδ' : 0 < δ' := by positivity
  have h2d : 2 / δ' = 4 * (F.card : ℝ) / δ := by
    dsimp [δ']; field_simp [hFp.ne', hδ.ne']; norm_num
  let r := Real.sqrt (Real.log (4 * (F.card : ℝ) / δ) / (2 * (N : ℝ)))
  let badN (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : Set Ω := {ω | M ^ 2 * r <
    |((N : ℝ)⁻¹ * ∑ i : Fin N, ⟪rep.1 (negPairs i ω).1, rep.2 (negPairs i ω).2⟫_ℝ ^ 2) -
      ∫ p, ⟪rep.1 p.1, rep.2 p.2⟫_ℝ ^ 2 * (dPib p.1 * dPib p.2) ∂μ|}
  let badP (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : Set Ω := {ω | M * r <
    |((N : ℝ)⁻¹ * ∑ i : Fin N, ⟪rep.1 (posPairs i ω).1, rep.2 (posPairs i ω).2⟫_ℝ) -
      ∫ p, ⟪rep.1 p.1, rep.2 p.2⟫_ℝ * (dPib p.1 * Ppi p.1 p.2) ∂μ|}
  have hNeg : ∀ r' ∈ F, MeasurableSet (badN r') ∧ P.real (badN r') ≤ δ' := fun r' hr ↦ by
    have hm := (measurable_uncurry_inner (hF.2 r' hr).1 (hF.2 r' hr).2.1).pow_const 2
    have hi : ∀ p : (S × A) × (S × A), ⟪r'.1 p.1, r'.2 p.2⟫_ℝ ^ 2 ∈ Set.Icc 0 (M ^ 2) := fun p ↦
      ⟨sq_nonneg _, sq_le_sq' (by linarith [hInn r' hr p.1 p.2, hM0]) (hInner_le r' hr p.1 p.2)⟩
    simpa only [badN, r, h2d] using hoeffding_pair_bad_le hN hneg_meas hneg_indep hm (sq_nonneg M)
      hi (fun i ↦ by rw [← integral_map (hneg_meas i).aemeasurable hm.aestronglyMeasurable,
        hneg_law i]; exact integral_prod_densityMeasure hdPib hm fun p ↦
        (abs_of_nonneg (hi p).1).trans_le (hi p).2) hδ'
  have hPos : ∀ r' ∈ F, MeasurableSet (badP r') ∧ P.real (badP r') ≤ δ' := fun r' hr ↦ by
    have hm := measurable_uncurry_inner (hF.2 r' hr).1 (hF.2 r' hr).2.1
    simpa only [badP, r, h2d] using hoeffding_pair_bad_le hN hpos_meas hpos_indep hm hM0
      (fun p ↦ ⟨hInn r' hr p.1 p.2, hInner_le r' hr p.1 p.2⟩) (fun i ↦ by
        rw [← integral_map (hpos_meas i).aemeasurable hm.aestronglyMeasurable, hpos_law i,
          integral_densityMeasure hQ.measurable hQ.nonneg]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)) hδ'
  let badAll := ⋃ rep ∈ F, (badN rep ∪ badP rep)
  have hunion : P.real badAll ≤ δ := (measureReal_biUnion_finset_le F _).trans <|
    (Finset.sum_le_sum fun r' hr ↦ (measureReal_union_le _ _).trans
      (add_le_add (hNeg r' hr).2 (hPos r' hr).2)).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul, δ']; field_simp [hFp.ne']; ring)
  have hmAll : MeasurableSet badAll := MeasurableSet.biUnion F.countable_toSet fun r' hr ↦
    (hNeg r' hr).1.union (hPos r' hr).1
  have hcompl := (measureReal_add_measureReal_compl₀ (μ := P) hmAll.nullMeasurableSet).trans
    probReal_univ
  refine (by linarith : 1 - δ ≤ P.real badAllᶜ).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_union, exists_prop, not_exists, not_and,
    not_or, badN, badP, Set.mem_ofPred_eq, not_lt, badAll] at hω ⊢
  have hdev : ∀ rep ∈ F, |olsEmpiricalContrastive N (fun i ↦ posPairs i ω) (fun i ↦ negPairs i ω)
      rep - olsPopulationContrastive νS νA dPib Ppi rep| ≤ (M ^ 2 + 2 * M) * r := fun r' hr ↦ by
    obtain ⟨hn, hp⟩ := hω r' hr
    rw [olsEmpiricalContrastive_def, olsPopulationContrastive_def, sub_sub_sub_comm, ← mul_sub]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hint : ∀ r' ∈ F, Integrable (fun p : (S × A) × (S × A) ↦ ⟪r'.1 p.1, r'.2 p.2⟫_ℝ ^ 2 *
      (dPib p.1 * dPib p.2)) μ ∧ Integrable (fun p : (S × A) × (S × A) ↦
      ⟪r'.1 p.1, r'.2 p.2⟫_ℝ * (dPib p.1 * Ppi p.1 p.2)) μ := fun r' hr ↦
    ⟨((hdPib.prod hdPib).integrable_mul_of_bdd ((measurable_uncurry_inner (hF.2 r' hr).1
      (hF.2 r' hr).2.1).pow_const 2) fun p ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (sq_le_sq'
      (by linarith [hInn r' hr p.1 p.2, hM0]) (hInner_le r' hr p.1 p.2))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _), (hQ.integrable_mul_of_bdd
      (measurable_uncurry_inner (hF.2 r' hr).1 (hF.2 r' hr).2.1) fun p ↦ (abs_of_nonneg
      (hInn r' hr p.1 p.2)).trans_le (hInner_le r' hr p.1 p.2)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)⟩
  have hconst : Integrable (fun p : (S × A) × (S × A) ↦
      (dPib p.1 * Ppi p.1 p.2) ^ 2 / (dPib p.1 * dPib p.2)) μ := (hint repStar hF.1).1.congr
    (Eventually.of_forall fun p ↦ by dsimp only; rw [hPpi_eq, candidateSATransition_apply]
                                     field_simp [(hOLS.2.2.2.1 p.1).ne', (hOLS.2.2.2.1 p.2).ne'])
  have hpop : ∫ p, (olsRepFunction dPib repStar p.1 p.2 -
      olsRepFunction dPib (repHat ω) p.1 p.2) ^ 2 ∂μ ≤ 2 * (M ^ 2 + 2 * M) * r := by
    have hcon : olsPopulationContrastive νS νA dPib Ppi (repHat ω) -
        olsPopulationContrastive νS νA dPib Ppi repStar ≤ 2 * (M ^ 2 + 2 * M) * r := by
      linarith [(abs_le.mp (hdev (repHat ω) (hrepHat_mem ω))).1,
        (abs_le.mp (hdev repStar hF.1)).2, herm ω repStar hF.1]
    rw [olsPopulationContrastive_eq_olsPopulationRisk_sub hOLS.2.2.2.1 hconst
          (hint (repHat ω) (hrepHat_mem ω)).1 (hint (repHat ω) (hrepHat_mem ω)).2,
        olsPopulationContrastive_eq_olsPopulationRisk_sub hOLS.2.2.2.1 hconst
          (hint repStar hF.1).1 (hint repStar hF.1).2,
        olsPopulationRisk_def, olsPopulationRisk_def] at hcon
    simp_rw [fun p : (S × A) × (S × A) ↦ show dPib p.1 * Ppi p.1 p.2 /
        Real.sqrt (dPib p.1 * dPib p.2) = olsRepFunction dPib repStar p.1 p.2 from (by
      have hp := mul_pos (hOLS.2.2.2.1 p.1) (hOLS.2.2.2.1 p.2)
      rw [hPpi_eq, candidateSATransition_apply, olsRepFunction_apply]
      field_simp [(Real.sqrt_pos.mpr hp).ne']; rw [Real.sq_sqrt hp.le]; ring),
      sub_self, zero_pow two_ne_zero, integral_zero] at hcon; linarith
  have hrm := hF.2 (repHat ω) (hrepHat_mem ω); have hrsm := hF.2 repStar hF.1
  have hbdd : ∀ rep ∈ F, ∀ p : (S × A) × (S × A),
      olsRepFunction dPib rep p.1 p.2 ∈ Set.Icc 0 M := fun rep hrep p ↦ by
    rw [olsRepFunction_apply]
    have hsq := (Real.sqrt_le_sqrt ((mul_le_mul (hdPib_le_one p.1) (hdPib_le_one p.2)
      (hOLS.2.2.2.1 p.2).le zero_le_one).trans_eq (one_mul 1))).trans_eq Real.sqrt_one
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (hInn rep hrep p.1 p.2), (mul_le_mul hsq
      (hInner_le rep hrep p.1 p.2) (hInn rep hrep p.1 p.2) zero_le_one).trans_eq (one_mul M)⟩
  have hmb := sq_diff_meas_bdd_int (μ := μ) (measurable_olsRepFunction hdPib.measurable hrsm.1
    hrsm.2.1) (measurable_olsRepFunction hdPib.measurable hrm.1 hrm.2.1) (hbdd repStar hF.1)
    (hbdd (repHat ω) (hrepHat_mem ω))
  exact (ols_l1_error_le_sqrt_cp_mul_l2 hdPib hdPib_le_one hOLS ⟨hrsm.1, hrsm.2.1⟩ hrsm.2.2
    hPpi_eq ⟨hrm.1, hrm.2.1⟩ hrm.2.2 hmb.2.2).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpop hOLS.1.le))

end OLSPAC
end OLS

/-! ### Noise-Contrastive Estimation (NCE) Representation Learning -/
section NCE
variable {S A : Type*} {d : ℕ}

/-- Inner product score $f(s, a, s', a') = \langle \phi(s, a), \mu^\pi(s', a') \rangle$ for NCE. -/
@[nolint defsWithUnderscore]
noncomputable def nceInnerScore (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d))
    (sa sa' : S × A) : ℝ := ⟪rep.1 sa, rep.2 sa'⟫_ℝ
lemma nceInnerScore_def (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) :
    nceInnerScore rep = fun sa sa' ↦ ⟪rep.1 sa, rep.2 sa'⟫_ℝ := by rfl
@[simp] lemma nceInnerScore_apply (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d))
    (sa sa' : S × A) : nceInnerScore rep sa sa' = ⟪rep.1 sa, rep.2 sa'⟫_ℝ := by rfl

/-- Binary logistic classifier probability $(f/(1+f))^y (1/(1+f))^{1-y}$ for `y : Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def nceClassifierProb (f : S × A → S × A → ℝ) (sa sa' : S × A) (y : Bool) : ℝ :=
  if y then f sa sa' / (1 + f sa sa') else 1 / (1 + f sa sa')
lemma nceClassifierProb_def (f : S × A → S × A → ℝ) : nceClassifierProb f =
    fun sa sa' y ↦ if y then f sa sa' / (1 + f sa sa') else 1 / (1 + f sa sa') := by rfl
lemma nceClassifierProb_apply (f : S × A → S × A → ℝ) (sa sa' : S × A) (y : Bool) :
    nceClassifierProb f sa sa' y =
      if y then f sa sa' / (1 + f sa sa') else 1 / (1 + f sa sa') := by rfl
@[simp] lemma nceClassifierProb_true (f : S × A → S × A → ℝ) (sa sa' : S × A) :
    nceClassifierProb f sa sa' true = f sa sa' / (1 + f sa sa') := by rfl
@[simp] lemma nceClassifierProb_false (f : S × A → S × A → ℝ) (sa sa' : S × A) :
    nceClassifierProb f sa sa' false = 1 / (1 + f sa sa') := by rfl

/-- Marginal conditional sampling density
$\frac{1}{2}(P^\pi(sa' \mid sa) + P_{\mathrm{neg}}(sa'))$. -/
@[nolint defsWithUnderscore]
noncomputable def nceSamplingDist (Ppi : S × A → S × A → ℝ) (Pneg : S × A → ℝ) (sa sa' : S × A) :
    ℝ := (1 / 2 : ℝ) * (Ppi sa sa' + Pneg sa')
lemma nceSamplingDist_def (Ppi : S × A → S × A → ℝ) (Pneg : S × A → ℝ) :
    nceSamplingDist Ppi Pneg = fun sa sa' ↦ (1 / 2 : ℝ) * (Ppi sa sa' + Pneg sa') := by rfl
@[simp] lemma nceSamplingDist_apply (Ppi : S × A → S × A → ℝ) (Pneg : S × A → ℝ) (sa sa' : S × A) :
    nceSamplingDist Ppi Pneg sa sa' = (1 / 2 : ℝ) * (Ppi sa sa' + Pneg sa') := by rfl

/-- Joint conditional likelihood $q(sa' \mid sa)\, \psi_f(sa, sa', y)$ on `(S × A) × Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def nceJointCondDensity (qCond : S × A → S × A → ℝ) (f : S × A → S × A → ℝ)
    (sa : S × A) (p : (S × A) × Bool) : ℝ := qCond sa p.1 * nceClassifierProb f sa p.1 p.2
lemma nceJointCondDensity_def (qCond : S × A → S × A → ℝ) (f : S × A → S × A → ℝ) :
    nceJointCondDensity qCond f = fun sa p ↦ qCond sa p.1 * nceClassifierProb f sa p.1 p.2 := by
  rfl
@[simp] lemma nceJointCondDensity_apply (qCond : S × A → S × A → ℝ) (f : S × A → S × A → ℝ)
    (sa : S × A) (p : (S × A) × Bool) :
    nceJointCondDensity qCond f sa p = qCond sa p.1 * nceClassifierProb f sa p.1 p.2 := by rfl

/-- Population NCE log-likelihood objective. -/
@[nolint defsWithUnderscore]
noncomputable def ncePopulationObjective [MeasurableSpace S] [MeasurableSpace A] (νS : Measure S)
    (νA : Measure A) (dPib : S × A → ℝ) (Ppi : S × A → S × A → ℝ) (Pneg : S × A → ℝ)
    (f : S × A → S × A → ℝ) : ℝ :=
  ∫ sa, dPib sa * (∫ sa', Ppi sa sa' * Real.log (nceClassifierProb f sa sa' true) ∂(νS.prod νA) +
    ∫ sa', Pneg sa' * Real.log (nceClassifierProb f sa sa' false) ∂(νS.prod νA)) ∂(νS.prod νA)
lemma ncePopulationObjective_def [MeasurableSpace S] [MeasurableSpace A] (νS : Measure S)
    (νA : Measure A) (dPib : S × A → ℝ) (Ppi : S × A → S × A → ℝ) (Pneg : S × A → ℝ)
    (f : S × A → S × A → ℝ) : ncePopulationObjective νS νA dPib Ppi Pneg f =
    ∫ sa, dPib sa * (∫ sa', Ppi sa sa' * Real.log (nceClassifierProb f sa sa' true) ∂(νS.prod νA) +
      ∫ sa', Pneg sa' * Real.log (nceClassifierProb f sa sa' false) ∂(νS.prod νA))
      ∂(νS.prod νA) := by rfl

/-- Empirical NCE log-likelihood on `N` labeled samples. -/
@[nolint defsWithUnderscore]
noncomputable def nceEmpiricalLogLikelihood (N : ℕ)
    (samples : Fin N → (S × A) × ((S × A) × Bool)) (f : S × A → S × A → ℝ) : ℝ := (N : ℝ)⁻¹ *
  ∑ i : Fin N, Real.log (nceClassifierProb f (samples i).1 (samples i).2.1 (samples i).2.2)
lemma nceEmpiricalLogLikelihood_def (N : ℕ) (samples : Fin N → (S × A) × ((S × A) × Bool))
    (f : S × A → S × A → ℝ) : nceEmpiricalLogLikelihood N samples f = (N : ℝ)⁻¹ * ∑ i : Fin N,
    Real.log (nceClassifierProb f (samples i).1 (samples i).2.1 (samples i).2.2) := by rfl

/-- Empirical NCE contrastive loss (`eq:NCE_objective`). -/
@[nolint defsWithUnderscore]
noncomputable def nceContrastiveEmpiricalLoss (N : ℕ)
    (posPairs negPairs : Fin N → (S × A) × (S × A)) (f : S × A → S × A → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (Real.log (1 + 1 / f (posPairs i).1 (posPairs i).2) +
    Real.log (1 + f (negPairs i).1 (negPairs i).2))
lemma nceContrastiveEmpiricalLoss_def (N : ℕ) (posPairs negPairs : Fin N → (S × A) × (S × A))
    (f : S × A → S × A → ℝ) : nceContrastiveEmpiricalLoss N posPairs negPairs f =
    (N : ℝ)⁻¹ * ∑ i : Fin N, (Real.log (1 + 1 / f (posPairs i).1 (posPairs i).2) +
      Real.log (1 + f (negPairs i).1 (negPairs i).2)) := by rfl

/-- Equivalence between `nceContrastiveEmpiricalLoss` and negative binary log-likelihood. -/
theorem nceContrastiveEmpiricalLoss_eq_neg_log_likelihood {N : ℕ}
    {posPairs negPairs : Fin N → (S × A) × (S × A)} {f : S × A → S × A → ℝ}
    (hf_pos : ∀ sa sa', 0 < f sa sa') :
    nceContrastiveEmpiricalLoss N posPairs negPairs f = -((N : ℝ)⁻¹ * ∑ i : Fin N,
      (Real.log (nceClassifierProb f (posPairs i).1 (posPairs i).2 true) +
        Real.log (nceClassifierProb f (negPairs i).1 (negPairs i).2 false))) := by
  rw [nceContrastiveEmpiricalLoss_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2; ext i; have h1 := hf_pos (posPairs i).1 (posPairs i).2
  have hpeq : 1 + 1 / f (posPairs i).1 (posPairs i).2 =
      (f (posPairs i).1 (posPairs i).2 / (1 + f (posPairs i).1 (posPairs i).2))⁻¹ := by
    field_simp [h1.ne']; ring
  simp only [nceClassifierProb_true, nceClassifierProb_false]
  rw [hpeq, Real.log_inv, one_div, Real.log_inv]; ring

/-- **Pointwise Bayes posterior identity (`thm:NCE_solution`, Bayes step)** for
$f^\star(sa, sa') = P^\pi(sa' \mid sa) / P_{\mathrm{neg}}(sa')$. -/
theorem nce_bayes_posterior_eq {Ppi : S × A → S × A → ℝ} {Pneg : S × A → ℝ} {sa sa' : S × A}
    (hPneg_pos : 0 < Pneg sa') (hPpi_nn : 0 ≤ Ppi sa sa') :
    let fStar : S × A → S × A → ℝ := fun x y ↦ Ppi x y / Pneg y
    nceClassifierProb fStar sa sa' true = Ppi sa sa' / (Pneg sa' + Ppi sa sa') ∧
    nceClassifierProb fStar sa sa' false = Pneg sa' / (Pneg sa' + Ppi sa sa') ∧
    nceJointCondDensity (nceSamplingDist Ppi Pneg) fStar sa (sa', true) =
      (1 / 2 : ℝ) * Ppi sa sa' ∧
    nceJointCondDensity (nceSamplingDist Ppi Pneg) fStar sa (sa', false) =
      (1 / 2 : ℝ) * Pneg sa' := by
  intro fStar; have hs : 0 < Pneg sa' + Ppi sa sa' := add_pos_of_pos_of_nonneg hPneg_pos hPpi_nn
  have ht : nceClassifierProb fStar sa sa' true = Ppi sa sa' / (Pneg sa' + Ppi sa sa') := by
    simp only [nceClassifierProb_true, fStar]; field_simp [hPneg_pos.ne', hs.ne']
  have hf : nceClassifierProb fStar sa sa' false = Pneg sa' / (Pneg sa' + Ppi sa sa') := by
    simp only [nceClassifierProb_false, fStar]; field_simp [hPneg_pos.ne', hs.ne']
  refine ⟨ht, hf, ?_, ?_⟩ <;>
    (simp only [nceJointCondDensity_apply, nceSamplingDist_apply, ht, hf]
     field_simp [hs.ne']; ring)

private lemma nce_pointwise_gibbs_le {pP pN fVal : ℝ} (hpP : 0 ≤ pP) (hpN : 0 < pN)
    (hf : 0 < fVal) : pP * Real.log (fVal / (1 + fVal)) + pN * Real.log (1 / (1 + fVal)) ≤
      pP * Real.log ((pP / pN) / (1 + pP / pN)) + pN * Real.log (1 / (1 + pP / pN)) := by
  rcases hpP.eq_or_lt with rfl | hP
  · simp only [zero_mul, zero_add, zero_div, add_zero, div_one, Real.log_one, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hpN.le
      (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
  · have hs := add_pos hpN hP; have hp := div_pos hP hs; have h1p := div_pos hpN hs
    have hq : 0 < fVal / (1 + fVal) := div_pos hf (by linarith)
    have h1q : 0 < 1 / (1 + fVal) := div_pos zero_lt_one (by linarith)
    rw [show (pP / pN) / (1 + pP / pN) = pP / (pN + pP) by field_simp [hpN.ne', hs.ne'],
      show 1 / (1 + pP / pN) = pN / (pN + pP) by field_simp [hpN.ne', hs.ne']]
    have h1 := mul_le_mul_of_nonneg_left ((Real.log_div hq.ne' hp.ne').symm ▸
      Real.log_le_sub_one_of_pos (div_pos hq hp)) hP.le
    have h0 := mul_le_mul_of_nonneg_left ((Real.log_div h1q.ne' h1p.ne').symm ▸
      Real.log_le_sub_one_of_pos (div_pos h1q h1p)) hpN.le
    linarith [show pP * ((fVal / (1 + fVal)) / (pP / (pN + pP)) - 1) + pN * ((1 / (1 + fVal)) /
      (pN / (pN + pP)) - 1) = 0 from (by
      field_simp [hP.ne', hpN.ne', hs.ne', (by linarith : 1 + fVal ≠ 0)]; ring)]

/-- **Gibbs maximality for NCE (`thm:NCE_solution`)**: among positive functions `f`,
`ncePopulationObjective` is maximized at
$f^\star(sa, sa') = P^\pi(sa' \mid sa) / P_{\mathrm{neg}}(sa')$. -/
theorem nce_solution [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S} {νA : Measure A}
    {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ} {Pneg : S × A → ℝ} {f : S × A → S × A → ℝ}
    (hdPib_nn : ∀ sa, 0 ≤ dPib sa) (hPpi_nn : ∀ sa sa', 0 ≤ Ppi sa sa')
    (hPneg_pos : ∀ sa', 0 < Pneg sa') (hf_pos : ∀ sa sa', 0 < f sa sa')
    (hint_f1 : ∀ sa, Integrable (fun sa' ↦ Ppi sa sa' * Real.log (nceClassifierProb f sa sa' true))
      (νS.prod νA))
    (hint_f0 : ∀ sa, Integrable (fun sa' ↦ Pneg sa' * Real.log (nceClassifierProb f sa sa' false))
      (νS.prod νA))
    (hint_s1 : ∀ sa, Integrable (fun sa' ↦ Ppi sa sa' * Real.log (nceClassifierProb
      (fun x y ↦ Ppi x y / Pneg y) sa sa' true)) (νS.prod νA))
    (hint_s0 : ∀ sa, Integrable (fun sa' ↦ Pneg sa' * Real.log (nceClassifierProb
      (fun x y ↦ Ppi x y / Pneg y) sa sa' false)) (νS.prod νA))
    (hint_outer_f : Integrable (fun sa ↦ dPib sa * (∫ sa', Ppi sa sa' * Real.log
      (nceClassifierProb f sa sa' true) ∂(νS.prod νA) +
      ∫ sa', Pneg sa' * Real.log (nceClassifierProb f sa sa' false) ∂(νS.prod νA))) (νS.prod νA))
    (hint_outer_s : Integrable (fun sa ↦ dPib sa * (∫ sa', Ppi sa sa' * Real.log (nceClassifierProb
      (fun x y ↦ Ppi x y / Pneg y) sa sa' true) ∂(νS.prod νA) + ∫ sa', Pneg sa' * Real.log
      (nceClassifierProb (fun x y ↦ Ppi x y / Pneg y) sa sa' false) ∂(νS.prod νA))) (νS.prod νA)) :
    ncePopulationObjective νS νA dPib Ppi Pneg f ≤
      ncePopulationObjective νS νA dPib Ppi Pneg (fun x y ↦ Ppi x y / Pneg y) := by
  rw [ncePopulationObjective_def, ncePopulationObjective_def]
  refine integral_mono hint_outer_f hint_outer_s fun sa ↦ mul_le_mul_of_nonneg_left ?_ (hdPib_nn sa)
  rw [← integral_add (hint_f1 sa) (hint_f0 sa), ← integral_add (hint_s1 sa) (hint_s0 sa)]
  exact integral_mono ((hint_f1 sa).add (hint_f0 sa)) ((hint_s1 sa).add (hint_s0 sa)) fun sa' ↦
    nce_pointwise_gibbs_le (hPpi_nn sa sa') (hPneg_pos sa') (hf_pos sa sa')

private lemma nceJointCondDensity_isProbDensity [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} {νA : Measure A} {dPib : S × A → ℝ}
    {Ppi : S × A → S × A → ℝ} {f : S × A → S × A → ℝ} (hdPib : IsProbDensity (νS.prod νA) dPib)
    (hPm : Measurable (Function.uncurry Ppi)) (hPp : ∀ sa, IsProbDensity (νS.prod νA) (Ppi sa))
    (hfm : Measurable (Function.uncurry f)) (hf_nn : ∀ sa sa', 0 ≤ f sa sa') :
    Measurable (Function.uncurry (nceJointCondDensity (nceSamplingDist Ppi dPib) f)) ∧
      ∀ sa, IsProbDensity ((νS.prod νA).prod Measure.count)
        (nceJointCondDensity (nceSamplingDist Ppi dPib) f sa) := by
  let ν := νS.prod νA; let qCond := nceSamplingDist Ppi dPib
  have hf' : Measurable (fun p : (S × A) × ((S × A) × Bool) ↦ f p.1 p.2.1) :=
    hfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hmj : Measurable (Function.uncurry (nceJointCondDensity qCond f)) :=
    ((measurable_const.mul (hPm.add (hdPib.measurable.comp measurable_snd))).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (Measurable.ite
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
      (hf'.div (measurable_const.add hf')) (measurable_const.div (measurable_const.add hf')))
  have hnn : ∀ sa p, 0 ≤ nceJointCondDensity qCond f sa p := fun sa p ↦ mul_nonneg (mul_nonneg
    (by norm_num) (add_nonneg ((hPp sa).nonneg p.1) (hdPib.nonneg p.1))) (by
      cases p.2 <;> simp only [nceClassifierProb_true, nceClassifierProb_false]
      · exact div_nonneg zero_le_one (by linarith [hf_nn sa p.1])
      · exact div_nonneg (hf_nn sa p.1) (by linarith [hf_nn sa p.1]))
  refine ⟨hmj, fun sa ↦ isProbDensity_of_lintegral
    (hmj.comp (measurable_const.prodMk measurable_id)) (hnn sa) ?_⟩
  rw [lintegral_prod (fun p ↦ ENNReal.ofReal (nceJointCondDensity qCond f sa p))
    (hmj.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable]
  simp_rw [fun sa' ↦ show ∫⁻ y : Bool, ENNReal.ofReal (nceJointCondDensity qCond f sa (sa', y))
      ∂Measure.count = ENNReal.ofReal (qCond sa sa') from (by
    rw [lintegral_fintype, Fintype.sum_bool]; simp only [Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_add (hnn sa (sa', true)) (hnn sa (sa', false))]
    congr 1; simp only [nceJointCondDensity_apply, nceClassifierProb_true, nceClassifierProb_false]
    field_simp [(by linarith [hf_nn sa sa'] : 1 + f sa sa' ≠ 0)]; ring)]
  have hq1 : ∫ sa', qCond sa sa' ∂ν = 1 := by
    simp only [qCond, nceSamplingDist_apply]
    rw [integral_const_mul, integral_add (hPp sa).integrable hdPib.integrable,
      (hPp sa).integral_eq_one, hdPib.integral_eq_one]; norm_num
  have hq_int : Integrable (qCond sa) ν := (((hPp sa).integrable.add hdPib.integrable).const_mul
    (1 / 2 : ℝ)).congr (Eventually.of_forall fun _ ↦ rfl)
  have h := ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ fun sa' ↦ mul_nonneg
    (by norm_num) (add_nonneg ((hPp sa).nonneg sa') (hdPib.nonneg sa')))
  rw [hq1, ENNReal.ofReal_one] at h; exact h.symm

private lemma nce_condDensityL1Dist_ge [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ}
    {repStar rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)} {Cd : ℝ}
    (hdPib : IsProbDensity (νS.prod νA) dPib) (hNCE : HasNCERegularity dPib Cd)
    (hPe : Ppi = candidateSATransition dPib repStar)
    (hrSm : Measurable repStar.1 ∧ Measurable repStar.2)
    (hrSp : ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib repStar sa))
    (hrm : Measurable rep.1 ∧ Measurable rep.2)
    (hrp : ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib rep sa))
    (hr1 : ∀ sa sa', candidateSATransition dPib rep sa sa' ≤ 1) (sa : S × A) :
    ∫ sa', |Ppi sa sa' - candidateSATransition dPib rep sa sa'| ∂(νS.prod νA) ≤
      (1 + Cd) * condDensityL1Dist ((νS.prod νA).prod Measure.count)
        (nceJointCondDensity (nceSamplingDist Ppi dPib) (nceInnerScore rep))
        (nceJointCondDensity (nceSamplingDist Ppi dPib) (nceInnerScore repStar)) sa := by
  let ν := νS.prod νA; let qCond := nceSamplingDist Ppi dPib
  let f := nceInnerScore rep; let fS := nceInnerScore repStar
  have hPp : ∀ s0, IsProbDensity ν (Ppi s0) := fun s0 ↦ hPe ▸ hrSp s0
  have hPm : Measurable (Function.uncurry Ppi) := hPe ▸
    measurable_uncurry_candidateSATransition hdPib.measurable hrSm.1 hrSm.2
  have hfm : Measurable (Function.uncurry f) := measurable_uncurry_inner hrm.1 hrm.2
  have hfSm : Measurable (Function.uncurry fS) := measurable_uncurry_inner hrSm.1 hrSm.2
  have hdp : ∀ sa', 0 < dPib sa' := fun sa' ↦ lt_of_lt_of_le (by positivity [hNCE.1]) (hNCE.2 sa')
  have hfnn : ∀ sa sa', 0 ≤ f sa sa' := inner_nonneg_of_prob hdp hrp
  have hfSnn : ∀ sa sa', 0 ≤ fS sa sa' := inner_nonneg_of_prob hdp hrSp
  have hpf := (nceJointCondDensity_isProbDensity hdPib hPm hPp hfm hfnn).2 sa
  have hps := (nceJointCondDensity_isProbDensity hdPib hPm hPp hfSm hfSnn).2 sa
  have hL1 : condDensityL1Dist (ν.prod Measure.count) (nceJointCondDensity qCond f)
      (nceJointCondDensity qCond fS) sa =
      ∫ sa', |Ppi sa sa' - candidateSATransition dPib rep sa sa'| / (1 + f sa sa') ∂ν := by
    rw [condDensityL1Dist_apply, integral_prod (fun p ↦ |nceJointCondDensity qCond f sa p -
      nceJointCondDensity qCond fS sa p|) (hpf.integrable.sub hps.integrable).abs]
    refine integral_congr_ae (ae_of_all _ fun sa' ↦ ?_)
    dsimp only; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    have h1f : 0 < 1 + f sa sa' := by linarith [hfnn sa sa']
    have h1s : 0 < 1 + fS sa sa' := by linarith [hfSnn sa sa']
    have hqn : 0 ≤ qCond sa sa' :=
      mul_nonneg (by norm_num) (add_nonneg ((hPp sa).nonneg sa') (hdp sa').le)
    have hdt : nceClassifierProb f sa sa' true - nceClassifierProb fS sa sa' true =
        -(1 / (1 + f sa sa') - 1 / (1 + fS sa sa')) := by
      simp only [nceClassifierProb_true]; field_simp [h1f.ne', h1s.ne']; ring
    have hsum : |nceJointCondDensity qCond f sa (sa', true) - nceJointCondDensity qCond fS sa
        (sa', true)| + |nceJointCondDensity qCond f sa (sa', false) - nceJointCondDensity qCond
        fS sa (sa', false)| = 2 * qCond sa sa' * |1 / (1 + f sa sa') - 1 / (1 + fS sa sa')| := by
      simp only [nceJointCondDensity_apply, ← mul_sub, abs_mul, abs_of_nonneg hqn, hdt,
        nceClassifierProb_false, abs_neg]; ring
    have h1f' : 1 + ⟪rep.1 sa, rep.2 sa'⟫_ℝ ≠ 0 := h1f.ne'
    have h1s' : 1 + ⟪repStar.1 sa, repStar.2 sa'⟫_ℝ ≠ 0 := h1s.ne'
    have hr : 2 * qCond sa sa' * (1 / (1 + f sa sa') - 1 / (1 + fS sa sa')) =
        (Ppi sa sa' - candidateSATransition dPib rep sa sa') / (1 + f sa sa') := by
      simp only [qCond, nceSamplingDist_apply, hPe, candidateSATransition_apply, f, fS,
        nceInnerScore_apply]; field_simp [h1f', h1s', (hdp sa').ne']; ring
    rw [hsum, ← abs_of_nonneg (mul_nonneg (by norm_num) hqn), ← abs_mul, hr, abs_div,
      abs_of_pos h1f]
  have hil := ((hPp sa).integrable.sub (hrp sa).integrable).abs
  have hir : Integrable (fun sa' ↦ |Ppi sa sa' - candidateSATransition dPib rep sa sa'| /
      (1 + f sa sa')) ν := hil.mono' ((continuous_abs.measurable.comp ((hPp sa).measurable.sub
      (hrp sa).measurable)).div (measurable_const.add (hfm.comp
      (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      (Eventually.of_forall fun sa' ↦ by
        simp only [Real.norm_eq_abs, Pi.sub_apply, abs_div, abs_abs,
          abs_of_pos (by linarith [hfnn sa sa'] : 0 < 1 + f sa sa')]
        exact div_le_self (abs_nonneg _) (by linarith [hfnn sa sa']))
  rw [hL1, ← integral_const_mul]; refine integral_mono hil (hir.const_mul (1 + Cd)) fun sa' ↦ ?_
  have hfCd : f sa sa' ≤ Cd := ((div_le_div_of_nonneg_right (by simpa [f] using hr1 sa sa')
    (hdp sa').le).trans_eq' (by dsimp [f]; rw [nceInnerScore_apply]
                                field_simp [(hdp sa').ne'])).trans
    ((one_div_le_one_div_of_le (by positivity [hNCE.1]) (hNCE.2 sa')).trans_eq
      (one_div_one_div Cd))
  have h1f : 0 < 1 + f sa sa' := by linarith [hfnn sa sa']
  calc |Ppi sa sa' - candidateSATransition dPib rep sa sa'| = (1 + f sa sa') * (|Ppi sa sa' -
      candidateSATransition dPib rep sa sa'| / (1 + f sa sa')) := by field_simp [h1f.ne']
    _ ≤ (1 + Cd) * (|Ppi sa sa' - candidateSATransition dPib rep sa sa'| / (1 + f sa sa')) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (abs_nonneg _) h1f.le)

private lemma ae_pos_of_joint_law {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (S × A)}
    {dPib : S × A → ℝ} {fStar : (S × A) → ((S × A) × Bool) → ℝ}
    (hf_m : Measurable (Function.uncurry fStar)) (hf_nn : ∀ sa p, 0 ≤ fStar sa p) {N : ℕ}
    {saSeq : ℕ → Ω → S × A} {saNextSeq : ℕ → Ω → S × A} {ySeq : ℕ → Ω → Bool}
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (saSeq i ω, (saNextSeq i ω, ySeq i ω))))
    (hlaw : ∀ i < N, ∀ h : (S × A) × ((S × A) × Bool) → ℝ, Measurable h → (∀ z, 0 ≤ h z) →
      (∃ B, ∀ z, h z ≤ B) → ∫ ω, h (saSeq i ω, (saNextSeq i ω, ySeq i ω)) ∂P =
        ∫ sa, (∫ p, h (sa, p) * fStar sa p ∂(ν.prod Measure.count)) ∂(densityMeasure ν dPib)) :
    ∀ᵐ ω ∂P, ∀ i < N, 0 < fStar (saSeq i ω) (saNextSeq i ω, ySeq i ω) := by
  have hi : ∀ i < N, ∀ᵐ ω ∂P, 0 < fStar (saSeq i ω) (saNextSeq i ω, ySeq i ω) := fun i hi ↦ by
    let h0 : (S × A) × ((S × A) × Bool) → ℝ := fun z ↦ if fStar z.1 z.2 = 0 then 1 else 0
    have hm : Measurable h0 := Measurable.ite (measurableSet_eq_fun hf_m (measurable_const :
      Measurable (fun _ ↦ (0 : ℝ)))) measurable_const measurable_const
    have hnn : ∀ z, 0 ≤ h0 z := fun z ↦ by dsimp [h0]; split_ifs <;> norm_num
    have hint : ∫ ω, h0 (saSeq i ω, (saNextSeq i ω, ySeq i ω)) ∂P = 0 := by
      rw [hlaw i hi h0 hm hnn ⟨1, fun z ↦ by dsimp [h0]; split_ifs <;> norm_num⟩]
      simp_rw [fun sa p ↦ show h0 (sa, p) * fStar sa p = 0 from
        (by dsimp [h0]; split_ifs with hz <;> simp [hz]), integral_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ hnn _)
      (Integrable.of_bound (hm.comp (hXY_meas i hi)).aestronglyMeasurable 1 (Eventually.of_forall
        fun _ ↦ by rw [Real.norm_eq_abs]; dsimp [h0]; split_ifs <;> norm_num))).mp hint
    refine hae.mono fun ω hω ↦ lt_of_le_of_ne (hf_nn _ _) fun hz ↦ ?_
    dsimp [h0] at hω; split_ifs at hω with hne <;> [norm_num at hω; exact hne hz.symm]
  rw [ae_all_iff]; intro i; by_cases hiN : i < N
  · exact (hi i hiN).mono fun _ hω _ ↦ hω
  · exact Eventually.of_forall fun _ hbad ↦ False.elim (hiN hbad)

section NCEPAC
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {dPib : S × A → ℝ} {Ppi : S × A → S × A → ℝ}
  {F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d))}
  {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)} {Cd : ℝ}

/-- **PAC representation learning error bound for NCE (`thm:NCE_learning_error`)**:
conditional MLE under `HasNCERegularity` and $\hat{P}^\pi \le 1$ achieves $L^1$ error
$\le 2\sqrt{2}(1 + C_d)\sqrt{\log(|F|/\delta)/N}$ with probability $\ge 1 - \delta$. -/
theorem nce_learning_error {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    (hdPib : IsProbDensity (νS.prod νA) dPib) (hF : IsRealizableFamily νS νA dPib F repStar)
    (hPpi_eq : Ppi = candidateSATransition dPib repStar) (hNCE : HasNCERegularity dPib Cd)
    (hPhat_le_one : ∀ rep ∈ F, ∀ sa sa', candidateSATransition dPib rep sa sa' ≤ 1) {N : ℕ}
    (hN : 0 < N) {saSeq : ℕ → Ω → S × A} {saNextSeq : ℕ → Ω → S × A} {ySeq : ℕ → Ω → Bool}
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (saSeq i ω, (saNextSeq i ω, ySeq i ω))))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (saSeq i ω, (saNextSeq i ω, ySeq i ω))) P)
    (hlaw : ∀ i < N, ∀ h : (S × A) × ((S × A) × Bool) → ℝ, Measurable h → (∀ z, 0 ≤ h z) →
      (∃ B, ∀ z, h z ≤ B) → ∫ ω, h (saSeq i ω, (saNextSeq i ω, ySeq i ω)) ∂P =
        ∫ sa, (∫ p, h (sa, p) * nceJointCondDensity (nceSamplingDist Ppi dPib)
          (nceInnerScore repStar) sa p ∂((νS.prod νA).prod Measure.count))
          ∂(densityMeasure (νS.prod νA) dPib))
    {repHat : Ω → (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hrepHat_mem : ∀ ω, repHat ω ∈ F)
    (hfHat_pos : ∀ᵐ ω ∂P, ∀ i < N,
      0 < nceClassifierProb (nceInnerScore (repHat ω)) (saSeq i ω) (saNextSeq i ω) (ySeq i ω))
    (hlog_mle : ∀ᵐ ω ∂P, ∀ rep ∈ F, ∑ i ∈ Finset.range N, Real.log (nceClassifierProb
      (nceInnerScore rep) (saSeq i ω) (saNextSeq i ω) (ySeq i ω)) ≤ ∑ i ∈ Finset.range N,
      Real.log (nceClassifierProb
        (nceInnerScore (repHat ω)) (saSeq i ω) (saNextSeq i ω) (ySeq i ω)))
    {δ : ℝ} (hδ : 0 < δ) : 1 - δ ≤ P.real {ω | ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' -
      candidateSATransition dPib (repHat ω) sa sa'| ∂(νS.prod νA)) ∂(νS.prod νA) ≤
      2 * Real.sqrt 2 * (1 + Cd) * Real.sqrt (Real.log ((F.card : ℝ) / δ) / (N : ℝ))} := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  let ν := νS.prod νA; let μX := densityMeasure ν dPib; have := hdPib.isProbabilityMeasure
  let qC := nceSamplingDist Ppi dPib
  have hPp : ∀ sa, IsProbDensity ν (Ppi sa) := fun sa ↦ hPpi_eq ▸ (hF.2 repStar hF.1).2.2 sa
  have hPm := hPpi_eq ▸ measurable_uncurry_candidateSATransition hdPib.measurable
    (hF.2 repStar hF.1).1 (hF.2 repStar hF.1).2.1
  let toJ : ((S × A → FeatureVec d) × (S × A → FeatureVec d)) → (S × A) → ((S × A) × Bool) → ℝ :=
    fun r ↦ nceJointCondDensity qC (nceInnerScore r)
  let Fmle := F.image toJ; let fSJ := toJ repStar; let fHJ : Ω → _ := fun ω ↦ toJ (repHat ω)
  have hfSm : fSJ ∈ Fmle := Finset.mem_image_of_mem toJ hF.1
  have hdp : ∀ sa', 0 < dPib sa' := fun sa' ↦ lt_of_lt_of_le (by positivity [hNCE.1]) (hNCE.2 sa')
  have hjp : ∀ r ∈ F, Measurable (Function.uncurry (toJ r)) ∧
      ∀ sa, IsProbDensity (ν.prod Measure.count) (toJ r sa) := fun r hr ↦
    nceJointCondDensity_isProbDensity hdPib hPm hPp (measurable_uncurry_inner (hF.2 r hr).1
      (hF.2 r hr).2.1) (inner_nonneg_of_prob hdp (hF.2 r hr).2.2)
  have hFm : ∀ g ∈ Fmle, Measurable (Function.uncurry g) := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨r, hr, rfl⟩; exact (hjp r hr).1
  have hFnn : ∀ g ∈ Fmle, ∀ sa p, 0 ≤ g sa p := fun g hg sa p ↦ by
    rcases Finset.mem_image.mp hg with ⟨r, hr, rfl⟩; exact ((hjp r hr).2 sa).nonneg p
  have hFone : ∀ g ∈ Fmle, ∀ sa, ∫ p, g sa p ∂(ν.prod Measure.count) = 1 := fun g hg sa ↦ by
    rcases Finset.mem_image.mp hg with ⟨r, hr, rfl⟩; exact ((hjp r hr).2 sa).integral_eq_one
  have hqp : ∀ sa sa', 0 < qC sa sa' := fun sa sa' ↦ by
    dsimp [qC]; rw [nceSamplingDist_apply]
    exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos ((hPp sa).nonneg sa') (hdp sa'))
  have hs_pos := ae_pos_of_joint_law (hFm fSJ hfSm) (hFnn fSJ hfSm) hXY_meas hlaw
  have hh_pos : ∀ᵐ ω ∂P, ∀ i < N, 0 < fHJ ω (saSeq i ω) (saNextSeq i ω, ySeq i ω) :=
    hfHat_pos.mono fun ω hω i hi ↦ mul_pos (hqp _ _) (hω i hi)
  have hlog : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N, Real.log (fSJ (saSeq i ω) (saNextSeq i ω, ySeq i ω))
      ≤ ∑ i ∈ Finset.range N, Real.log (fHJ ω (saSeq i ω) (saNextSeq i ω, ySeq i ω)) := by
    filter_upwards [hs_pos, hfHat_pos, hlog_mle] with ω hs hp hm
    have hsp (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (hpos : ∀ i < N, 0 <
        nceClassifierProb (nceInnerScore rep) (saSeq i ω) (saNextSeq i ω) (ySeq i ω)) :
        ∑ i ∈ Finset.range N, Real.log (toJ rep (saSeq i ω) (saNextSeq i ω, ySeq i ω)) =
        ∑ i ∈ Finset.range N, Real.log (qC (saSeq i ω) (saNextSeq i ω)) + ∑ i ∈ Finset.range N,
        Real.log (nceClassifierProb (nceInnerScore rep) (saSeq i ω) (saNextSeq i ω) (ySeq i ω)) :=
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i hi ↦ by
        dsimp [toJ]; rw [nceJointCondDensity_apply, Real.log_mul (hqp _ _).ne'
          (hpos i (Finset.mem_range.mp hi)).ne'])).symm
    rw [hsp repStar (fun i hi ↦ pos_of_mul_pos_right (hs i hi) (hqp _ _).le), hsp (repHat ω) hp]
    linarith [hm repStar hF.1]
  have hpac := pac_mle_iid_log hN hδ hXY_meas hindep hFm hFnn hFone (hFm fSJ hfSm)
    (hFnn fSJ hfSm) (hFone fSJ hfSm) hlaw (fun ω ↦ Finset.mem_image_of_mem toJ (hrepHat_mem ω))
    hh_pos hlog
  refine hpac.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hrm := hF.2 (repHat ω) (hrepHat_mem ω); have hrsm := hF.2 repStar hF.1
  let g : S × A → ℝ := fun sa ↦
    ∫ sa', |Ppi sa sa' - candidateSATransition dPib (repHat ω) sa sa'| ∂ν
  let dJ : S × A → ℝ := condDensityL1Dist (ν.prod Measure.count) (fHJ ω) fSJ
  have hgm : Measurable g := ((continuous_abs.measurable.comp (hPm.sub
    (measurable_uncurry_candidateSATransition hdPib.measurable hrm.1
      hrm.2.1))).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hgb : ∀ sa, |g sa| ≤ 2 := fun sa ↦ (abs_of_nonneg (integral_nonneg fun _ ↦
    abs_nonneg _)).trans_le (l1_diff_prob_le_two (hPp sa).integrable (hrm.2.2 sa).integrable
    (hPp sa).nonneg (hrm.2.2 sa).nonneg (hPp sa).integral_eq_one (hrm.2.2 sa).integral_eq_one)
  have hdJm : Measurable dJ := measurable_condDensityL1Dist (ν := ν.prod Measure.count)
    (hFm (fHJ ω) (Finset.mem_image_of_mem toJ (hrepHat_mem ω))) (hFm fSJ hfSm)
  have hdJb : ∀ sa, |dJ sa| ≤ 2 := fun sa ↦ by
    have p1 := (hjp (repHat ω) (hrepHat_mem ω)).2 sa; have p2 := (hjp repStar hF.1).2 sa
    dsimp only [dJ]; rw [abs_of_nonneg (condDensityL1Dist_nonneg _ _ _ sa), condDensityL1Dist_apply]
    exact l1_diff_prob_le_two p1.integrable p2.integrable p1.nonneg p2.nonneg
      p1.integral_eq_one p2.integral_eq_one
  have hgsq : ∀ sa, g sa ^ 2 ≤ (1 + Cd) ^ 2 * dJ sa ^ 2 := fun sa ↦ by
    have hg0 : 0 ≤ g sa := integral_nonneg fun _ ↦ abs_nonneg _
    have hd0 : 0 ≤ (1 + Cd) * dJ sa := mul_nonneg (by linarith [hNCE.1])
      (condDensityL1Dist_nonneg (ν.prod Measure.count) (fHJ ω) fSJ sa)
    exact (sq_le_sq' (by linarith) (nce_condDensityL1Dist_ge hdPib hNCE hPpi_eq
      ⟨hrsm.1, hrsm.2.1⟩ hrsm.2.2 ⟨hrm.1, hrm.2.1⟩ hrm.2.2
      (hPhat_le_one (repHat ω) (hrepHat_mem ω)) sa)).trans_eq (by ring)
  have hsqi : ∀ φ : S × A → ℝ, Measurable φ → (∀ x, |φ x| ≤ 2) →
      Integrable (fun x ↦ φ x ^ 2) μX := fun φ hm hb ↦ Integrable.of_mem_Icc 0 4
    (hm.pow_const 2).aemeasurable (Eventually.of_forall fun x ↦ ⟨sq_nonneg _, (sq_abs (φ x) ▸
      sq_le_sq' (by linarith [abs_nonneg (φ x)]) (hb x)).trans_eq (by norm_num)⟩)
  have hlnn : 0 ≤ Real.log ((F.card : ℝ) / δ) / (N : ℝ) := div_nonneg (Real.log_pos ((one_lt_div
    hδ).mpr (by linarith [(show (1 : ℝ) ≤ F.card from by
      exact_mod_cast Finset.card_pos.mpr ⟨repStar, hF.1⟩)]))).le (Nat.cast_nonneg N)
  have hcs : (∫ sa, g sa ∂μX) ^ 2 ≤ ∫ sa, g sa ^ 2 ∂μX := by
    simpa using TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (MemLp.of_bound
      hgm.aestronglyMeasurable 2 (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hgb x)) (memLp_const (μ := μX) (1 : ℝ))
  have hbd : (∫ sa, g sa ∂μX) ^ 2 ≤
      (2 * Real.sqrt 2 * (1 + Cd) * Real.sqrt (Real.log ((F.card : ℝ) / δ) / (N : ℝ))) ^ 2 :=
    calc (∫ sa, g sa ∂μX) ^ 2 ≤ ∫ sa, g sa ^ 2 ∂μX := hcs
      _ ≤ ∫ sa, (1 + Cd) ^ 2 * dJ sa ^ 2 ∂μX := integral_mono (hsqi g hgm hgb)
          ((hsqi dJ hdJm hdJb).const_mul _) hgsq
      _ = (1 + Cd) ^ 2 * ∫ sa, dJ sa ^ 2 ∂μX := integral_const_mul _ _
      _ ≤ (1 + Cd) ^ 2 * (8 * Real.log ((Fmle.card : ℝ) / δ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hω (sq_nonneg _)
      _ ≤ (1 + Cd) ^ 2 * (8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (log_card_image_div_le toJ hF.1 hδ) (by norm_num)) (Nat.cast_nonneg N)) (sq_nonneg _)
      _ = (2 * Real.sqrt 2 * (1 + Cd) * Real.sqrt (Real.log ((F.card : ℝ) / δ) / (N : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hlnn]; ring
  rw [(integral_densityMeasure hdPib.measurable hdPib.nonneg g).symm]
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (by positivity [hNCE.1])).mp hbd

/-- **Discrete `Measure.count` specialization of `nce_learning_error`**. -/
theorem nce_learning_error_count [Countable S] [Countable A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (hdPib : IsProbDensity (Measure.count.prod Measure.count) dPib)
    (hF : IsRealizableFamily Measure.count Measure.count dPib F repStar)
    (hPpi_eq : Ppi = candidateSATransition dPib repStar) (hNCE : HasNCERegularity dPib Cd)
    {N : ℕ} (hN : 0 < N) {saSeq : ℕ → Ω → S × A} {saNextSeq : ℕ → Ω → S × A} {ySeq : ℕ → Ω → Bool}
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (saSeq i ω, (saNextSeq i ω, ySeq i ω))))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (saSeq i ω, (saNextSeq i ω, ySeq i ω))) P)
    (hlaw : ∀ i < N, ∀ h : (S × A) × ((S × A) × Bool) → ℝ, Measurable h → (∀ z, 0 ≤ h z) →
      (∃ B, ∀ z, h z ≤ B) → ∫ ω, h (saSeq i ω, (saNextSeq i ω, ySeq i ω)) ∂P =
        ∫ sa, (∫ p, h (sa, p) * nceJointCondDensity (nceSamplingDist Ppi dPib)
          (nceInnerScore repStar) sa p ∂((Measure.count.prod Measure.count).prod Measure.count))
          ∂(densityMeasure (Measure.count.prod Measure.count) dPib))
    {repHat : Ω → (S × A → FeatureVec d) × (S × A → FeatureVec d)} (hrepHat_mem : ∀ ω, repHat ω ∈ F)
    (hfHat_pos : ∀ᵐ ω ∂P, ∀ i < N,
      0 < nceClassifierProb (nceInnerScore (repHat ω)) (saSeq i ω) (saNextSeq i ω) (ySeq i ω))
    (hlog_mle : ∀ᵐ ω ∂P, ∀ rep ∈ F, ∑ i ∈ Finset.range N, Real.log (nceClassifierProb
      (nceInnerScore rep) (saSeq i ω) (saNextSeq i ω) (ySeq i ω)) ≤ ∑ i ∈ Finset.range N,
      Real.log (nceClassifierProb
        (nceInnerScore (repHat ω)) (saSeq i ω) (saNextSeq i ω) (ySeq i ω)))
    {δ : ℝ} (hδ : 0 < δ) : 1 - δ ≤ P.real {ω | ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' -
      candidateSATransition dPib (repHat ω) sa sa'| ∂(Measure.count.prod Measure.count))
        ∂(Measure.count.prod Measure.count) ≤
      2 * Real.sqrt 2 * (1 + Cd) * Real.sqrt (Real.log ((F.card : ℝ) / δ) / (N : ℝ))} :=
  nce_learning_error hdPib hF hPpi_eq hNCE
    (fun rep hrep sa ↦ isProbDensity_le_one_of_count_prod ((hF.2 rep hrep).2.2 sa))
    hN hXY_meas hindep hlaw hrepHat_mem hfHat_pos hlog_mle hδ

end NCEPAC
end NCE
end Papers.arxiv_2410_17538
