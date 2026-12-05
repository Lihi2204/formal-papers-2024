module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15930.SensitivityMoments

/-!
# Short-Time Increment Estimates for Pathwise Sensitivities

Formalizes Lemma 2 (`\label{lemma:short_time}`, `SDE_analysis.tex:305-329`) of Michael B. Giles,
*Strong convergence of path sensitivities* (`arXiv:2411.15930v1`), proved unconditionally under
standard Lean axioms:
* `Papers.«arxiv-2411.15930».sensitivitySDE_rpow_sSup_sub_le`: uniform $O((t - t_0)^{p/2})$
  running-supremum increment bound
  $\mathbb{E}[\sup_{t_0 \le s \le t} |\dot{S}_s - \dot{S}_{t_0}|^p] \le c_p^{(2)} (t - t_0)^{p/2}$
  for all $0 \le t_0 \le t \le T$.
* `Papers.«arxiv-2411.15930».sensitivitySDE_rpow_sub_le`: uniform $O((t - t_0)^{p/2})$ pointwise
  increment bound $\mathbb{E}[|\dot{S}_t - \dot{S}_{t_0}|^p] \le c_p^{(2)} (t - t_0)^{p/2}$ for all
  $0 \le t_0 \le t \le T$.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 2 Lemma 2 (`\label{lemma:short_time}`, `SDE_analysis.tex:305-329`):
    `sensitivitySDE_rpow_sSup_sub_le`, `sensitivitySDE_rpow_sub_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

private def clampedRatIccInc (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

private lemma clampedRatIccInc_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatIccInc t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRatIccInc_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatIccInc t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatIccInc t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatIccInc]
    rw [NNReal.coe_max, NNReal.coe_min, Real.coe_toNNReal']
    rcases le_total (q : ℝ) 0 with hq0 | hq0
    · have ht0 : (0 : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_nonneg t₀
      have ht : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      rw [max_eq_right hq0, min_eq_right ht, min_eq_right (hq0.trans ht),
        max_eq_left ht0, max_eq_left (hq0.trans ht0)]
    · rw [max_eq_left hq0]
  have hs_ge : (t₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1
  have hs_le : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
  rw [hr_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 : (s : ℝ) - δ < min (t : ℝ) (q : ℝ) := lt_min (by linarith) hq_gt
    linarith [le_max_right (t₀ : ℝ) (min (t : ℝ) (q : ℝ))]
  · have h2 : max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) < (s : ℝ) + δ :=
      max_lt (by linarith) ((min_le_right _ _).trans_lt hq_lt)
    linarith

private lemma aestronglyMeasurable_sSup_Icc_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ_adap : ∀ s ∈ Set.Icc t₀ t, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) P := by
  have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) =ᵐ[P]
      fun ω ↦ ⨆ q : ℚ, Z (clampedRatIccInc t₀ t q) ω := by
    filter_upwards [hZ_cont] with ω hω
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatIccInc_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      have hle_sup : Z (clampedRatIccInc t₀ t q) ω ≤
          ⨆ q' : ℚ, Z (clampedRatIccInc t₀ t q') ω :=
        le_ciSup
          ⟨sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t), by
            rintro _ ⟨q', rfl⟩
            exact le_csSup (isCompact_Icc.image hω).bddAbove
              ⟨clampedRatIccInc t₀ t q', clampedRatIccInc_mem_Icc ht q', rfl⟩⟩ q
      linarith
    · refine ciSup_le fun q ↦ ?_
      exact le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨clampedRatIccInc t₀ t q, clampedRatIccInc_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_adap (clampedRatIccInc t₀ t q) (clampedRatIccInc_mem_Icc ht q)).mono
    (ℱ.le _)).measurable

private lemma isStronglyPredictable_ite_gt_const_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t₀ : ℝ≥0) {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ t₀] f) :
    IsStronglyPredictable ℱ (fun s ω ↦ if t₀ < s then f ω else 0) := by
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ if t₀ < s then f ω else 0
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hIoi_univ : MeasurableSet (Set.Ioi t₀ ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod MeasurableSet.univ
  refine Measurable.stronglyMeasurable fun S hS ↦ ?_
  have hIoi_S : MeasurableSet (Set.Ioi t₀ ×ˢ (f ⁻¹' S)) :=
    measurableSet_predictable_Ioi_prod (hf.measurable hS)
  by_cases h0 : (0 : ℝ) ∈ S
  · have hpre : Function.uncurry B ⁻¹' S =
        (Set.Ioi t₀ ×ˢ (f ⁻¹' S)) ∪ (Set.Ioi t₀ ×ˢ (Set.univ : Set Ω))ᶜ := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Function.uncurry, B, Set.mem_union, Set.mem_prod,
        Set.mem_Ioi, Set.mem_compl_iff, Set.mem_univ, and_true]
      by_cases hs : t₀ < s <;> simp [hs, h0]
    rw [hpre]
    exact hIoi_S.union hIoi_univ.compl
  · have hpre : Function.uncurry B ⁻¹' S = Set.Ioi t₀ ×ˢ (f ⁻¹' S) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Function.uncurry, B, Set.mem_prod, Set.mem_Ioi]
      by_cases hs : t₀ < s <;> simp [hs, h0]
    rw [hpre]
    exact hIoi_S

private lemma integrable_rpow_of_memLp_nonneg_inc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma memLp_eval_of_memLp_sSup_Icc_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t ∈ Set.Icc 0 T)
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {p : ℝ} (hM_lp : MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) :
    MemLp (X t) (ENNReal.ofReal p) P := by
  refine hM_lp.mono ((hX_adap t).mono (ℱ.le t)).aestronglyMeasurable ?_
  filter_upwards [hX_cont] with ω hcω
  have hle : |X t ω| ≤ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩
  change ‖X t ω‖ ≤ ‖sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]
  exact hle

private theorem sensitivity_coeff_sSup_bound_inc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S dS : ℝ≥0 → Ω → ℝ} (hc_dS : ∀ᵐ ω ∂P, Continuous (fun t ↦ dS t ω))
    {f f' : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x y| ≤ L) (hf' : ∀ x y, |f' x y| ≤ L) (θ : ℝ) (t₀ T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |f θ (S s ω) + f' θ (S s ω) * dS s ω| ≤
        (L + L * |dS t₀ ω|) + L * sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) := by
  filter_upwards [hc_dS] with ω hcω s hs
  have hsup_ge : |dS s ω - dS t₀ ω| ≤
      sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) :=
    le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
      ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
  have hdS_split : |dS s ω| ≤ |dS t₀ ω| + |dS s ω - dS t₀ ω| := by
    simpa using abs_add_le (dS t₀ ω) (dS s ω - dS t₀ ω)
  calc |f θ (S s ω) + f' θ (S s ω) * dS s ω|
      ≤ |f θ (S s ω)| + |f' θ (S s ω)| * |dS s ω| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
    _ ≤ L + L * |dS s ω| :=
        add_le_add (hf _ _) (mul_le_mul_of_nonneg_right (hf' _ _) (abs_nonneg _))
    _ ≤ L + L * (|dS t₀ ω| + sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s)) :=
        add_le_add (le_refl L)
          (mul_le_mul_of_nonneg_left (hdS_split.trans (add_le_add (le_refl _) hsup_ge)) hL)
    _ = (L + L * |dS t₀ ω|) + L * sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) := by ring

end PrivateHelpers

section PublicTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Lemma 2 (running-supremum short-time increment bound)** (`\label{lemma:short_time}`,
`SDE_analysis.tex:305-329`): for any time horizon $T \ge 0$, $p \ge 2$, and $\dot{S}_0 \in L^p(P)$,
there exists $c_p^{(2)} \ge 0$ (independent of $t_0, t$) such that for all $0 \le t_0 \le t \le T$,
$$\mathbb{E}\left[\sup_{t_0 \le s \le t} |\dot{S}_s - \dot{S}_{t_0}|^p\right]
  \le c_p^{(2)} (t - t_0)^{p / 2}.$$ -/
theorem sensitivitySDE_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p) (hdS₀_lp : MemLp dS₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, (sSup ((fun s ↦ |dS s ω - dS t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp2_ge : 1 ≤ p / 2 := by linarith
  have hp2_pos : 0 < p / 2 := half_pos hp0
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨hM_lp, c₁, hc₁_nn, hc₁_bound⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS hp hdS₀_lp T
  let M : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |dS u ω|) '' Set.Icc 0 T)
  have hM_nn_ae : 0 ≤ᵐ[P] M := hdS.ae_continuous.mono fun ω hcω ↦
    (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcω.abs).bddAbove
      ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩)
  have hM_pow_int : Integrable (fun ω ↦ M ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_inc hp0 hM_nn_ae hM_lp
  let E_A : ℝ := (2 : ℝ) ^ (p - 1) * (L_a ^ p + L_a ^ p * c₁)
  let E_B : ℝ := (2 : ℝ) ^ (p - 1) * (L_b ^ p + L_b ^ p * c₁)
  have hLa := hcoeff.L_a_nonneg
  have hLb := hcoeff.L_b_nonneg
  have hEA_nn : 0 ≤ E_A := by positivity
  have hEB_nn : 0 ≤ E_B := by positivity
  let c₂ : ℝ :=
    (5 : ℝ) ^ (p - 1) * ((T : ℝ) ^ (p / 2) * E_A + brownianBdgConst p * E_B) *
      Real.exp ((5 : ℝ) ^ (p - 1) *
        ((T : ℝ) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) *
        (T : ℝ))
  have hbdg_nn : 0 ≤ brownianBdgConst p := (brownianBdgConst_pos (one_lt_two.trans_le hp)).le
  have hc₂_nn : 0 ≤ c₂ := by positivity
  refine ⟨c₂, hc₂_nn, fun t₀ t ht₀t htT ↦ ?_⟩
  have ht₀T : t₀ ≤ T := ht₀t.trans htT
  have ht₀_mem : t₀ ∈ Set.Icc 0 T := ⟨(zero_le : (0 : ℝ≥0) ≤ t₀), ht₀T⟩
  let f_A : Ω → ℝ := fun ω ↦ L_a + L_a * |dS t₀ ω|
  let A_loc : ℝ≥0 → Ω → ℝ := fun _ ω ↦ f_A ω
  let f_B : Ω → ℝ := fun ω ↦ L_b + L_b * |dS t₀ ω|
  let B_loc : ℝ≥0 → Ω → ℝ := fun s ω ↦ if t₀ < s then f_B ω else 0
  have hfB_meas : StronglyMeasurable[ℱ t₀] f_B :=
    stronglyMeasurable_const.add (stronglyMeasurable_const.mul (hdS.stronglyAdapted t₀).norm)
  have hB_pred : IsStronglyPredictable ℱ B_loc :=
    isStronglyPredictable_ite_gt_const_inc t₀ hfB_meas
  have h_abs_t₀ : ∀ᵐ ω ∂P, |dS t₀ ω| ≤ M ω :=
    hdS.ae_continuous.mono fun ω hcω ↦
      le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t₀, ht₀_mem, rfl⟩
  have hdSt₀_lp : MemLp (dS t₀) (ENNReal.ofReal p) P := by
    refine hM_lp.mono ((hdS.stronglyAdapted t₀).mono (ℱ.le t₀)).aestronglyMeasurable ?_
    filter_upwards [h_abs_t₀] with ω hle
    change ‖dS t₀ ω‖ ≤ ‖M ω‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]
    exact hle
  have haffine_bound : ∀ {L : ℝ}, 0 ≤ L →
      Integrable (fun ω ↦ |(L + L * |dS t₀ ω|)| ^ p) P ∧
      ∫ ω, |(L + L * |dS t₀ ω|)| ^ p ∂P ≤ (2 : ℝ) ^ (p - 1) * (L ^ p + L ^ p * c₁) := by
    intro L hL
    have hflp : MemLp (fun ω ↦ L + L * |dS t₀ ω|) (ENNReal.ofReal p) P :=
      (memLp_const L).add (hdSt₀_lp.norm.const_mul L)
    have hfpow : Integrable (fun ω ↦ |(L + L * |dS t₀ ω|)| ^ p) P := by
      refine (hflp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
    have hpt : ∀ᵐ ω ∂P, |(L + L * |dS t₀ ω|)| ^ p ≤
        (2 : ℝ) ^ (p - 1) * (L ^ p + L ^ p * M ω ^ p) := by
      filter_upwards [h_abs_t₀] with ω hle
      rw [abs_of_nonneg (by positivity)]
      calc (L + L * |dS t₀ ω|) ^ p
          ≤ (2 : ℝ) ^ (p - 1) * (L ^ p + (L * |dS t₀ ω|) ^ p) :=
            rpow_add2_le hL (mul_nonneg hL (abs_nonneg _)) hp1
        _ = (2 : ℝ) ^ (p - 1) * (L ^ p + L ^ p * |dS t₀ ω| ^ p) := by
            rw [Real.mul_rpow hL (abs_nonneg _)]
        _ ≤ (2 : ℝ) ^ (p - 1) * (L ^ p + L ^ p * M ω ^ p) := by gcongr
    refine ⟨hfpow, ?_⟩
    calc ∫ ω, |(L + L * |dS t₀ ω|)| ^ p ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (L ^ p + L ^ p * M ω ^ p) ∂P :=
          integral_mono_ae hfpow
            (((integrable_const (L ^ p)).add (hM_pow_int.const_mul (L ^ p))).const_mul _) hpt
      _ = (2 : ℝ) ^ (p - 1) * (L ^ p + L ^ p * ∫ ω, M ω ^ p ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hM_pow_int.const_mul _),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      _ ≤ (2 : ℝ) ^ (p - 1) * (L ^ p + L ^ p * c₁) := by gcongr
  obtain ⟨hfA_pow_int, hEA_bound⟩ := haffine_bound hLa
  obtain ⟨hfB_pow_int, hEB_bound⟩ := haffine_bound hLb
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A_loc z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    simpa [A_loc, f_A] using (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hfA_pow_int
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B_loc z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hfB_pow_int).mono'
      (((hB_pred.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    dsimp [B_loc]
    split_ifs <;> simp [f_B, Real.zero_rpow hp0.ne', Real.rpow_nonneg (abs_nonneg _) p]
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |da θ (S s ω) + a' θ (S s ω) * dS s ω| ≤
        A_loc s ω + L_a * sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) :=
    sensitivity_coeff_sSup_bound_inc hdS.ae_continuous hLa
      hcoeff.abs_da_le hcoeff.abs_a'_le θ t₀ T
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |db θ (S s ω) + b' θ (S s ω) * dS s ω| ≤
        B_loc s ω + L_b * sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) := by
    refine (sensitivity_coeff_sSup_bound_inc (S := S) hdS.ae_continuous hLb
      hcoeff.abs_db_le hcoeff.abs_b'_le θ t₀ T).mono fun ω hω s hs ↦ ?_
    have hB_eq : B_loc s ω = f_B ω := ite_eq_left hs.1
    rw [hB_eq]
    exact hω s hs
  let C_μ : ℝ≥0 → ℝ := fun u ↦ ((u : ℝ) - (t₀ : ℝ)) * E_A
  let C_σ : ℝ≥0 → ℝ := fun u ↦ ((u : ℝ) - (t₀ : ℝ)) * E_B
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T) := fun u₁ _ u₂ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEA_nn
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T) := fun u₁ _ u₂ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEB_nn
  have hC_μ_nn : ∀ u ∈ Set.Icc t₀ T, 0 ≤ C_μ u := fun u hu ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1)) hEA_nn
  have hC_σ_nn : ∀ u ∈ Set.Icc t₀ T, 0 ≤ C_σ u := fun u hu ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1)) hEB_nn
  have hIoc_real (u : ℝ≥0) (hu : t₀ ≤ u) :
      (nnvolume.restrict (Set.Ioc t₀ u)).real Set.univ = (u : ℝ) - (t₀ : ℝ) := by
    rw [Measure.real, Measure.restrict_apply_univ, nnvolume_def,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
    have himg : NNReal.toReal '' Set.Ioc t₀ u = Set.Ioc (t₀ : ℝ) (u : ℝ) := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioc]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        exact ⟨NNReal.coe_lt_coe.mpr hr1, NNReal.coe_le_coe.mpr hr2⟩
      · rintro ⟨hx1, hx2⟩
        have hx0 : 0 ≤ x := (NNReal.coe_nonneg t₀).trans hx1.le
        exact ⟨⟨x, hx0⟩, ⟨NNReal.coe_lt_coe.mp hx1, NNReal.coe_le_coe.mp hx2⟩, rfl⟩
    rw [himg, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu))]
  have hC_μ_bound : ∀ u ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ u, |A_loc s ω| ^ p ∂nnvolume) ∂P ≤ C_μ u := by
    intro u hu
    dsimp [A_loc, f_A, C_μ]
    simp_rw [integral_const, smul_eq_mul, hIoc_real u hu.1]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hEA_bound (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1))
  have hC_σ_bound : ∀ u ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ u, |B_loc s ω| ^ p ∂nnvolume) ∂P ≤ C_σ u := by
    intro u hu
    dsimp [C_σ]
    have h_inner (ω : Ω) :
        (∫ s in Set.Ioc t₀ u, |B_loc s ω| ^ p ∂nnvolume) =
          ((u : ℝ) - (t₀ : ℝ)) * |f_B ω| ^ p := by
      have hcongr : Set.EqOn (fun s ↦ |B_loc s ω| ^ p) (fun _ ↦ |f_B ω| ^ p) (Set.Ioc t₀ u) :=
        fun s hs ↦ by dsimp [B_loc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const, smul_eq_mul,
        hIoc_real u hu.1]
    simp_rw [h_inner]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hEB_bound (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1))
  have hbound := localized_linearItoProcess_rpow_sSup_sub_le hW hc hdS ht₀T hp
    hLa hLb hB_pred hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn
    hC_μ_bound hC_σ_bound t ⟨ht₀t, htT⟩
  let dt : ℝ := (t : ℝ) - (t₀ : ℝ)
  have hdt_nn : 0 ≤ dt := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀t)
  have hdt_le_T : dt ≤ (T : ℝ) := by
    have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
    have : (0 : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_nonneg t₀
    dsimp [dt]; linarith
  have hpow1 : dt ^ (p - 1) * C_μ t ≤ (T : ℝ) ^ (p / 2) * E_A * dt ^ (p / 2) := by
    dsimp [C_μ]
    rcases hdt_nn.eq_or_lt with hd0 | hd_pos
    · change dt ^ (p - 1) * (dt * E_A) ≤ _
      rw [← hd0, zero_mul, mul_zero, Real.zero_rpow hp2_pos.ne', mul_zero]
    · have hp_split : p = p / 2 + p / 2 := by ring
      have h1 : dt ^ (p - 1) * (dt * E_A) = (dt ^ (p / 2) * E_A) * dt ^ (p / 2) := by
        calc dt ^ (p - 1) * (dt * E_A)
            = (dt ^ (p - 1) * dt ^ (1 : ℝ)) * E_A := by rw [Real.rpow_one]; ring
          _ = dt ^ p * E_A := by rw [← Real.rpow_add hd_pos, sub_add_cancel]
          _ = (dt ^ (p / 2) * dt ^ (p / 2)) * E_A := by
              conv_lhs => rw [hp_split, Real.rpow_add hd_pos]
          _ = (dt ^ (p / 2) * E_A) * dt ^ (p / 2) := by ring
      change dt ^ (p - 1) * (dt * E_A) ≤ _
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdt_nn hdt_le_T hp2_pos.le) hEA_nn)
        (Real.rpow_nonneg hdt_nn _)
  have hpow2 : brownianBdgConst p * dt ^ (p / 2 - 1) * C_σ t =
      brownianBdgConst p * E_B * dt ^ (p / 2) := by
    dsimp [C_σ]
    change brownianBdgConst p * dt ^ (p / 2 - 1) * (dt * E_B) = _
    rcases hdt_nn.eq_or_lt with hd0 | hd_pos
    · rw [← hd0, zero_mul, mul_zero, Real.zero_rpow hp2_pos.ne', mul_zero]
    · calc brownianBdgConst p * dt ^ (p / 2 - 1) * (dt * E_B)
          = brownianBdgConst p * (dt ^ (p / 2 - 1) * dt ^ (1 : ℝ)) * E_B := by
              rw [Real.rpow_one]; ring
        _ = brownianBdgConst p * dt ^ (p / 2) * E_B := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel]
        _ = brownianBdgConst p * E_B * dt ^ (p / 2) := by ring
  have hdT_nn : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
  have hdT_le_T : (T : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) := sub_le_self _ (NNReal.coe_nonneg t₀)
  have hexp_le :
      Real.exp ((5 : ℝ) ^ (p - 1) *
        (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p) *
        dt) ≤
      Real.exp ((5 : ℝ) ^ (p - 1) *
        ((T : ℝ) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) *
        (T : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hterm1 : ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p ≤ (T : ℝ) ^ (p - 1) * L_a ^ p :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hdT_nn hdT_le_T (sub_nonneg.mpr hp1))
        (Real.rpow_nonneg hLa _)
    have hterm2 : brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p ≤
        brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdT_nn hdT_le_T (sub_nonneg.mpr hp2_ge)) hbdg_nn)
        (Real.rpow_nonneg hLb _)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity))
      hdt_le_T hdt_nn (by positivity)
  refine hbound.trans ?_
  calc (5 : ℝ) ^ (p - 1) *
          (dt ^ (p - 1) * C_μ t + brownianBdgConst p * dt ^ (p / 2 - 1) * C_σ t) *
          Real.exp ((5 : ℝ) ^ (p - 1) *
            (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p +
              brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p) *
            dt)
      ≤ (5 : ℝ) ^ (p - 1) *
          (((T : ℝ) ^ (p / 2) * E_A + brownianBdgConst p * E_B) * dt ^ (p / 2)) *
          Real.exp ((5 : ℝ) ^ (p - 1) *
            ((T : ℝ) ^ (p - 1) * L_a ^ p +
              brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) *
            (T : ℝ)) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
          hexp_le (Real.exp_pos _).le (by positivity)
        calc dt ^ (p - 1) * C_μ t + brownianBdgConst p * dt ^ (p / 2 - 1) * C_σ t
            ≤ (T : ℝ) ^ (p / 2) * E_A * dt ^ (p / 2) +
                brownianBdgConst p * E_B * dt ^ (p / 2) := add_le_add hpow1 hpow2.le
          _ = ((T : ℝ) ^ (p / 2) * E_A + brownianBdgConst p * E_B) * dt ^ (p / 2) := by ring
    _ = c₂ * dt ^ (p / 2) := by dsimp [c₂]; ring

/-- **Lemma 2 (pointwise short-time increment bound)** (`\label{lemma:short_time}`,
`SDE_analysis.tex:305-313`): for any time horizon $T \ge 0$, $p \ge 2$, and $\dot{S}_0 \in L^p(P)$,
there exists $c_p^{(2)} \ge 0$ (independent of $t_0, t$) such that for all $0 \le t_0 \le t \le T$,
$$\mathbb{E}\left[|\dot{S}_t - \dot{S}_{t_0}|^p\right]
  \le c_p^{(2)} (t - t_0)^{p / 2}.$$ -/
theorem sensitivitySDE_rpow_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p) (hdS₀_lp : MemLp dS₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, |dS t ω - dS t₀ ω| ^ p ∂P ≤ c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  obtain ⟨hM_lp, _, _, _⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS hp hdS₀_lp T
  obtain ⟨c₂, hc₂_nn, hc₂_bound⟩ :=
    sensitivitySDE_rpow_sSup_sub_le hW hc hcoeff hdS hp hdS₀_lp T
  let M : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |dS u ω|) '' Set.Icc 0 T)
  refine ⟨c₂, hc₂_nn, fun t₀ t ht₀t htT ↦ ?_⟩
  let D : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |dS s ω - dS t₀ ω|) '' Set.Icc t₀ t)
  have hpt_le : ∀ᵐ ω ∂P, |dS t ω - dS t₀ ω| ≤ D ω :=
    hdS.ae_continuous.mono fun ω hcω ↦
      le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
        ⟨t, ⟨ht₀t, le_rfl⟩, rfl⟩
  have hD_le_2M : ∀ᵐ ω ∂P, 0 ≤ D ω ∧ D ω ≤ 2 * M ω := by
    filter_upwards [hdS.ae_continuous] with ω hcω
    have hbdd_M := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hcω.abs).bddAbove
    refine ⟨(abs_nonneg _).trans
      (le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
        ⟨t₀, ⟨le_rfl, ht₀t⟩, rfl⟩), ?_⟩
    refine csSup_le ⟨|dS t₀ ω - dS t₀ ω|, ⟨t₀, ⟨le_rfl, ht₀t⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsM : |dS s ω| ≤ M ω :=
      le_csSup hbdd_M ⟨s, ⟨(zero_le : (0 : ℝ≥0) ≤ s), hs.2.trans htT⟩, rfl⟩
    have ht₀M : |dS t₀ ω| ≤ M ω :=
      le_csSup hbdd_M ⟨t₀, ⟨(zero_le : (0 : ℝ≥0) ≤ t₀), ht₀t.trans htT⟩, rfl⟩
    linarith [abs_sub (dS s ω) (dS t₀ ω)]
  have hD_meas : AEStronglyMeasurable D P :=
    aestronglyMeasurable_sSup_Icc_inc ht₀t
      (fun s hs ↦ ((hdS.stronglyAdapted s).sub
        ((hdS.stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      (hdS.ae_continuous.mono fun _ h ↦ (h.sub continuous_const).abs)
  have hD_lp : MemLp D (ENNReal.ofReal p) P := by
    refine (hM_lp.const_mul 2).mono hD_meas ?_
    filter_upwards [hD_le_2M] with ω ⟨hD_nn, hD_le⟩
    change ‖D ω‖ ≤ ‖2 * M ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hD_nn, Real.norm_eq_abs,
      abs_of_nonneg (hD_nn.trans hD_le)]
    exact hD_le
  have hdiff_lp : MemLp (fun ω ↦ dS t ω - dS t₀ ω) (ENNReal.ofReal p) P :=
    (memLp_eval_of_memLp_sSup_Icc_inc ⟨(zero_le : (0 : ℝ≥0) ≤ t), htT⟩
      hdS.stronglyAdapted hdS.ae_continuous hM_lp).sub
      (memLp_eval_of_memLp_sSup_Icc_inc ⟨(zero_le : (0 : ℝ≥0) ≤ t₀), ht₀t.trans htT⟩
        hdS.stronglyAdapted hdS.ae_continuous hM_lp)
  have hdiff_pow_int : Integrable (fun ω ↦ |dS t ω - dS t₀ ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_inc hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hdiff_lp.norm)
  have hD_pow_int : Integrable (fun ω ↦ D ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_inc hp0 (hD_le_2M.mono fun _ h ↦ h.1) hD_lp
  exact (integral_mono_ae hdiff_pow_int hD_pow_int
    (hpt_le.mono fun _ hle ↦ Real.rpow_le_rpow (abs_nonneg _) hle hp0.le)).trans
    (hc₂_bound t₀ t ht₀t htT)

end PublicTheorems

end Papers.arxiv_2411_15930

end
end
