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

public import Papers.arxiv_2411_15930.EulerSensitivityMoments
public import Papers.arxiv_2411_15930.HigherOrderConvergence
public import Papers.arxiv_2411_15930.SensitivityIncrement
public import Papers.arxiv_2411_15930.StateBounds
public import Papers.arxiv_2411_15930.StrongConvergence

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Unconditional Second-Order Sensitivity Strong Convergence and Section 4.2 Errata Witnesses

Specializes the general-$k$ inductive theorems of `HigherOrderMoments`, `EulerHigherOrderMoments`,
and `HigherOrderConvergence` to concrete $k = 2$ second-order pathwise sensitivities $\ddot{S}_t$
and $\widehat{\ddot{S}}_t$ (`SDE_analysis.tex:504-505, 523-540, 598-600`) without any uninstantiated
inductive hypothesis bundles, provides a joint Wiener-space non-vacuity witness, and formally proves
counterexamples witnessing both Section 4.2 statement slips documented in
`README.md#formalization-notes`:
1. **Unconditional $k = 2$ moment, increment, and $O(h^{1/2})$ strong-convergence theorems**:
   * `secondOrderSensitivitySDE_memLp_and_rpow_sSup_le`:
     $\sup_{0 \le t \le T} |\ddot{S}_t| \in L^p(P)$ and
     $\mathbb{E}[\sup_{0 \le t \le T} |\ddot{S}_t|^p] \le c_p^{(1,2)}$.
   * `secondOrderSensitivitySDE_rpow_sSup_sub_le` and `secondOrderSensitivitySDE_rpow_sub_le`:
     $O((t - t_0)^{p/2})$ short-time increment bounds for $\ddot{S}_t$.
   * `eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_le`:
     uniform-in-$h$ $L^p$ running-supremum bound for $\widehat{\ddot{S}}_t$.
   * `eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le` and
     `eulerSecondOrderSensitivitySDE_rpow_sSup_Ioo_sub_le`:
     unconditional $O(h^{1/2})$ strong convergence
     $$\mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{\ddot{S}}_t - \ddot{S}_t|^p\right]
       \le c_p^{(3,2)} h^{p/2}$$
     with $c_p^{(3,2)} \ge 0$ independent of $h > 0$ and the Euler trajectories.
2. **Intended-domain Wiener-space witness**:
   * `exists_nontrivial_secondOrder_sensitivity_strong_convergence`.
3. **Section 4.2 source-errata counterexample theorems (`#8`)**:
   * `not_exists_positive_index_secondOrderForcing` (`SDE_analysis.tex:520`): proves restricting
     $i, j, q_l$ to strictly positive integers omits pure parameter-derivative summands such as
     $\ddot{a}(\theta, S)$ on smooth bounded coefficients satisfying `SensitivityCoeffBounds`.
   * `exists_sensitivityCoeffBounds_not_lipschitz_dda` (`SDE_analysis.tex:527-528`): constructs
     smooth coefficients $a(\theta, S) = \frac{1}{2}\theta^2 e^{-\theta^2(1 + S^4)}\sin(S^2)$,
     $b \equiv 0$ satisfying `SensitivityCoeffBounds` (all partial derivatives up to order $k = 2$
     uniformly bounded on $\mathbb{R}^2$) whose second parameter derivative $\ddot{a}(0, S) =
     \sin(S^2)$ is not globally Lipschitz in $S$ and has unbounded third-order derivative
     $\ddot{a}'(0, S) = 2 S \cos(S^2)$.

## Main declarations

* `Papers.«arxiv-2411.15930».secondOrderSensitivitySDE_memLp_and_rpow_sSup_le`
* `Papers.«arxiv-2411.15930».secondOrderSensitivitySDE_rpow_sSup_sub_le`
* `Papers.«arxiv-2411.15930».secondOrderSensitivitySDE_rpow_sub_le`
* `Papers.«arxiv-2411.15930».eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_le`
* `Papers.«arxiv-2411.15930».eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le`
* `Papers.«arxiv-2411.15930».eulerSecondOrderSensitivitySDE_rpow_sSup_Ioo_sub_le`
* `Papers.«arxiv-2411.15930».exists_nontrivial_secondOrder_sensitivity_strong_convergence`
* `Papers.«arxiv-2411.15930».not_exists_positive_index_secondOrderForcing`
* `Papers.«arxiv-2411.15930».exists_sensitivityCoeffBounds_not_lipschitz_dda`

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.2 (`SDE_analysis.tex:504-505, 520, 523-540`) and
    Section 5 (`SDE_analysis.tex:598-600`).

## Formalization notes

Formalizes both repaired $k = 2$ theorems and explicit counterexamples to the literal wording at
`SDE_analysis.tex:520` and `SDE_analysis.tex:527-528`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

private lemma nnvolume_Ioc_real_soc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (nnvolume.restrict (Set.Ioc t₀ t)).real Set.univ = (t : ℝ) - (t₀ : ℝ) := by
  rw [Measure.real, Measure.restrict_apply_univ, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have himg : NNReal.toReal '' Set.Ioc t₀ t = Set.Ioc (t₀ : ℝ) (t : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hux⟩ ↦
        ⟨hux ▸ NNReal.coe_lt_coe.mpr hu1, hux ▸ NNReal.coe_le_coe.mpr hu2⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, (NNReal.coe_nonneg t₀).trans hx1.le⟩,
        ⟨NNReal.coe_lt_coe.mp hx1, NNReal.coe_le_coe.mp hx2⟩, rfl⟩⟩
  rw [himg, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]

private lemma sSup_abs_Icc_nonneg_soc {Z : ℝ≥0 → ℝ} {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ : Continuous Z) :
    0 ≤ sSup ((fun s ↦ |Z s|) '' Set.Icc t₀ t) :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hZ.abs).bddAbove ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩)

private lemma aestronglyMeasurable_sSup_Ioo_soc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hZ_adap : ∀ s ∈ Set.Icc 0 T, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T)) P := by
  by_cases hT : T = 0
  · subst hT; have h0 : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo (0 : ℝ≥0) 0)) = 0 := by
      ext ω; simp
    rw [h0]; exact aestronglyMeasurable_const
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
    let mid : ℝ≥0 := ⟨(T : ℝ) / 2, by positivity⟩
    have hmid_oo : mid ∈ Set.Ioo 0 T :=
      ⟨NNReal.coe_pos.mp (half_pos hT_pos), NNReal.coe_lt_coe.mp (half_lt_self hT_pos)⟩
    let clampOpen (q : ℚ) : {x : ℝ≥0 // x ∈ Set.Ioo 0 T} :=
      if hq : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (T : ℝ) then
        ⟨⟨(q : ℝ), hq.1.le⟩, NNReal.coe_pos.mp hq.1, NNReal.coe_lt_coe.mp hq.2⟩
      else ⟨mid, hmid_oo⟩
    have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T)) =ᵐ[P]
        fun ω ↦ ⨆ q : ℚ, Z (clampOpen q).1 ω := by
      filter_upwards [hZ_cont] with ω hω
      have hbdd : BddAbove ((fun s ↦ Z s ω) '' Set.Ioo 0 T) :=
        (isCompact_Icc.image hω).bddAbove.mono (Set.image_mono Set.Ioo_subset_Icc_self)
      apply le_antisymm
      · refine csSup_le ⟨Z mid ω, ⟨mid, hmid_oo, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
        have hs1 : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs.1
        have hs2 : (s : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr hs.2
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (max_lt_iff.mpr ⟨lt_min hT_pos (by linarith : (0 : ℝ) < (s : ℝ) + δ),
            lt_min (by linarith : (s : ℝ) - δ < (T : ℝ))
              (by linarith : (s : ℝ) - δ < (s : ℝ) + δ)⟩)
        have hq_pos : (0 : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hq1
        have hq_ltT : (q : ℝ) < (T : ℝ) := hq2.trans_le (min_le_left _ _)
        have hcq : (clampOpen q).1 = (⟨(q : ℝ), hq_pos.le⟩ : ℝ≥0) := by
          dsimp [clampOpen]; split_ifs with hq <;> [rfl; exact absurd ⟨hq_pos, hq_ltT⟩ hq]
        have hdist : dist (clampOpen q).1 s < δ := by
          rw [NNReal.dist_eq, show (((clampOpen q).1 : ℝ≥0) : ℝ) = (q : ℝ) by rw [hcq]; rfl,
            abs_lt]
          exact ⟨by linarith [(le_max_right (0 : ℝ) ((s : ℝ) - δ)).trans_lt hq1],
            by linarith [hq2.trans_le (min_le_right (T : ℝ) ((s : ℝ) + δ))]⟩
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        have hle_sup : Z (clampOpen q).1 ω ≤ ⨆ q' : ℚ, Z (clampOpen q').1 ω :=
          le_ciSup ⟨sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T), by
            rintro _ ⟨q', rfl⟩
            exact le_csSup hbdd ⟨(clampOpen q').1, (clampOpen q').2, rfl⟩⟩ q
        linarith
      · exact ciSup_le fun q ↦ le_csSup hbdd ⟨(clampOpen q).1, (clampOpen q).2, rfl⟩
    refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
    exact ((hZ_adap (clampOpen q).1 (Set.Ioo_subset_Icc_self (clampOpen q).2)).mono
      (ℱ.le _)).measurable

private lemma integrable_rpow_of_memLp_nonneg_soc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma sSup_Ioo_le_sSup_Icc_soc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_adap : StronglyAdapted ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    {p c : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hM_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P)
    (hM_bound : ∫ ω, (sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Ioo 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |Z t ω|) '' Set.Ioo 0 T)) ^ p ∂P ≤ c := by
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  let M_oo : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Ioo 0 T)
  let M_cc : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)
  have hMoo_meas : AEStronglyMeasurable M_oo P :=
    aestronglyMeasurable_sSup_Ioo_soc T (fun s _ ↦ (hZ_adap s).norm)
      (hZ_cont.mono fun _ h ↦ h.abs)
  have hpt_le : ∀ᵐ ω ∂P, 0 ≤ M_oo ω ∧ M_oo ω ≤ M_cc ω := by
    filter_upwards [hZ_cont] with ω hcω
    by_cases hT : T = 0
    · subst hT
      have h0 : M_oo ω = 0 := by simp [M_oo]
      rw [h0]; exact ⟨le_rfl, sSup_abs_Icc_nonneg_soc zero_le hcω⟩
    · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
      let mid : ℝ≥0 := ⟨(T : ℝ) / 2, by positivity⟩
      have hmid_oo : mid ∈ Set.Ioo 0 T :=
        ⟨NNReal.coe_pos.mp (half_pos hT_pos), NNReal.coe_lt_coe.mp (half_lt_self hT_pos)⟩
      exact ⟨(abs_nonneg _).trans (le_csSup
        ((isCompact_Icc.image hcω.abs).bddAbove.mono (Set.image_mono Set.Ioo_subset_Icc_self))
        ⟨mid, hmid_oo, rfl⟩),
        csSup_le_csSup (isCompact_Icc.image hcω.abs).bddAbove
          ⟨|Z mid ω|, ⟨mid, hmid_oo, rfl⟩⟩ (Set.image_mono Set.Ioo_subset_Icc_self)⟩
  have hMoo_lp : MemLp M_oo (ENNReal.ofReal p) P := by
    refine hM_lp.mono hMoo_meas ?_
    filter_upwards [hpt_le] with ω ⟨hnn, hle⟩
    change ‖M_oo ω‖ ≤ ‖M_cc ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (hnn.trans hle)]
    exact hle
  exact ⟨hMoo_lp, (integral_mono_ae
    (integrable_rpow_of_memLp_nonneg_soc hp0 (hpt_le.mono fun _ h ↦ h.1) hMoo_lp)
    (integrable_rpow_of_memLp_nonneg_soc hp0 (hpt_le.mono fun _ h ↦ h.1.trans h.2) hM_lp)
    (hpt_le.mono fun _ ⟨hnn, hle⟩ ↦ Real.rpow_le_rpow hnn hle hp0.le)).trans hM_bound⟩

private lemma memLp_eval_of_memLp_sSup_Icc_soc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t ∈ Set.Icc 0 T)
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {p : ℝ}
    (hM_lp : MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) :
    MemLp (X t) (ENNReal.ofReal p) P := by
  refine hM_lp.mono ((hX_adap t).mono (ℱ.le t)).aestronglyMeasurable ?_
  filter_upwards [hX_cont] with ω hcω
  have hle : |X t ω| ≤ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩
  change ‖X t ω‖ ≤ ‖sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]
  exact hle

private lemma int_and_bound_eval_of_sSup_soc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {p c : ℝ} (hp : 0 < p) {T t : ℝ≥0} (ht : t ≤ T)
    (hM_lp : MemLp (fun ω ↦ sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P)
    (hM_bound : ∫ ω, (sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c) :
    Integrable (fun ω ↦ |X t ω| ^ p) P ∧ ∫ ω, |X t ω| ^ p ∂P ≤ c := by
  have hmem : t ∈ Set.Icc 0 T := ⟨zero_le, ht⟩
  have hXt_lp := memLp_eval_of_memLp_sSup_Icc_soc hmem hX_adap hX_cont hM_lp
  have hXt_int : Integrable (fun ω ↦ |X t ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_soc hp (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hXt_lp.norm)
  have hM_nn : 0 ≤ᵐ[P] fun ω ↦ sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T) :=
    hX_cont.mono fun _ hcω ↦ sSup_abs_Icc_nonneg_soc zero_le hcω
  have hpt : ∀ᵐ ω ∂P, |X t ω| ^ p ≤ (sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) ^ p :=
    hX_cont.mono fun ω hcω ↦ Real.rpow_le_rpow (abs_nonneg _)
      (le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, hmem, rfl⟩) hp.le
  exact ⟨hXt_int, (integral_mono_ae hXt_int
    (integrable_rpow_of_memLp_nonneg_soc hp hM_nn hM_lp) hpt).trans hM_bound⟩

end PrivateHelpers

/-! ### Section 4.2: Unconditional $k = 2$ moment, increment, and strong-convergence theorems -/

section SecondOrderConvergenceTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma secondOrder_dS_setup
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ}
    {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {ddS₀ : Ω → ℝ} {ddS : ℝ≥0 → Ω → ℝ}
    (hddS_sde : IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hdS₀_lp2 : MemLp dS₀ (ENNReal.ofReal (2 * p)) P) :
    StronglyAdapted ℱ dS ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ dS t ω)) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ |dS t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 ((2 : ℕ) : ℝ))) P ∧
      IsHigherOrderSensitivitySDE hW Finset.univ
        (secondOrderForcingTerms a'' da' dda a''' dda' ddda) Finset.univ
        (secondOrderForcingTerms b'' db' ddb b''' ddb' dddb) a' b' θ S (fun _ ↦ dS) ddS₀ ddS := by
  have hdS_proc := (isSensitivitySDE_iff hW a' da b' db θ S dS₀ dS).mp hdS_sde
  have h2p : 2 ≤ 2 * p := by linarith
  obtain ⟨hMdS_lp2, _⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde h2p hdS₀_lp2 T
  have hmax2 : p * max 1 ((2 : ℕ) : ℝ) = 2 * p := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]; ring
  exact ⟨hdS_proc.stronglyAdapted, hdS_proc.ae_continuous, by rwa [hmax2],
    (isHigherOrderSensitivitySDE_two_iff hW a' a'' da' dda a''' dda' ddda
      b' b'' db' ddb b''' ddb' dddb θ S dS ddS₀ ddS).mpr hddS_sde⟩

/-- **$L^p$ running-supremum moment bound for the second-order sensitivity $\ddot{S}_t$**
(`SDE_analysis.tex:504-505, 531, 535-536`): under `SensitivityCoeffBounds` and
`SecondOrderForcingBounds` for $a$ and $b$, if $\dot{S}_0 \in L^{2p}(P)$ and
$\ddot{S}_0 \in L^p(P)$ with $p \ge 2$, then
$$\sup_{0 \le t \le T} |\ddot{S}_t| \in L^p(P) \quad \text{and} \quad
  \mathbb{E}\left[\sup_{0 \le t \le T} |\ddot{S}_t|^p\right] \le c_p^{(1,2)}.$$ -/
theorem secondOrderSensitivitySDE_memLp_and_rpow_sSup_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ}
    {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (hfa : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L_a)
    (hfb : SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb L_b)
    (θ : ℝ) {S : ℝ≥0 → Ω → ℝ}
    (hS_adap : StronglyAdapted ℱ S) (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {ddS₀ : Ω → ℝ} {ddS : ℝ≥0 → Ω → ℝ}
    (hddS_sde : IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hdS₀_lp2 : MemLp dS₀ (ENNReal.ofReal (2 * p)) P)
    (hddS₀_lp : MemLp ddS₀ (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |ddS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁_2 : ℝ, 0 ≤ c₁_2 ∧
        ∫ ω, (sSup ((fun t ↦ |ddS t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_2 := by
  obtain ⟨h1, h2, h3, h4⟩ := secondOrder_dS_setup hW hc hcoeff hdS_sde hddS_sde hp T hdS₀_lp2
  exact higherOrderSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff Finset.univ _
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfa m) Finset.univ _
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfb m) θ hS_adap hS_cont (fun _ ↦ h1)
    (fun _ ↦ h2) h4 hp T (fun _ ↦ h3) hddS₀_lp

/-- **Running-supremum short-time increment bound for $\ddot{S}_t$**
(`SDE_analysis.tex:504-505, 532, 535-536`): under the hypotheses of
`secondOrderSensitivitySDE_memLp_and_rpow_sSup_le`, there exists $c_p^{(2,2)} \ge 0$ such that
for all $0 \le t_0 \le t \le T$,
$$\mathbb{E}\left[\sup_{t_0 \le s \le t} |\ddot{S}_s - \ddot{S}_{t_0}|^p\right]
  \le c_p^{(2,2)} (t - t_0)^{p/2}.$$ -/
theorem secondOrderSensitivitySDE_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ}
    {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (hfa : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L_a)
    (hfb : SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb L_b)
    (θ : ℝ) {S : ℝ≥0 → Ω → ℝ}
    (hS_adap : StronglyAdapted ℱ S) (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {ddS₀ : Ω → ℝ} {ddS : ℝ≥0 → Ω → ℝ}
    (hddS_sde : IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hdS₀_lp2 : MemLp dS₀ (ENNReal.ofReal (2 * p)) P)
    (hddS₀_lp : MemLp ddS₀ (ENNReal.ofReal p) P) :
    ∃ c₂_2 : ℝ, 0 ≤ c₂_2 ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, (sSup ((fun s ↦ |ddS s ω - ddS t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        c₂_2 * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := secondOrder_dS_setup hW hc hcoeff hdS_sde hddS_sde hp T hdS₀_lp2
  exact higherOrderSensitivitySDE_rpow_sSup_sub_le hW hc hcoeff Finset.univ _
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfa m) Finset.univ _
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfb m) θ hS_adap hS_cont (fun _ ↦ h1)
    (fun _ ↦ h2) h4 hp T (fun _ ↦ h3) hddS₀_lp

/-- **Pointwise short-time increment bound for $\ddot{S}_t$**
(`SDE_analysis.tex:504-505, 532, 535-536`): establishes
$\mathbb{E}[|\ddot{S}_t - \ddot{S}_{t_0}|^p] \le c_p^{(2,2)} (t - t_0)^{p/2}$ for all
$0 \le t_0 \le t \le T$. -/
theorem secondOrderSensitivitySDE_rpow_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ}
    {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (hfa : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L_a)
    (hfb : SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb L_b)
    (θ : ℝ) {S : ℝ≥0 → Ω → ℝ}
    (hS_adap : StronglyAdapted ℱ S) (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {ddS₀ : Ω → ℝ} {ddS : ℝ≥0 → Ω → ℝ}
    (hddS_sde : IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hdS₀_lp2 : MemLp dS₀ (ENNReal.ofReal (2 * p)) P)
    (hddS₀_lp : MemLp ddS₀ (ENNReal.ofReal p) P) :
    ∃ c₂_2 : ℝ, 0 ≤ c₂_2 ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, |ddS t ω - ddS t₀ ω| ^ p ∂P ≤ c₂_2 * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := secondOrder_dS_setup hW hc hcoeff hdS_sde hddS_sde hp T hdS₀_lp2
  exact higherOrderSensitivitySDE_rpow_sub_le hW hc hcoeff Finset.univ _
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfa m) Finset.univ _
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfb m) θ hS_adap hS_cont (fun _ ↦ h1)
    (fun _ ↦ h2) h4 hp T (fun _ ↦ h3) hddS₀_lp

/-- **Uniform-in-$h$ $L^p$ running-supremum moment bound for $\widehat{\ddot{S}}_t$**
(`SDE_analysis.tex:523-525, 535-536`): if $\widehat{\dot{S}}_0 \in L^{2p}(P)$ and
$\widehat{\ddot{S}}_0 \in L^p(P)$ with $p \ge 2$, then there exists $\hat{c}_p^{(1,2)} \ge 0$
independent of $h$ such that
$$\sup_{0 \le t \le T} |\widehat{\ddot{S}}_t| \in L^p(P) \quad \text{and} \quad
  \mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{\ddot{S}}_t|^p\right] \le \hat{c}_p^{(1,2)}.$$ -/
theorem eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ}
    {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (hfa : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L_a)
    (hfb : SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb L_b)
    (θ : ℝ) {S₀ hdS₀ hddS₀ : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hhdS₀_lp2 : MemLp hdS₀ (ENNReal.ofReal (2 * p)) P)
    (hhddS₀_lp : MemLp hddS₀ (ENNReal.ofReal p) P)
    (T : ℝ≥0) {h : ℝ≥0} {Shat hdS hddS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat hdS₀ hdS)
    (hhddS : IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h
      Shat hdS hddS₀ hddS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hddS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁_hat_2 : ℝ, 0 ≤ c₁_hat_2 ∧
        ∀ (h' : ℝ≥0) (Shat' hdS' hddS' : ℝ≥0 → Ω → ℝ),
          IsEulerStateSDE hW a b θ h' S₀ Shat' →
          IsEulerSensitivitySDE hW a' da b' db θ h' Shat' hdS₀ hdS' →
          IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h'
            Shat' hdS' hddS₀ hddS' →
          ∫ ω, (sSup ((fun t ↦ |hddS' t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat_2 := by
  have h2p : 2 ≤ 2 * p := by linarith
  have hmax2 : p * max 1 ((2 : ℕ) : ℝ) = 2 * p := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]; ring
  obtain ⟨hMhdS_lp2, c_hat_1, hc_hat_1_nn, hc_hat_1_bound⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h2p hhdS₀_lp2 T hShat hhdS
  have hShat_proc := (isEulerStateSDE_iff hW a b θ h S₀ Shat).mp hShat
  have hhdS_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat hdS₀ hdS).mp hhdS
  have hho_eul := (isEulerHigherOrderSensitivitySDE_two_iff hW a' a'' da' dda a''' dda' ddda
    b' b'' db' ddb b''' ddb' dddb θ h Shat hdS hddS₀ hddS).mpr hhddS
  obtain ⟨hMhddS_lp, c₁_hat_2, hc₁_hat_2_nn, hc₁_hat_2_bound⟩ :=
    eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff
      Finset.univ (secondOrderForcingTerms a'' da' dda a''' dda' ddda)
      (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfa m)
      Finset.univ (secondOrderForcingTerms b'' db' ddb b''' ddb' dddb)
      (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfb m)
      θ hp hc_hat_1_nn hhddS₀_lp T hShat_proc.stronglyAdapted
      (fun _ ↦ hhdS_proc.stronglyAdapted) (fun _ ↦ hhdS_proc.ae_continuous)
      (fun _ ↦ by rwa [hmax2])
      (fun _ ↦ by rw [hmax2]; exact hc_hat_1_bound h Shat hdS hShat hhdS) hho_eul
  refine ⟨hMhddS_lp, c₁_hat_2, hc₁_hat_2_nn,
    fun h' Shat' hdS' hddS' hShat' hhdS' hhddS' ↦ ?_⟩
  have hShat'_proc := (isEulerStateSDE_iff hW a b θ h' S₀ Shat').mp hShat'
  have hhdS'_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h' Shat' hdS₀ hdS').mp hhdS'
  obtain ⟨hMhdS'_lp2, _⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h2p hhdS₀_lp2 T hShat' hhdS'
  have hho_eul' := (isEulerHigherOrderSensitivitySDE_two_iff hW a' a'' da' dda a''' dda' ddda
    b' b'' db' ddb b''' ddb' dddb θ h' Shat' hdS' hddS₀ hddS').mpr hhddS'
  exact hc₁_hat_2_bound h' Shat' (fun _ ↦ hdS') hddS' hShat'_proc.stronglyAdapted
    (fun _ ↦ hhdS'_proc.stronglyAdapted) (fun _ ↦ hhdS'_proc.ae_continuous)
    (fun _ ↦ by rwa [hmax2])
    (fun _ ↦ by rw [hmax2]; exact hc_hat_1_bound h' Shat' hdS' hShat' hhdS') hho_eul'

/-- **Unconditional $O(h^{1/2})$ strong convergence for second-order pathwise sensitivities**
(`SDE_analysis.tex:504-505, 523-540, 598-600`): under `SensitivityCoeffBounds` and
`SecondOrderForcingBounds` for $a$ and $b$, for any horizon $T \ge 0$, $p \ge 2$,
$S_0, \dot{S}_0 \in L^{6p}(P)$, and $\ddot{S}_0 \in L^{2p}(P)$, there exists $c_p^{(3,2)} \ge 0$
(independent of $h' > 0$ and the Euler trajectories) such that
$$\sup_{0 \le t \le T} |\widehat{\ddot{S}}_t - \ddot{S}_t| \in L^p(P) \quad \text{and} \quad
  \mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{\ddot{S}}_t - \ddot{S}_t|^p\right]
    \le c_p^{(3,2)} h^{p/2}.$$ -/
theorem eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ}
    {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (hfa : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L_a)
    (hfb : SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb L_b)
    (θ : ℝ) {S₀ dS₀ ddS₀ : Ω → ℝ} {S dS ddS : ℝ≥0 → Ω → ℝ}
    (hS_sde : IsStateSDE hW a b θ S₀ S)
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    (hddS_sde : IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS)
    {p : ℝ} (hp : 2 ≤ p)
    (hS₀_lp6 : MemLp S₀ (ENNReal.ofReal (6 * p)) P)
    (hdS₀_lp6 : MemLp dS₀ (ENNReal.ofReal (6 * p)) P)
    (hddS₀_lp2 : MemLp ddS₀ (ENNReal.ofReal (2 * p)) P)
    (T : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {Shat hdS hddS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat dS₀ hdS)
    (hhddS : IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h
      Shat hdS ddS₀ hddS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hddS t ω - ddS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₃_2 : ℝ, 0 ≤ c₃_2 ∧
        ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' hdS' hddS' : ℝ≥0 → Ω → ℝ),
          IsEulerStateSDE hW a b θ h' S₀ Shat' →
          IsEulerSensitivitySDE hW a' da b' db θ h' Shat' dS₀ hdS' →
          IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h'
            Shat' hdS' ddS₀ hddS' →
          ∫ ω, (sSup ((fun t ↦ |hddS' t ω - ddS t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
            c₃_2 * (h' : ℝ) ^ (p / 2) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h2p : 2 ≤ 2 * p := by linarith
  have h4p : 2 ≤ 4 * p := by linarith
  have hmax2_2p : (2 * p) * max 1 ((2 : ℕ) : ℝ) = 4 * p := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]; ring
  have hq_max_eq : p * (1 + max 1 ((2 : ℕ) : ℝ)) ≤ 3 * p := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]; linarith
  have hS₀_lp2 : MemLp S₀ (ENNReal.ofReal (2 * p)) P :=
    hS₀_lp6.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hdS₀_lp4 : MemLp dS₀ (ENNReal.ofReal (4 * p)) P :=
    hdS₀_lp6.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hS_proc := (isStateSDE_iff hW a b θ S₀ S).mp hS_sde
  have hdS_proc := (isSensitivitySDE_iff hW a' da b' db θ S dS₀ dS).mp hdS_sde
  obtain ⟨hMS_lp2, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS_sde h2p hS₀_lp2 T
  obtain ⟨hMdS_lp4, _⟩ := sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde h4p hdS₀_lp4 T
  obtain ⟨_, c_hat_Z, hc_hat_Z_nn, hc_hat_Z_bound⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h4p hdS₀_lp4 T hShat hhdS
  -- Construct `c₁, c₂, c₃ : ℝ → ℝ` independent of `(h', Shat', hdS')` for all `2 ≤ q ≤ 3 * p`
  have hS₀_q {q : ℝ} (hq : q ≤ 3 * p) : MemLp S₀ (ENNReal.ofReal q) P :=
    hS₀_lp6.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hdS₀_q {q : ℝ} (hq : q ≤ 3 * p) : MemLp dS₀ (ENNReal.ofReal q) P :=
    hdS₀_lp6.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hS₀_2q {q : ℝ} (hq : q ≤ 3 * p) : MemLp S₀ (ENNReal.ofReal (2 * q)) P :=
    hS₀_lp6.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hdS₀_2q {q : ℝ} (hq : q ≤ 3 * p) : MemLp dS₀ (ENNReal.ofReal (2 * q)) P :=
    hdS₀_lp6.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  let ex_c1_S {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    (stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS_sde hq.1 (hS₀_q hq.2) T).2
  let ex_c1_Shat {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    (eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq.1 (hS₀_q hq.2) T hShat).2
  let ex_c1_dS {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    (sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde hq.1 (hdS₀_q hq.2) T).2
  let ex_c1_hdS {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    (eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq.1 (hdS₀_q hq.2) T hShat hhdS).2
  let ex_c2_S {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    stateSDE_rpow_sub_le hW hc hcoeff θ hS_sde hq.1 (hS₀_q hq.2) T
  let ex_c2_dS {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    sensitivitySDE_rpow_sub_le hW hc hcoeff hdS_sde hq.1 (hdS₀_q hq.2) T
  let ex_c3_S {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    (eulerStateSDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS_sde hq.1 (hS₀_q hq.2) T hh
      hShat).2
  let ex_c3_dS {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :=
    (eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS_sde hdS_sde hq.1
      (hS₀_2q hq.2) (hdS₀_2q hq.2) T hh hShat hhdS).2
  let c₁ : ℝ → ℝ := fun q ↦
    if hq : 2 ≤ q ∧ q ≤ 3 * p then
      max (max (ex_c1_S hq).choose (ex_c1_Shat hq).choose)
        (max (ex_c1_dS hq).choose (ex_c1_hdS hq).choose)
    else 0
  let c₂ : ℝ → ℝ := fun q ↦
    if hq : 2 ≤ q ∧ q ≤ 3 * p then max (ex_c2_S hq).choose (ex_c2_dS hq).choose else 0
  let c₃ : ℝ → ℝ := fun q ↦
    if hq : 2 ≤ q ∧ q ≤ 3 * p then max (ex_c3_S hq).choose (ex_c3_dS hq).choose else 0
  have hc₁_eq {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :
      c₁ q = max (max (ex_c1_S hq).choose (ex_c1_Shat hq).choose)
        (max (ex_c1_dS hq).choose (ex_c1_hdS hq).choose) := by dsimp [c₁]; split_ifs; rfl
  have hc₂_eq {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :
      c₂ q = max (ex_c2_S hq).choose (ex_c2_dS hq).choose := by dsimp [c₂]; split_ifs; rfl
  have hc₃_eq {q : ℝ} (hq : 2 ≤ q ∧ q ≤ 3 * p) :
      c₃ q = max (ex_c3_S hq).choose (ex_c3_dS hq).choose := by dsimp [c₃]; split_ifs; rfl
  have mk_ind : ∀ (h' : ℝ≥0) {Shat' hdS' : ℝ≥0 → Ω → ℝ},
      IsEulerStateSDE hW a b θ h' S₀ Shat' →
      IsEulerSensitivitySDE hW a' da b' db θ h' Shat' dS₀ hdS' →
      HigherOrderInductiveBounds P 2 T h' (3 * p) S Shat' (fun _ ↦ dS) (fun _ ↦ hdS')
        c₁ c₂ c₃ := by
    intro h' Shat' hdS' hShat' hhdS'
    have hShat'_proc := (isEulerStateSDE_iff hW a b θ h' S₀ Shat').mp hShat'
    have hhdS'_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h' Shat' dS₀ hdS').mp hhdS'
    refine {
      c₁_nonneg := fun q h1 h2 ↦ (hc₁_eq ⟨h1, h2⟩).symm ▸
        le_max_of_le_left (le_max_of_le_left (ex_c1_S ⟨h1, h2⟩).choose_spec.1)
      c₂_nonneg := fun q hq1 hq2 ↦
        (hc₂_eq ⟨hq1, hq2⟩).symm ▸ le_max_of_le_left (ex_c2_S ⟨hq1, hq2⟩).choose_spec.1
      c₃_nonneg := fun q hq1 hq2 ↦
        (hc₃_eq ⟨hq1, hq2⟩).symm ▸ le_max_of_le_left (ex_c3_S ⟨hq1, hq2⟩).choose_spec.1
      meas_S := fun t _ ↦ ((hS_proc.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      meas_Shat := fun t _ ↦ ((hShat'_proc.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      meas_Sderiv := fun _ {t} _ ↦
        ((hdS_proc.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      meas_hSderiv := fun _ {t} _ ↦
        ((hhdS'_proc.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      int_S := fun q hq1 hq2 t ht ↦ by
        obtain ⟨hM, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS_sde hq1 (hS₀_q hq2) T
        exact (int_and_bound_eval_of_sSup_soc hS_proc.stronglyAdapted hS_proc.ae_continuous
          (by linarith : 0 < q) ht hM (ex_c1_S ⟨hq1, hq2⟩).choose_spec.2).1
      bound_S := fun q hq1 hq2 t ht ↦ by
        obtain ⟨hM, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS_sde hq1 (hS₀_q hq2) T
        rw [hc₁_eq ⟨hq1, hq2⟩]
        exact ((int_and_bound_eval_of_sSup_soc hS_proc.stronglyAdapted hS_proc.ae_continuous
          (by linarith : 0 < q) ht hM (ex_c1_S ⟨hq1, hq2⟩).choose_spec.2).2.trans
          (le_max_left _ _)).trans (le_max_left _ _)
      int_Shat := fun q hq1 hq2 t ht ↦ by
        obtain ⟨hM, _⟩ :=
          eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq1 (hS₀_q hq2) T hShat'
        exact (int_and_bound_eval_of_sSup_soc hShat'_proc.stronglyAdapted hShat'_proc.ae_continuous
          (by linarith : 0 < q) ht hM ((ex_c1_Shat ⟨hq1, hq2⟩).choose_spec.2 h' Shat' hShat')).1
      bound_Shat := fun q hq1 hq2 t ht ↦ by
        obtain ⟨hM, _⟩ :=
          eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq1 (hS₀_q hq2) T hShat'
        rw [hc₁_eq ⟨hq1, hq2⟩]
        exact ((int_and_bound_eval_of_sSup_soc hShat'_proc.stronglyAdapted hShat'_proc.ae_continuous
          (by linarith : 0 < q) ht hM
          ((ex_c1_Shat ⟨hq1, hq2⟩).choose_spec.2 h' Shat' hShat')).2.trans
            (le_max_right _ _)).trans (le_max_left _ _)
      int_S_sub := fun q hq1 hq2 t₀ s ht₀s hsT ↦ by
        obtain ⟨hM, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS_sde hq1 (hS₀_q hq2) T
        have h1 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, hsT⟩ hS_proc.stronglyAdapted
          hS_proc.ae_continuous hM
        have h2 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, ht₀s.trans hsT⟩
          hS_proc.stronglyAdapted hS_proc.ae_continuous hM
        exact integrable_rpow_of_memLp_nonneg_soc (by linarith : 0 < q)
          (.of_forall fun _ ↦ abs_nonneg _)
          (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (h1.sub h2).norm)
      bound_S_sub := fun q hq1 hq2 t₀ s ht₀s hsT ↦ by
        rw [hc₂_eq ⟨hq1, hq2⟩]
        exact ((ex_c2_S ⟨hq1, hq2⟩).choose_spec.2 t₀ s ht₀s hsT).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀s)) _))
      int_S_sub_Shat := fun q hq1 hq2 t ht ↦ by
        obtain ⟨hM1, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS_sde hq1 (hS₀_q hq2) T
        obtain ⟨hM2, _⟩ :=
          eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq1 (hS₀_q hq2) T hShat'
        have h1 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, ht⟩ hS_proc.stronglyAdapted
          hS_proc.ae_continuous hM1
        have h2 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, ht⟩ hShat'_proc.stronglyAdapted
          hShat'_proc.ae_continuous hM2
        exact integrable_rpow_of_memLp_nonneg_soc (by linarith : 0 < q)
          (.of_forall fun _ ↦ abs_nonneg _)
          (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (h1.sub h2).norm)
      bound_S_sub_Shat := fun q hq1 hq2 hh' t ht ↦ by
        obtain ⟨hM, _⟩ := eulerStateSDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS_sde hq1
          (hS₀_q hq2) T hh' hShat'
        have hcomm : (∫ ω, |S t ω - Shat' t ω| ^ q ∂P) = ∫ ω, |Shat' t ω - S t ω| ^ q ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [abs_sub_comm])
        rw [hcomm, hc₃_eq ⟨hq1, hq2⟩]
        exact ((int_and_bound_eval_of_sSup_soc
          (fun u ↦ (hShat'_proc.stronglyAdapted u).sub (hS_proc.stronglyAdapted u))
          ((hShat'_proc.ae_continuous.and hS_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
          (by linarith : 0 < q) ht hM
          ((ex_c3_S ⟨hq1, hq2⟩).choose_spec.2 h' hh' Shat' hShat')).2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (NNReal.coe_nonneg h') _))
      int_Sderiv := fun q hq1 hq2 _ {t} ht ↦ by
        obtain ⟨hM, _⟩ :=
          sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde hq1 (hdS₀_q hq2) T
        exact (int_and_bound_eval_of_sSup_soc hdS_proc.stronglyAdapted hdS_proc.ae_continuous
          (by linarith : 0 < q) ht hM (ex_c1_dS ⟨hq1, hq2⟩).choose_spec.2).1
      bound_Sderiv := fun q hq1 hq2 _ {t} ht ↦ by
        obtain ⟨hM, _⟩ :=
          sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde hq1 (hdS₀_q hq2) T
        rw [hc₁_eq ⟨hq1, hq2⟩]
        exact ((int_and_bound_eval_of_sSup_soc hdS_proc.stronglyAdapted hdS_proc.ae_continuous
          (by linarith : 0 < q) ht hM
          (ex_c1_dS ⟨hq1, hq2⟩).choose_spec.2).2.trans (le_max_left _ _)).trans
          (le_max_right _ _)
      int_hSderiv := fun q hq1 hq2 _ {t} ht ↦ by
        obtain ⟨hM, _⟩ :=
          eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq1 (hdS₀_q hq2) T hShat' hhdS'
        exact (int_and_bound_eval_of_sSup_soc hhdS'_proc.stronglyAdapted hhdS'_proc.ae_continuous
          (by linarith : 0 < q) ht hM
          ((ex_c1_hdS ⟨hq1, hq2⟩).choose_spec.2 h' Shat' hdS' hShat' hhdS')).1
      bound_hSderiv := fun q hq1 hq2 _ {t} ht ↦ by
        obtain ⟨hM, _⟩ :=
          eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq1 (hdS₀_q hq2) T hShat' hhdS'
        rw [hc₁_eq ⟨hq1, hq2⟩]
        exact ((int_and_bound_eval_of_sSup_soc hhdS'_proc.stronglyAdapted hhdS'_proc.ae_continuous
          (by linarith : 0 < q) ht hM
          ((ex_c1_hdS ⟨hq1, hq2⟩).choose_spec.2 h' Shat' hdS' hShat' hhdS')).2.trans
            (le_max_right _ _)).trans (le_max_right _ _)
      int_Sderiv_sub := fun q hq1 hq2 _ {t₀ s} ht₀s hsT ↦ by
        obtain ⟨hM, _⟩ :=
          sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde hq1 (hdS₀_q hq2) T
        have h1 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, hsT⟩ hdS_proc.stronglyAdapted
          hdS_proc.ae_continuous hM
        have h2 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, ht₀s.trans hsT⟩
          hdS_proc.stronglyAdapted hdS_proc.ae_continuous hM
        exact integrable_rpow_of_memLp_nonneg_soc (by linarith : 0 < q)
          (.of_forall fun _ ↦ abs_nonneg _)
          (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (h1.sub h2).norm)
      bound_Sderiv_sub := fun q hq1 hq2 _ {t₀ s} ht₀s hsT ↦ by
        rw [hc₂_eq ⟨hq1, hq2⟩]
        exact ((ex_c2_dS ⟨hq1, hq2⟩).choose_spec.2 t₀ s ht₀s hsT).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀s)) _))
      int_Sderiv_sub_hSderiv := fun q hq1 hq2 _ {t} ht ↦ by
        obtain ⟨hM1, _⟩ :=
          sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde hq1 (hdS₀_q hq2) T
        obtain ⟨hM2, _⟩ :=
          eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hq1 (hdS₀_q hq2) T hShat' hhdS'
        have h1 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, ht⟩ hdS_proc.stronglyAdapted
          hdS_proc.ae_continuous hM1
        have h2 := memLp_eval_of_memLp_sSup_Icc_soc ⟨zero_le, ht⟩ hhdS'_proc.stronglyAdapted
          hhdS'_proc.ae_continuous hM2
        exact integrable_rpow_of_memLp_nonneg_soc (by linarith : 0 < q)
          (.of_forall fun _ ↦ abs_nonneg _)
          (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (h1.sub h2).norm)
      bound_Sderiv_sub_hSderiv := fun q hq1 hq2 _ hh' {t} ht ↦ by
        obtain ⟨hM, _⟩ := eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS_sde
          hdS_sde hq1 (hS₀_2q hq2) (hdS₀_2q hq2) T hh' hShat' hhdS'
        have hcomm : (∫ ω, |dS t ω - hdS' t ω| ^ q ∂P) = ∫ ω, |hdS' t ω - dS t ω| ^ q ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [abs_sub_comm])
        rw [hcomm, hc₃_eq ⟨hq1, hq2⟩]
        exact ((int_and_bound_eval_of_sSup_soc
          (fun u ↦ (hhdS'_proc.stronglyAdapted u).sub (hdS_proc.stronglyAdapted u))
          ((hhdS'_proc.ae_continuous.and hdS_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
          (by linarith : 0 < q) ht hM
          ((ex_c3_dS ⟨hq1, hq2⟩).choose_spec.2 h' hh' Shat' hdS' hShat' hhdS')).2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (NNReal.coe_nonneg h') _))
    }
  have hShat_proc := (isEulerStateSDE_iff hW a b θ h S₀ Shat).mp hShat
  have hhdS_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat dS₀ hdS).mp hhdS
  obtain ⟨hMShat_lp2, _⟩ := eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h2p hS₀_lp2 T hShat
  obtain ⟨hMhdS_lp4, _⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h4p hdS₀_lp4 T hShat hhdS
  have hho_sde := (isHigherOrderSensitivitySDE_two_iff hW a' a'' da' dda a''' dda' ddda
    b' b'' db' ddb b''' ddb' dddb θ S dS ddS₀ ddS).mpr hddS_sde
  have hho_eul := (isEulerHigherOrderSensitivitySDE_two_iff hW a' a'' da' dda a''' dda' ddda
    b' b'' db' ddb b''' ddb' dddb θ h Shat hdS ddS₀ hddS).mpr hhddS
  obtain ⟨hmem_sub, c₃_2, hc₃_2_nn, hc₃_2_bound⟩ :=
    eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff
      Finset.univ (secondOrderForcingTerms a'' da' dda a''' dda' ddda)
      (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfa m)
      Finset.univ (secondOrderForcingTerms b'' db' ddb b''' ddb' dddb)
      (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hfb m)
      θ T hp hq_max_eq hc_hat_Z_nn
      hS_proc.stronglyAdapted hS_proc.ae_continuous hMS_lp2
      (fun _ ↦ hdS_proc.stronglyAdapted) (fun _ ↦ hdS_proc.ae_continuous)
      (fun _ ↦ by rwa [hmax2_2p]) hddS₀_lp2 hho_sde hh
      hShat_proc.stronglyAdapted hShat_proc.ae_continuous hMShat_lp2
      (fun _ ↦ hhdS_proc.stronglyAdapted) (fun _ ↦ hhdS_proc.ae_continuous)
      (fun _ ↦ by rwa [hmax2_2p])
      (fun _ ↦ by rw [hmax2_2p]; exact hc_hat_Z_bound h Shat hdS hShat hhdS)
      (mk_ind h hShat hhdS) hho_eul
  refine ⟨hmem_sub, c₃_2, hc₃_2_nn,
    fun h' hh' Shat' hdS' hddS' hShat' hhdS' hhddS' ↦ ?_⟩
  have hShat'_proc := (isEulerStateSDE_iff hW a b θ h' S₀ Shat').mp hShat'
  have hhdS'_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h' Shat' dS₀ hdS').mp hhdS'
  obtain ⟨hMShat'_lp2, _⟩ :=
    eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h2p hS₀_lp2 T hShat'
  obtain ⟨hMhdS'_lp4, _⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h4p hdS₀_lp4 T hShat' hhdS'
  have hho_eul' := (isEulerHigherOrderSensitivitySDE_two_iff hW a' a'' da' dda a''' dda' ddda
    b' b'' db' ddb b''' ddb' dddb θ h' Shat' hdS' ddS₀ hddS').mpr hhddS'
  exact hc₃_2_bound h' hh' Shat' (fun _ ↦ hdS') hddS'
    hShat'_proc.stronglyAdapted hShat'_proc.ae_continuous hMShat'_lp2
    (fun _ ↦ hhdS'_proc.stronglyAdapted) (fun _ ↦ hhdS'_proc.ae_continuous)
    (fun _ ↦ by rwa [hmax2_2p])
    (fun _ ↦ by rw [hmax2_2p]; exact hc_hat_Z_bound h' Shat' hdS' hShat' hhdS')
    (mk_ind h' hShat' hhdS') hho_eul'

/-- **Open-interval $(0, T)$ strong convergence for second-order pathwise sensitivities**
(`SDE_analysis.tex:504-505, 533-536`): establishes
$$\mathbb{E}\left[\sup_{0 < t < T} |\widehat{\ddot{S}}_t - \ddot{S}_t|^p\right]
  \le c_p^{(3,2)} h^{p/2}.$$ -/
theorem eulerSecondOrderSensitivitySDE_rpow_sSup_Ioo_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ}
    {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (hfa : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L_a)
    (hfb : SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb L_b)
    (θ : ℝ) {S₀ dS₀ ddS₀ : Ω → ℝ} {S dS ddS : ℝ≥0 → Ω → ℝ}
    (hS_sde : IsStateSDE hW a b θ S₀ S)
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    (hddS_sde : IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS)
    {p : ℝ} (hp : 2 ≤ p)
    (hS₀_lp6 : MemLp S₀ (ENNReal.ofReal (6 * p)) P)
    (hdS₀_lp6 : MemLp dS₀ (ENNReal.ofReal (6 * p)) P)
    (hddS₀_lp2 : MemLp ddS₀ (ENNReal.ofReal (2 * p)) P)
    (T : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {Shat hdS hddS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat dS₀ hdS)
    (hhddS : IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h
      Shat hdS ddS₀ hddS) :
    ∃ c₃_2 : ℝ, 0 ≤ c₃_2 ∧
      ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' hdS' hddS' : ℝ≥0 → Ω → ℝ),
        IsEulerStateSDE hW a b θ h' S₀ Shat' →
        IsEulerSensitivitySDE hW a' da b' db θ h' Shat' dS₀ hdS' →
        IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h'
          Shat' hdS' ddS₀ hddS' →
        ∫ ω, (sSup ((fun t ↦ |hddS' t ω - ddS t ω|) '' Set.Ioo 0 T)) ^ p ∂P ≤
          c₃_2 * (h' : ℝ) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨_, c₃_2, hc₃_2_nn, hc₃_2_bound⟩ :=
    eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff hfa hfb θ
      hS_sde hdS_sde hddS_sde hp hS₀_lp6 hdS₀_lp6 hddS₀_lp2 T hh hShat hhdS hhddS
  refine ⟨c₃_2, hc₃_2_nn, fun h' hh' Shat' hdS' hddS' hShat' hhdS' hhddS' ↦ ?_⟩
  obtain ⟨hM_cc_lp, _⟩ :=
    eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff hfa hfb θ
      hS_sde hdS_sde hddS_sde hp hS₀_lp6 hdS₀_lp6 hddS₀_lp2 T hh' hShat' hhdS' hhddS'
  have hddS_proc := (isSecondOrderSensitivitySDE_iff hW a' a'' da' dda b' b'' db' ddb θ
    S dS ddS₀ ddS).mp hddS_sde
  have hhddS'_proc := (isEulerSecondOrderSensitivitySDE_iff hW a' a'' da' dda b' b'' db' ddb θ h'
    Shat' hdS' ddS₀ hddS').mp hhddS'
  have hcont := (hhddS'_proc.ae_continuous.and hddS_proc.ae_continuous).mono
    fun _ ⟨h1, h2⟩ ↦ h1.sub h2
  have hadap : StronglyAdapted ℱ (fun t ω ↦ hddS' t ω - ddS t ω) :=
    fun t ↦ (hhddS'_proc.stronglyAdapted t).sub (hddS_proc.stronglyAdapted t)
  exact (sSup_Ioo_le_sSup_Icc_soc hadap hcont hp T hM_cc_lp
    (hc₃_2_bound h' hh' Shat' hdS' hddS' hShat' hhdS' hhddS')).2

end SecondOrderConvergenceTheorems

/-! ### Intended-domain Wiener-space non-vacuity witness for $k = 2$ -/

section SecondOrderNonVacuity

/-- **Intended-domain non-vacuity witness for $k = 2$**: on a nontrivial Wiener probability space
$(\Omega, \mathcal{F}, P, W)$, the smooth nonlinear state-dependent coefficients
$a(\theta, S) = (1 - \cos\theta)\sin S$, $b(\theta, S) = (1 - \cos\theta)\cos S$ satisfy both
`SensitivityCoeffBounds` and `SecondOrderForcingBounds` with $L_a = L_b = 2$ and genuinely
state-dependent diffusion derivative $b'(\pi/2, 1) \ne b'(\pi/2, 0)$, while at $\theta = 0$,
$S_0 = 1$, $\dot{S}_0 = 0$, $\ddot{S}_0 = 1$, the stochastic process
$\ddot{S}_t = \widehat{\ddot{S}}_t = 1 + \sin(1)\,t + \cos(1)\,W_t$ jointly satisfies every
hypothesis of `eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le`. -/
theorem exists_nontrivial_secondOrder_sensitivity_strong_convergence :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : @Filtration Ω ℝ≥0 _ mΩ) (W : ℝ≥0 → Ω → ℝ)
      (a a' da a'' da' dda a''' dda' ddda b b' db b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ)
      (L_a L_b θ : ℝ) (S₀ dS₀ ddS₀ : Ω → ℝ) (S Shat dS hdS ddS hddS : ℝ≥0 → Ω → ℝ)
      (T h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W P),
      (∀ ω, W 0 ω = 0 ∧ Continuous (fun t ↦ W t ω)) ∧
      SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b ∧
      SecondOrderForcingBounds a'' da' dda a''' dda' ddda L_a ∧
      SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb L_b ∧
      b' (Real.pi / 2) 1 ≠ b' (Real.pi / 2) 0 ∧
      0 < h ∧ 0 < T ∧
      MemLp S₀ (ENNReal.ofReal (6 * 2)) P ∧
      MemLp dS₀ (ENNReal.ofReal (6 * 2)) P ∧
      MemLp ddS₀ (ENNReal.ofReal (2 * 2)) P ∧
      IsStateSDE hW a b θ S₀ S ∧
      IsSensitivitySDE hW a' da b' db θ S dS₀ dS ∧
      IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS ∧
      IsEulerStateSDE hW a b θ h S₀ Shat ∧
      IsEulerSensitivitySDE hW a' da b' db θ h Shat dS₀ hdS ∧
      IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h Shat hdS ddS₀ hddS := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
  have hB : IsBrownianReal gluedWienerProcess P := isBrownianReal_gluedWienerProcess
  have hFB : IsFilteredPreBrownianReal ℱ gluedWienerProcess P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  let a : ℝ → ℝ → ℝ := fun θ S ↦ (1 - Real.cos θ) * Real.sin S
  let a' : ℝ → ℝ → ℝ := fun θ S ↦ (1 - Real.cos θ) * Real.cos S
  let da : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.sin S
  let a'' : ℝ → ℝ → ℝ := fun θ S ↦ -((1 - Real.cos θ) * Real.sin S)
  let da' : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.cos S
  let dda : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.sin S
  let a''' : ℝ → ℝ → ℝ := fun θ S ↦ -((1 - Real.cos θ) * Real.cos S)
  let dda' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let ddda : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.cos S
  let b : ℝ → ℝ → ℝ := fun θ S ↦ (1 - Real.cos θ) * Real.cos S
  let b' : ℝ → ℝ → ℝ := fun θ S ↦ -((1 - Real.cos θ) * Real.sin S)
  let db : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.cos S
  let b'' : ℝ → ℝ → ℝ := fun θ S ↦ -((1 - Real.cos θ) * Real.cos S)
  let db' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let ddb : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.cos S
  let b''' : ℝ → ℝ → ℝ := fun θ S ↦ (1 - Real.cos θ) * Real.sin S
  let ddb' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.cos S)
  let dddb : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.cos θ * Real.sin S)
  have h1mc (θ : ℝ) : |1 - Real.cos θ| ≤ 2 := by
    have := Real.abs_cos_le_one θ; rw [abs_le] at this ⊢; constructor <;> linarith
  have hmul2 (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 1) : |x * y| ≤ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hmul1 (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hderiv_1mc (θ : ℝ) : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin θ) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ) using 1
    simp
  have hbounds : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb 2 2 := {
    L_a_nonneg := zero_le_two
    L_b_nonneg := zero_le_two
    hasDerivAt_a_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (1 - Real.cos θ)
    hasDerivAt_a_param := fun θ S ↦ (hderiv_1mc θ).mul_const (Real.sin S)
    hasDerivAt_a'_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (1 - Real.cos θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_da_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.sin θ)
    hasDerivAt_da_param := fun θ S ↦ (Real.hasDerivAt_sin θ).mul_const (Real.sin S)
    hasDerivAt_b_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (1 - Real.cos θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_b_param := fun θ S ↦ (hderiv_1mc θ).mul_const (Real.cos S)
    hasDerivAt_b'_state := fun θ S ↦ ((Real.hasDerivAt_sin S).const_mul (1 - Real.cos θ)).neg
    hasDerivAt_db_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.sin θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_db_param := fun θ S ↦ (Real.hasDerivAt_sin θ).mul_const (Real.cos S)
    bound_a := fun θ S ↦ max_le (max_le (max_le (max_le
      (hmul2 _ _ (h1mc θ) (Real.abs_cos_le_one S))
      (hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)))
      (by rw [abs_neg]; exact hmul2 _ _ (h1mc θ) (Real.abs_sin_le_one S)))
      (hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)))
      (hmul1 _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S))
    bound_b := fun θ S ↦ max_le (max_le (max_le (max_le
      (by rw [abs_neg]; exact hmul2 _ _ (h1mc θ) (Real.abs_sin_le_one S))
      (hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)))
      (by rw [abs_neg]; exact hmul2 _ _ (h1mc θ) (Real.abs_cos_le_one S)))
      (by rw [abs_neg]; exact hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)))
      (hmul1 _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S))
  }
  have hfa : SecondOrderForcingBounds a'' da' dda a''' dda' ddda 2 := {
    L_nonneg := zero_le_two
    abs_ddf_le := fun θ S ↦ hmul1 _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S)
    abs_df'_le := fun θ S ↦ hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
    abs_f''_le := fun θ S ↦ by rw [abs_neg]; exact hmul2 _ _ (h1mc θ) (Real.abs_sin_le_one S)
    hasDerivAt_ddf := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.cos θ)
    hasDerivAt_df' := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.sin θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_f'' := fun θ S ↦ ((Real.hasDerivAt_sin S).const_mul (1 - Real.cos θ)).neg
    abs_dddf_le := fun θ S ↦ hmul1 _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S)
    abs_ddf'_le := fun θ S ↦ by
      rw [abs_neg]; exact hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
    abs_f'''_le := fun θ S ↦ by rw [abs_neg]; exact hmul2 _ _ (h1mc θ) (Real.abs_cos_le_one S)
  }
  have hfb : SecondOrderForcingBounds b'' db' ddb b''' ddb' dddb 2 := {
    L_nonneg := zero_le_two
    abs_ddf_le := fun θ S ↦ hmul1 _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S)
    abs_df'_le := fun θ S ↦ by
      rw [abs_neg]; exact hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
    abs_f''_le := fun θ S ↦ by rw [abs_neg]; exact hmul2 _ _ (h1mc θ) (Real.abs_cos_le_one S)
    hasDerivAt_ddf := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.cos θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_df' := fun θ S ↦ ((Real.hasDerivAt_sin S).const_mul (Real.sin θ)).neg
    hasDerivAt_f'' := fun θ S ↦
      (((Real.hasDerivAt_cos S).const_mul (1 - Real.cos θ)).neg).congr_deriv (by ring)
    abs_dddf_le := fun θ S ↦ by
      rw [abs_neg]; exact hmul1 _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S)
    abs_ddf'_le := fun θ S ↦ by
      rw [abs_neg]; exact hmul1 _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
    abs_f'''_le := fun θ S ↦ hmul2 _ _ (h1mc θ) (Real.abs_sin_le_one S)
  }
  let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let dS : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  let ddS : ℝ≥0 → Ω → ℝ := fun t ω ↦
    1 + Real.sin 1 * (t : ℝ) + Real.cos 1 * gluedWienerProcess t ω
  have hbi_zero : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (0 : ℝ)⟩
  have hbi_sin : BrownianIntegrable ℱ P (fun _ _ ↦ Real.sin 1) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (Real.sin 1)⟩
  have hbi_cos : BrownianIntegrable ℱ P (fun _ _ ↦ Real.cos 1) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (Real.cos 1)⟩
  have hS_ito : IsBrownianItoProcess hFB (fun _ ↦ 1) (0 : ℝ≥0 → Ω → ℝ) (0 : ℝ≥0 → Ω → ℝ) S := by
    rw [isBrownianItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const (1 : ℝ), hbi_zero, hbi_zero,
      fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
    filter_upwards [(hFB.itoIntegral_zero_indist hc).ae_eq_eval t] with ω h0
    simp [S, h0]
  have hdS_ito : IsBrownianItoProcess hFB (fun _ ↦ 0) (0 : ℝ≥0 → Ω → ℝ) (0 : ℝ≥0 → Ω → ℝ) dS := by
    rw [isBrownianItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const (0 : ℝ), hbi_zero, hbi_zero,
      fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
    filter_upwards [(hFB.itoIntegral_zero_indist hc).ae_eq_eval t] with ω h0
    simp [dS, h0]
  have hddS_ito : IsBrownianItoProcess hFB (fun _ ↦ 1)
      (fun _ _ ↦ Real.sin 1) (fun _ _ ↦ Real.cos 1) ddS := by
    rw [isBrownianItoProcess_iff]
    have hddS_adap : StronglyAdapted ℱ ddS := fun t ↦
      (stronglyMeasurable_const.add stronglyMeasurable_const).add
        ((Filtration.stronglyAdapted_natural hmeas t).const_mul (Real.cos 1))
    have hddS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ddS t ω) :=
      .of_forall fun ω ↦ (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
        (continuous_const.mul (continuous_gluedWienerProcess ω))
    have hconst_ito := hFB.itoIntegral_const_indist hc
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ Real.cos 1))
      (memLp_const (Real.cos 1))
    refine ⟨stronglyMeasurable_const, memLp_const (1 : ℝ), hbi_sin, hbi_cos,
      hddS_adap, hddS_cont, fun t ↦ ?_⟩
    filter_upwards [hconst_ito.ae_eq_eval t] with ω hito
    have htime : (∫ _ : ℝ≥0, Real.sin 1 ∂(timeMeasure t)) = Real.sin 1 * (t : ℝ) := by
      rw [integral_const, smul_eq_mul, timeMeasure_def, ← nnvolume_def,
        nnvolume_Ioc_real_soc (zero_le : (0 : ℝ≥0) ≤ t), NNReal.coe_zero, sub_zero, mul_comm]
    have hito' : hFB.itoIntegral (fun _ _ ↦ Real.cos 1) t ω =
        Real.cos 1 * (gluedWienerProcess t ω - gluedWienerProcess 0 ω) := hito
    dsimp only [ddS]
    rw [htime, hito', gluedWienerProcess_zero ω, sub_zero]
  have hS_sde : IsStateSDE hFB a b 0 (fun _ ↦ 1) S := by
    rw [isStateSDE_iff]
    have ha0 : (fun t ω ↦ a 0 (S t ω)) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [a, S]
    have hb0 : (fun t ω ↦ b 0 (S t ω)) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [b, S]
    rw [ha0, hb0]; exact hS_ito
  have hShat_sde : IsEulerStateSDE hFB a b 0 1 (fun _ ↦ 1) S := by
    rw [isEulerStateSDE_iff]
    have ha0 : (fun t ω ↦ a 0 (S (floorStep 1 t) ω)) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [a, S]
    have hb0 : (fun t ω ↦ b 0 (S (floorStep 1 t) ω)) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [b, S]
    rw [ha0, hb0]; exact hS_ito
  have hdS_sde : IsSensitivitySDE hFB a' da b' db 0 S (fun _ ↦ 0) dS := by
    rw [isSensitivitySDE_iff]
    have ha0 : (fun t ω ↦ da 0 (S t ω) + a' 0 (S t ω) * dS t ω) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext; simp [da, a', S, dS]
    have hb0 : (fun t ω ↦ db 0 (S t ω) + b' 0 (S t ω) * dS t ω) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext; simp [db, b', S, dS]
    rw [ha0, hb0]; exact hdS_ito
  have hhdS_sde : IsEulerSensitivitySDE hFB a' da b' db 0 1 S (fun _ ↦ 0) dS := by
    rw [isEulerSensitivitySDE_iff]
    have ha0 : (fun t ω ↦ da 0 (S (floorStep 1 t) ω) +
        a' 0 (S (floorStep 1 t) ω) * dS (floorStep 1 t) ω) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext; simp [da, a', S, dS]
    have hb0 : (fun t ω ↦ db 0 (S (floorStep 1 t) ω) +
        b' 0 (S (floorStep 1 t) ω) * dS (floorStep 1 t) ω) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext; simp [db, b', S, dS]
    rw [ha0, hb0]; exact hdS_ito
  have hddS_sde :
      IsSecondOrderSensitivitySDE hFB a' a'' da' dda b' b'' db' ddb 0 S dS (fun _ ↦ 1) ddS := by
    rw [isSecondOrderSensitivitySDE_iff]
    have ha0 : (fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda 0 (S t ω) (dS t ω)
        (ddS t ω)) = fun _ _ ↦ Real.sin 1 := by ext; simp [dda, da', a'', a', S, dS]
    have hb0 : (fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb 0 (S t ω) (dS t ω)
        (ddS t ω)) = fun _ _ ↦ Real.cos 1 := by ext; simp [ddb, db', b'', b', S, dS]
    rw [ha0, hb0]; exact hddS_ito
  have hhddS_sde :
      IsEulerSecondOrderSensitivitySDE hFB a' a'' da' dda b' b'' db' ddb 0 1
        S dS (fun _ ↦ 1) ddS := by
    rw [isEulerSecondOrderSensitivitySDE_iff]
    have ha0 : (fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda 0 (S (floorStep 1 t) ω)
        (dS (floorStep 1 t) ω) (ddS (floorStep 1 t) ω)) = fun _ _ ↦ Real.sin 1 := by
      ext; simp [dda, da', a'', a', S, dS]
    have hb0 : (fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb 0 (S (floorStep 1 t) ω)
        (dS (floorStep 1 t) ω) (ddS (floorStep 1 t) ω)) = fun _ _ ↦ Real.cos 1 := by
      ext; simp [ddb, db', b'', b', S, dS]
    rw [ha0, hb0]; exact hddS_ito
  refine ⟨Ω, inferInstance, inferInstance, P, inferInstance, ℱ, gluedWienerProcess,
    a, a', da, a'', da', dda, a''', dda', ddda,
    b, b', db, b'', db', ddb, b''', ddb', dddb,
    2, 2, 0, fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ),
    S, S, dS, dS, ddS, ddS, 1, 1,
    hFB, fun ω ↦ ⟨gluedWienerProcess_zero ω, continuous_gluedWienerProcess ω⟩,
    hbounds, hfa, hfb, ?_, zero_lt_one, zero_lt_one,
    memLp_const (1 : ℝ), memLp_const (0 : ℝ), memLp_const (1 : ℝ),
    hS_sde, hdS_sde, hddS_sde, hShat_sde, hhdS_sde, hhddS_sde⟩
  simp only [b', Real.cos_pi_div_two, sub_zero, one_mul, Real.sin_zero, neg_zero, ne_eq,
    neg_eq_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'

end SecondOrderNonVacuity

/-! ### Section 4.2 source-errata counterexample theorems (`SDE_analysis.tex:520, 527-528`) -/

section SourceErrataCounterexamples

/-- **Counterexample to `SDE_analysis.tex:520` ("positive integers $i, j, q_l$")**:
there exist smooth bounded coefficients $(a, b)$ satisfying `SensitivityCoeffBounds` such that no
finite sum of $k = 2$ forcing terms `HigherOrderForcingTerm 2` with strictly positive exponents
$q_0 \ge 1$ (in particular, under $i, j, q_l \ge 1$) can represent `secondOrderSensitivityDrift`,
because evaluating at $\dot{S} = \ddot{S} = 0$ annihilates every positive-exponent monomial while
$\ddot{a}(\pi/2, \pi/2) = -1 \ne 0$. -/
theorem not_exists_positive_index_secondOrderForcing :
    ∃ (a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ),
      SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb 1 1 ∧
      ∀ {ι : Type} (s : Finset ι) (terms : ι → HigherOrderForcingTerm 2),
        (∀ m ∈ s, 1 ≤ (terms m).q 0) →
        ¬ ∀ θ S dS ddS : ℝ,
          higherOrderSensitivityForcing s terms θ S (fun _ ↦ dS) + a' θ S * ddS =
            secondOrderSensitivityDrift a' a'' da' dda θ S dS ddS := by
  let a : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.sin S
  let a' : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.cos S
  let da : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.sin S
  let a'' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let da' : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.cos S
  let dda : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have htrig (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hbounds : SensitivityCoeffBounds a a' da a'' da' dda z z z z z z 1 1 := {
    L_a_nonneg := zero_le_one
    L_b_nonneg := zero_le_one
    hasDerivAt_a_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.sin θ)
    hasDerivAt_a_param := fun θ S ↦ (Real.hasDerivAt_sin θ).mul_const (Real.sin S)
    hasDerivAt_a'_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.sin θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_da_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.cos θ)
    hasDerivAt_da_param := fun θ S ↦
      ((Real.hasDerivAt_cos θ).mul_const (Real.sin S)).congr_deriv (neg_mul _ _)
    hasDerivAt_b_state := fun _ S ↦ hasDerivAt_const S 0
    hasDerivAt_b_param := fun θ _ ↦ hasDerivAt_const θ 0
    hasDerivAt_b'_state := fun _ S ↦ hasDerivAt_const S 0
    hasDerivAt_db_state := fun _ S ↦ hasDerivAt_const S 0
    hasDerivAt_db_param := fun θ _ ↦ hasDerivAt_const θ 0
    bound_a := fun θ S ↦ max_le (max_le (max_le (max_le
      (htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S))
      (htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S)))
      (by rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)))
      (htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S)))
      (by rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S))
    bound_b := fun _ _ ↦ by simp [z]
  }
  refine ⟨a, a', da, a'', da', dda, z, z, z, z, z, z, hbounds, ?_⟩
  intro ι s terms hpos heq
  have hspec := heq (Real.pi / 2) (Real.pi / 2) 0 0
  have hlhs : higherOrderSensitivityForcing s terms (Real.pi / 2) (Real.pi / 2) (fun _ ↦ 0) +
      a' (Real.pi / 2) (Real.pi / 2) * 0 = 0 := by
    rw [mul_zero, add_zero, higherOrderSensitivityForcing_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [HigherOrderForcingTerm.eval_apply]
    have hprod0 : (∏ l : Fin (2 - 1), (0 : ℝ) ^ (terms m).q l) = 0 := by
      have hq_ne : (terms m).q 0 ≠ 0 := Nat.pos_iff_ne_zero.mp (hpos m hm)
      rw [Fin.prod_univ_one]
      exact zero_pow hq_ne
    rw [hprod0, mul_zero, mul_zero]
  have hrhs : secondOrderSensitivityDrift a' a'' da' dda (Real.pi / 2) (Real.pi / 2) 0 0 = -1 := by
    simp [secondOrderSensitivityDrift_apply, dda, Real.sin_pi_div_two]
  linarith

private lemma exp_neg_poly_bounds {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) ≤ 1 ∧
      v * Real.exp (-v) ≤ 1 ∧
      v ^ 2 * Real.exp (-v) ≤ 3 ∧
      v ^ 3 * Real.exp (-v) ≤ 27 := by
  have h1 : 1 + v / 3 ≤ Real.exp (v / 3) := by linarith [Real.add_one_le_exp (v / 3)]
  have hnn : 0 ≤ 1 + v / 3 := by positivity
  have hcube : (1 + v / 3) ^ 3 ≤ (Real.exp (v / 3)) ^ 3 := pow_le_pow_left₀ hnn h1 3
  have hexp3 : (Real.exp (v / 3)) ^ 3 = Real.exp v := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpoly : 1 + v + v ^ 2 / 3 + v ^ 3 / 27 ≤ Real.exp v := by
    calc 1 + v + v ^ 2 / 3 + v ^ 3 / 27 = (1 + v / 3) ^ 3 := by ring
      _ ≤ Real.exp v := hcube.trans_eq hexp3
  have hmul_inv (x : ℝ) (hx : x ≤ Real.exp v) : x * Real.exp (-v) ≤ 1 := by
    calc x * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv 3
  refine ⟨by simpa using hmul_inv 1 (by linarith), hmul_inv v (by linarith),
    by linarith [hmul_inv (v ^ 2 / 3) (by linarith)],
    by linarith [hmul_inv (v ^ 3 / 27) (by linarith)]⟩

private def errata_a (θ S : ℝ) : ℝ :=
  (1 / 2 : ℝ) * θ ^ 2 * Real.exp (-(θ ^ 2 * (1 + S ^ 4))) * Real.sin (S ^ 2)
private def errata_a' (θ S : ℝ) : ℝ :=
  θ ^ 2 * Real.exp (-(θ ^ 2 * (1 + S ^ 4))) *
    (-2 * θ ^ 2 * S ^ 3 * Real.sin (S ^ 2) + S * Real.cos (S ^ 2))
private def errata_da (θ S : ℝ) : ℝ :=
  θ * (1 - θ ^ 2 * (1 + S ^ 4)) * Real.exp (-(θ ^ 2 * (1 + S ^ 4))) * Real.sin (S ^ 2)
private def errata_a'' (θ S : ℝ) : ℝ :=
  θ ^ 2 * Real.exp (-(θ ^ 2 * (1 + S ^ 4))) *
    ((8 * θ ^ 4 * S ^ 6 - 6 * θ ^ 2 * S ^ 2 - 2 * S ^ 2) * Real.sin (S ^ 2) +
      (1 - 8 * θ ^ 2 * S ^ 4) * Real.cos (S ^ 2))
private def errata_da' (θ S : ℝ) : ℝ :=
  θ * Real.exp (-(θ ^ 2 * (1 + S ^ 4))) *
    (4 * θ ^ 2 * S ^ 3 * (θ ^ 2 * (1 + S ^ 4) - 2) * Real.sin (S ^ 2) +
      2 * S * (1 - θ ^ 2 * (1 + S ^ 4)) * Real.cos (S ^ 2))
private def errata_dda (θ S : ℝ) : ℝ :=
  (1 - 5 * (θ ^ 2 * (1 + S ^ 4)) + 2 * (θ ^ 2 * (1 + S ^ 4)) ^ 2) *
    Real.exp (-(θ ^ 2 * (1 + S ^ 4))) * Real.sin (S ^ 2)
private def errata_ddda (θ S : ℝ) : ℝ :=
  Real.exp (-(θ ^ 2 * (1 + S ^ 4))) *
    (4 * θ ^ 2 * S ^ 3 * (-6 + 9 * (θ ^ 2 * (1 + S ^ 4)) - 2 * (θ ^ 2 * (1 + S ^ 4)) ^ 2) *
        Real.sin (S ^ 2) +
      2 * S * (1 - 5 * (θ ^ 2 * (1 + S ^ 4)) + 2 * (θ ^ 2 * (1 + S ^ 4)) ^ 2) *
        Real.cos (S ^ 2))

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hfg : ∀ u, f u = g u) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  subst heq; subst hd; exact h

private lemma errata_derivs (θ S : ℝ) :
    HasDerivAt (errata_a θ) (errata_a' θ S) S ∧
      HasDerivAt (fun x ↦ errata_a x S) (errata_da θ S) θ ∧
      HasDerivAt (errata_a' θ) (errata_a'' θ S) S ∧
      HasDerivAt (errata_da θ) (errata_da' θ S) S ∧
      HasDerivAt (fun x ↦ errata_da x S) (errata_dda θ S) θ ∧
      HasDerivAt (errata_dda θ) (errata_ddda θ S) S := by
  have hd_S2 (u : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
    hasDerivAt_congr (hasDerivAt_pow 2 u) (fun _ ↦ rfl) (by push_cast; ring)
  have hd_S3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * S ^ 2) S :=
    hasDerivAt_congr (hasDerivAt_pow 3 S) (fun _ ↦ rfl) (by push_cast; ring)
  have hd_S4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * S ^ 3) S :=
    hasDerivAt_congr (hasDerivAt_pow 4 S) (fun _ ↦ rfl) (by push_cast; ring)
  have hd_M : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 4) (4 * S ^ 3) S :=
    hasDerivAt_congr ((hasDerivAt_const S (1 : ℝ)).add hd_S4) (fun _ ↦ rfl) (by ring)
  have hd_sinS2 : HasDerivAt (fun x : ℝ ↦ Real.sin (x ^ 2)) (Real.cos (S ^ 2) * (2 * S)) S :=
    hasDerivAt_congr (HasDerivAt.comp S (Real.hasDerivAt_sin (S ^ 2)) (hd_S2 S))
      (fun _ ↦ rfl) (by dsimp [smul_eq_mul])
  have hd_cosS2 : HasDerivAt (fun x : ℝ ↦ Real.cos (x ^ 2)) (-Real.sin (S ^ 2) * (2 * S)) S :=
    hasDerivAt_congr (HasDerivAt.comp S (Real.hasDerivAt_cos (S ^ 2)) (hd_S2 S))
      (fun _ ↦ rfl) (by dsimp [smul_eq_mul])
  have hd_exp_S : HasDerivAt (fun x : ℝ ↦ Real.exp (-(θ ^ 2 * (1 + x ^ 4))))
      (Real.exp (-(θ ^ 2 * (1 + S ^ 4))) * (-(θ ^ 2 * (4 * S ^ 3)))) S :=
    hasDerivAt_congr (HasDerivAt.comp S (Real.hasDerivAt_exp _) ((hd_M.const_mul (θ ^ 2)).neg))
      (fun _ ↦ rfl) (by dsimp [smul_eq_mul])
  have hd_exp_θ : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 * (1 + S ^ 4))))
      (Real.exp (-(θ ^ 2 * (1 + S ^ 4))) * (-(2 * θ * (1 + S ^ 4)))) θ :=
    hasDerivAt_congr
      (HasDerivAt.comp θ (Real.hasDerivAt_exp _) (((hd_S2 θ).mul_const (1 + S ^ 4)).neg))
      (fun _ ↦ rfl) (by dsimp [smul_eq_mul])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold errata_a errata_a'
    exact hasDerivAt_congr ((hd_exp_S.const_mul ((1 / 2 : ℝ) * θ ^ 2)).mul hd_sinS2)
      (fun _ ↦ by dsimp) (by ring)
  · unfold errata_a errata_da
    exact hasDerivAt_congr ((((hd_S2 θ).const_mul (1 / 2 : ℝ)).mul hd_exp_θ).mul_const
      (Real.sin (S ^ 2))) (fun _ ↦ rfl) (by ring)
  · unfold errata_a' errata_a''
    have hinner : HasDerivAt
        (fun x : ℝ ↦ -2 * θ ^ 2 * x ^ 3 * Real.sin (x ^ 2) + x * Real.cos (x ^ 2))
        ((-2 * θ ^ 2 * (3 * S ^ 2)) * Real.sin (S ^ 2) +
          (-2 * θ ^ 2 * S ^ 3) * (Real.cos (S ^ 2) * (2 * S)) +
          (1 * Real.cos (S ^ 2) + S * (-Real.sin (S ^ 2) * (2 * S)))) S :=
      hasDerivAt_congr
        (((hd_S3.const_mul (-2 * θ ^ 2)).mul hd_sinS2).add ((hasDerivAt_id S).mul hd_cosS2))
        (fun _ ↦ rfl) (by dsimp [smul_eq_mul])
    exact hasDerivAt_congr ((hd_exp_S.const_mul (θ ^ 2)).mul hinner)
      (fun _ ↦ by dsimp) (by ring)
  · unfold errata_da errata_da'
    have hf1 : HasDerivAt (fun x : ℝ ↦ θ * (1 - θ ^ 2 * (1 + x ^ 4)))
        (θ * (-(θ ^ 2 * (4 * S ^ 3)))) S :=
      hasDerivAt_congr (((hasDerivAt_const S (1 : ℝ)).sub (hd_M.const_mul (θ ^ 2))).const_mul θ)
        (fun _ ↦ by dsimp) (by ring)
    exact hasDerivAt_congr ((hf1.mul hd_exp_S).mul hd_sinS2)
      (fun _ ↦ by dsimp) (by dsimp [smul_eq_mul]; ring)
  · unfold errata_da errata_dda
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 * (1 + S ^ 4)) (-(2 * θ * (1 + S ^ 4))) θ :=
      hasDerivAt_congr ((hasDerivAt_const θ (1 : ℝ)).sub ((hd_S2 θ).mul_const (1 + S ^ 4)))
        (fun _ ↦ by dsimp) (by ring)
    have hf1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x ^ 2 * (1 + S ^ 4)))
        (1 * (1 - θ ^ 2 * (1 + S ^ 4)) + θ * (-(2 * θ * (1 + S ^ 4)))) θ :=
      hasDerivAt_congr ((hasDerivAt_id θ).mul hsub)
        (fun _ ↦ rfl) (by dsimp [smul_eq_mul])
    exact hasDerivAt_congr ((hf1.mul hd_exp_θ).mul_const (Real.sin (S ^ 2)))
      (fun _ ↦ by dsimp) (by ring)
  · unfold errata_dda errata_ddda
    have hv : HasDerivAt (fun x : ℝ ↦ θ ^ 2 * (1 + x ^ 4)) (θ ^ 2 * (4 * S ^ 3)) S :=
      hd_M.const_mul (θ ^ 2)
    have hv2 : HasDerivAt (fun x : ℝ ↦ (θ ^ 2 * (1 + x ^ 4)) ^ 2)
        (2 * (θ ^ 2 * (1 + S ^ 4)) ^ 1 * (θ ^ 2 * (4 * S ^ 3))) S :=
      hasDerivAt_congr (HasDerivAt.comp S (hasDerivAt_pow 2 (θ ^ 2 * (1 + S ^ 4))) hv)
        (fun _ ↦ rfl) (by push_cast; dsimp [smul_eq_mul])
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 5 * (θ ^ 2 * (1 + x ^ 4)))
        (-(5 * (θ ^ 2 * (4 * S ^ 3)))) S :=
      hasDerivAt_congr ((hasDerivAt_const S (1 : ℝ)).sub (hv.const_mul 5))
        (fun _ ↦ by dsimp) (by ring)
    have hpoly : HasDerivAt
        (fun x : ℝ ↦ 1 - 5 * (θ ^ 2 * (1 + x ^ 4)) + 2 * (θ ^ 2 * (1 + x ^ 4)) ^ 2)
        (-(5 * (θ ^ 2 * (4 * S ^ 3))) +
          2 * (2 * (θ ^ 2 * (1 + S ^ 4)) ^ 1 * (θ ^ 2 * (4 * S ^ 3)))) S :=
      hasDerivAt_congr (h1.add (hv2.const_mul 2))
        (fun _ ↦ rfl) (by dsimp [smul_eq_mul])
    exact hasDerivAt_congr ((hpoly.mul hd_exp_S).mul hd_sinS2)
      (fun _ ↦ by dsimp) (by dsimp [smul_eq_mul]; ring)

private lemma abs_mul_trig_le_one {x t : ℝ} (ht : |t| ≤ 1) : |x * t| ≤ |x| := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ht (abs_nonneg x)).trans_eq (mul_one _)

private lemma errata_bound_a (θ S : ℝ) :
    max (max (max (max |errata_a' θ S| |errata_da θ S|) |errata_a'' θ S|) |errata_da' θ S|)
      |errata_dda θ S| ≤ 350 := by
  let M : ℝ := 1 + S ^ 4
  let v : ℝ := θ ^ 2 * M
  have hS4_nn : 0 ≤ S ^ 4 := by positivity
  have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith
  have hv_nn : 0 ≤ v := by dsimp [v]; positivity
  obtain ⟨he0, he1, he2, he3⟩ := exp_neg_poly_bounds hv_nn
  have hexp_pos : 0 < Real.exp (-v) := Real.exp_pos _
  have hS2_le : S ^ 2 ≤ M := by dsimp [M]; nlinarith [sq_nonneg (S ^ 2 - 1)]
  have hS3_le : |S| ^ 3 ≤ 2 * M := by
    have hsq : |S| ^ 2 = S ^ 2 := sq_abs S
    have hsq4 : |S| ^ 4 = S ^ 4 := by calc |S| ^ 4 = (|S| ^ 2) ^ 2 := by ring
      _ = S ^ 4 := by rw [hsq]; ring
    have h0 : 0 ≤ |S| ^ 2 * (|S| - 1) ^ 2 := by positivity
    have h1 : 2 * |S| ^ 3 ≤ S ^ 2 + S ^ 4 := by nlinarith
    dsimp [M]; linarith
  have hθ2_le_v : θ ^ 2 ≤ v :=
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM_ge1 (sq_nonneg θ)
  have hθ_le : |θ| ≤ 1 + v := by
    have : |θ| ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg (|θ| - 1), sq_abs θ]
    linarith
  have hθS_le : 2 * (|θ| * |S|) ≤ 1 + v := by
    have h1 : 2 * (|θ| * |S|) ≤ 1 + θ ^ 2 * S ^ 2 := by
      nlinarith [sq_nonneg (|θ| * |S| - 1), sq_abs θ, sq_abs S]
    have h2 : θ ^ 2 * S ^ 2 ≤ v := mul_le_mul_of_nonneg_left hS2_le (sq_nonneg θ)
    linarith
  have hsin : |Real.sin (S ^ 2)| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos (S ^ 2)| ≤ 1 := Real.abs_cos_le_one _
  refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
  · -- `|errata_a' θ S| ≤ 350`
    unfold errata_a'
    change |θ ^ 2 * Real.exp (-v) *
      (-2 * θ ^ 2 * S ^ 3 * Real.sin (S ^ 2) + S * Real.cos (S ^ 2))| ≤ 350
    rw [abs_mul, abs_mul, abs_of_pos hexp_pos, abs_pow, sq_abs]
    have hS1_le : |S| ≤ 2 * M := by
      have : |S| ≤ 1 + S ^ 2 := by nlinarith [sq_nonneg (|S| - 1), sq_abs S]
      linarith
    have ht1 : |-2 * θ ^ 2 * S ^ 3 * Real.sin (S ^ 2)| ≤ 4 * v :=
      (abs_mul_trig_le_one hsin).trans (by
        rw [abs_mul, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num, abs_pow, sq_abs, abs_pow]
        have h1 : θ ^ 2 * |S| ^ 3 ≤ θ ^ 2 * (2 * M) :=
          mul_le_mul_of_nonneg_left hS3_le (sq_nonneg θ)
        have h2 : θ ^ 2 * (2 * M) = 2 * v := by dsimp [v]; ring
        linarith)
    have ht2 : |S * Real.cos (S ^ 2)| ≤ 2 * M := (abs_mul_trig_le_one hcos).trans hS1_le
    have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hm1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg θ)
    have hm2 : θ ^ 2 * (4 * v + 2 * M) = 4 * (θ ^ 2 * v) + 2 * v := by dsimp [v]; ring
    have hm3 : θ ^ 2 * v ≤ v ^ 2 := (mul_le_mul_of_nonneg_right hθ2_le_v hv_nn).trans_eq (sq v).symm
    have hm4 : θ ^ 2 * |-2 * θ ^ 2 * S ^ 3 * Real.sin (S ^ 2) + S * Real.cos (S ^ 2)| ≤
        4 * v ^ 2 + 2 * v := by linarith
    have hm5 : θ ^ 2 * Real.exp (-v) *
        |-2 * θ ^ 2 * S ^ 3 * Real.sin (S ^ 2) + S * Real.cos (S ^ 2)| ≤
        4 * (v ^ 2 * Real.exp (-v)) + 2 * (v * Real.exp (-v)) := by
      rw [mul_right_comm]; exact (mul_le_mul_of_nonneg_right hm4 hexp_pos.le).trans_eq (by ring)
    linarith
  · -- `|errata_da θ S| ≤ 350`
    unfold errata_da
    change |θ * (1 - v) * Real.exp (-v) * Real.sin (S ^ 2)| ≤ 350
    refine (abs_mul_trig_le_one hsin).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hexp_pos]
    have h1mv : |1 - v| ≤ 1 + v := by rw [abs_le]; constructor <;> linarith
    have hm2 : |θ| * |1 - v| * Real.exp (-v) ≤
        Real.exp (-v) + 2 * (v * Real.exp (-v)) + v ^ 2 * Real.exp (-v) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul hθ_le h1mv (abs_nonneg _) (by positivity))
        hexp_pos.le).trans_eq (by ring)
    linarith
  · -- `|errata_a'' θ S| ≤ 350`
    unfold errata_a''
    change |θ ^ 2 * Real.exp (-v) *
      ((8 * θ ^ 4 * S ^ 6 - 6 * θ ^ 2 * S ^ 2 - 2 * S ^ 2) * Real.sin (S ^ 2) +
        (1 - 8 * θ ^ 2 * S ^ 4) * Real.cos (S ^ 2))| ≤ 350
    rw [abs_mul, abs_mul, abs_of_pos hexp_pos, abs_pow, sq_abs]
    have hS4_le : S ^ 4 ≤ M := by dsimp [M]; linarith
    have ht1 : |(8 * θ ^ 4 * S ^ 6 - 6 * θ ^ 2 * S ^ 2 - 2 * S ^ 2) * Real.sin (S ^ 2)| ≤
        8 * θ ^ 4 * S ^ 6 + 6 * θ ^ 2 * S ^ 2 + 2 * S ^ 2 := by
      refine (abs_mul_trig_le_one hsin).trans ?_
      have : 0 ≤ θ ^ 4 * S ^ 6 := by positivity
      have : 0 ≤ θ ^ 2 * S ^ 2 := by positivity
      have : 0 ≤ S ^ 2 := sq_nonneg S
      rw [abs_le]; constructor <;> linarith
    have ht2 : |(1 - 8 * θ ^ 2 * S ^ 4) * Real.cos (S ^ 2)| ≤ 1 + 8 * θ ^ 2 * S ^ 4 := by
      refine (abs_mul_trig_le_one hcos).trans ?_
      have : 0 ≤ θ ^ 2 * S ^ 4 := by positivity
      rw [abs_le]; constructor <;> linarith
    have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hb6 : θ ^ 6 * S ^ 6 ≤ v ^ 3 := by
      have hS6 : S ^ 6 ≤ M ^ 3 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg S) hS2_le 3
      exact (mul_le_mul_of_nonneg_left hS6 (by positivity)).trans_eq (by dsimp [v]; ring)
    have hb42 : θ ^ 4 * S ^ 2 ≤ v ^ 2 := by
      have hM2 : S ^ 2 ≤ M ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans_eq (by dsimp [v]; ring)
    have hb44 : θ ^ 4 * S ^ 4 ≤ v ^ 2 := by
      have hM2 : S ^ 4 ≤ M ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans_eq (by dsimp [v]; ring)
    have hb22 : θ ^ 2 * S ^ 2 ≤ v := mul_le_mul_of_nonneg_left hS2_le (sq_nonneg θ)
    have hm1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg θ)
    have hm2 : θ ^ 2 * ((8 * θ ^ 4 * S ^ 6 + 6 * θ ^ 2 * S ^ 2 + 2 * S ^ 2) +
          (1 + 8 * θ ^ 2 * S ^ 4)) =
        8 * (θ ^ 6 * S ^ 6) + 6 * (θ ^ 4 * S ^ 2) + 2 * (θ ^ 2 * S ^ 2) + θ ^ 2 +
          8 * (θ ^ 4 * S ^ 4) := by ring
    have hm3 : θ ^ 2 *
        |(8 * θ ^ 4 * S ^ 6 - 6 * θ ^ 2 * S ^ 2 - 2 * S ^ 2) * Real.sin (S ^ 2) +
          (1 - 8 * θ ^ 2 * S ^ 4) * Real.cos (S ^ 2)| ≤
        8 * v ^ 3 + 14 * v ^ 2 + 3 * v := by linarith
    have hm4 : θ ^ 2 * Real.exp (-v) *
        |(8 * θ ^ 4 * S ^ 6 - 6 * θ ^ 2 * S ^ 2 - 2 * S ^ 2) * Real.sin (S ^ 2) +
          (1 - 8 * θ ^ 2 * S ^ 4) * Real.cos (S ^ 2)| ≤
        8 * (v ^ 3 * Real.exp (-v)) + 14 * (v ^ 2 * Real.exp (-v)) +
          3 * (v * Real.exp (-v)) := by
      rw [mul_right_comm]; exact (mul_le_mul_of_nonneg_right hm3 hexp_pos.le).trans_eq (by ring)
    linarith
  · -- `|errata_da' θ S| ≤ 350`
    unfold errata_da'
    change |θ * Real.exp (-v) *
      (4 * θ ^ 2 * S ^ 3 * (v - 2) * Real.sin (S ^ 2) +
        2 * S * (1 - v) * Real.cos (S ^ 2))| ≤ 350
    rw [abs_mul, abs_mul, abs_of_pos hexp_pos]
    have hθ3S3 : |θ| * (θ ^ 2 * |S| ^ 3) ≤ 2 * v + 2 * v ^ 2 := by
      have h1 : θ ^ 2 * |S| ^ 3 ≤ 2 * v :=
        (mul_le_mul_of_nonneg_left hS3_le (sq_nonneg θ)).trans_eq (by dsimp [v]; ring)
      exact (mul_le_mul hθ_le h1 (by positivity) (by positivity)).trans_eq (by ring)
    have hvm2 : |v - 2| ≤ v + 2 := by rw [abs_le]; constructor <;> linarith
    have h1mv : |1 - v| ≤ 1 + v := by rw [abs_le]; constructor <;> linarith
    have ht1 : |θ| * |4 * θ ^ 2 * S ^ 3 * (v - 2) * Real.sin (S ^ 2)| ≤
        16 * v + 24 * v ^ 2 + 8 * v ^ 3 := by
      have htr := mul_le_mul_of_nonneg_left
        (abs_mul_trig_le_one (x := 4 * θ ^ 2 * S ^ 3 * (v - 2)) hsin) (abs_nonneg θ)
      refine htr.trans ?_
      rw [abs_mul, show |4 * θ ^ 2 * S ^ 3| = 4 * (θ ^ 2 * |S| ^ 3) by
        rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num, abs_pow, sq_abs, abs_pow]; ring]
      calc |θ| * (4 * (θ ^ 2 * |S| ^ 3) * |v - 2|)
          = 4 * ((|θ| * (θ ^ 2 * |S| ^ 3)) * |v - 2|) := by ring
        _ ≤ 4 * ((2 * v + 2 * v ^ 2) * (v + 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hθ3S3 hvm2 (abs_nonneg _) (by positivity)) (by norm_num)
        _ = 16 * v + 24 * v ^ 2 + 8 * v ^ 3 := by ring
    have ht2 : |θ| * |2 * S * (1 - v) * Real.cos (S ^ 2)| ≤ 1 + 2 * v + v ^ 2 := by
      have htr := mul_le_mul_of_nonneg_left
        (abs_mul_trig_le_one (x := 2 * S * (1 - v)) hcos) (abs_nonneg θ)
      refine htr.trans ?_
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc |θ| * (2 * |S| * |1 - v|)
          = (2 * (|θ| * |S|)) * |1 - v| := by ring
        _ ≤ (1 + v) * (1 + v) := mul_le_mul hθS_le h1mv (abs_nonneg _) (by positivity)
        _ = 1 + 2 * v + v ^ 2 := by ring
    have hsum : |θ| *
        |4 * θ ^ 2 * S ^ 3 * (v - 2) * Real.sin (S ^ 2) + 2 * S * (1 - v) * Real.cos (S ^ 2)| ≤
        1 + 18 * v + 25 * v ^ 2 + 8 * v ^ 3 := by
      have := mul_le_mul_of_nonneg_left (abs_add_le
        (4 * θ ^ 2 * S ^ 3 * (v - 2) * Real.sin (S ^ 2))
        (2 * S * (1 - v) * Real.cos (S ^ 2))) (abs_nonneg θ)
      linarith
    have hm := mul_le_mul_of_nonneg_right hsum hexp_pos.le
    have hexp_dist : |θ| * Real.exp (-v) *
        |4 * θ ^ 2 * S ^ 3 * (v - 2) * Real.sin (S ^ 2) + 2 * S * (1 - v) * Real.cos (S ^ 2)| ≤
        Real.exp (-v) + 18 * (v * Real.exp (-v)) + 25 * (v ^ 2 * Real.exp (-v)) +
          8 * (v ^ 3 * Real.exp (-v)) := by
      calc |θ| * Real.exp (-v) *
            |4 * θ ^ 2 * S ^ 3 * (v - 2) * Real.sin (S ^ 2) + 2 * S * (1 - v) * Real.cos (S ^ 2)|
          = (|θ| *
              |4 * θ ^ 2 * S ^ 3 * (v - 2) * Real.sin (S ^ 2) +
                2 * S * (1 - v) * Real.cos (S ^ 2)|) * Real.exp (-v) := by ring
        _ ≤ (1 + 18 * v + 25 * v ^ 2 + 8 * v ^ 3) * Real.exp (-v) := hm
        _ = Real.exp (-v) + 18 * (v * Real.exp (-v)) + 25 * (v ^ 2 * Real.exp (-v)) +
              8 * (v ^ 3 * Real.exp (-v)) := by ring
    linarith
  · -- `|errata_dda θ S| ≤ 350`
    unfold errata_dda
    change |(1 - 5 * v + 2 * v ^ 2) * Real.exp (-v) * Real.sin (S ^ 2)| ≤ 350
    refine (abs_mul_trig_le_one hsin).trans ?_
    rw [abs_mul, abs_of_pos hexp_pos]
    have hp : |1 - 5 * v + 2 * v ^ 2| ≤ 1 + 5 * v + 2 * v ^ 2 := by
      have : 0 ≤ v ^ 2 := sq_nonneg v
      rw [abs_le]; constructor <;> linarith
    have hm : |1 - 5 * v + 2 * v ^ 2| * Real.exp (-v) ≤
        Real.exp (-v) + 5 * (v * Real.exp (-v)) + 2 * (v ^ 2 * Real.exp (-v)) :=
      (mul_le_mul_of_nonneg_right hp hexp_pos.le).trans_eq (by ring)
    linarith

/-- **Counterexample to `SDE_analysis.tex:527-528` ("partial derivatives up to the $k$-th order
are uniformly bounded")**: constructs smooth functions
$a(\theta, S) = \frac{1}{2}\theta^2 e^{-\theta^2(1 + S^4)}\sin(S^2)$ and $b(\theta, S) = 0$
satisfying `SensitivityCoeffBounds` (all partial derivatives up to order $k = 2$ exist everywhere
and are uniformly bounded on $\mathbb{R}^2$), together with the exact third-order state derivative
$\ddot{a}'(\theta, S) = \partial_S \ddot{a}(\theta, S)$, such that:
1. $\ddot{a}(0, \cdot)$ is **not** globally Lipschitz on $\mathbb{R}$ (`¬ ∃ K, LipschitzWith K
   (dda 0)`), refuting the claim in `SDE_analysis.tex:527-528` that $k$-th order derivative bounds
   make the $k$-th order forcing coefficients globally Lipschitz in $S$; and
2. the $(k + 1)$-st order derivative $\ddot{a}'$ is **not** uniformly bounded on $\mathbb{R}^2$. -/
theorem exists_sensitivityCoeffBounds_not_lipschitz_dda :
    ∃ (a a' da a'' da' dda ddda b b' db b'' db' ddb : ℝ → ℝ → ℝ) (L_a L_b : ℝ),
      SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b ∧
      (∀ θ S, HasDerivAt (dda θ) (ddda θ S) S) ∧
      (¬ ∃ K : ℝ≥0, LipschitzWith K (dda 0)) ∧
      (¬ ∃ C : ℝ, ∀ θ S, |ddda θ S| ≤ C) := by
  let z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hbounds : SensitivityCoeffBounds errata_a errata_a' errata_da errata_a'' errata_da'
      errata_dda z z z z z z 350 0 :=
    ⟨by norm_num, le_rfl, fun θ S ↦ (errata_derivs θ S).1, fun θ S ↦ (errata_derivs θ S).2.1,
      fun θ S ↦ (errata_derivs θ S).2.2.1, fun θ S ↦ (errata_derivs θ S).2.2.2.1,
      fun θ S ↦ (errata_derivs θ S).2.2.2.2.1, fun _ S ↦ hasDerivAt_const S 0,
      fun θ _ ↦ hasDerivAt_const θ 0, fun _ S ↦ hasDerivAt_const S 0,
      fun _ S ↦ hasDerivAt_const S 0, fun θ _ ↦ hasDerivAt_const θ 0, errata_bound_a,
      fun _ _ ↦ by simp [z]⟩
  refine ⟨errata_a, errata_a', errata_da, errata_a'', errata_da', errata_dda, errata_ddda,
    z, z, z, z, z, z, 350, 0, hbounds, fun θ S ↦ (errata_derivs θ S).2.2.2.2.2, ?_, ?_⟩
  · rintro ⟨K, hlip⟩
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((K : ℝ) ^ 2 * Real.pi + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    let x : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ) + Real.pi / 2)
    let y : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ))
    have hx_sq : x ^ 2 = 2 * Real.pi * (n : ℝ) + Real.pi / 2 := Real.sq_sqrt (by positivity)
    have hy_sq : y ^ 2 = 2 * Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hdda_x : errata_dda 0 x = 1 := by
      unfold errata_dda; rw [hx_sq]
      have hsin1 : Real.sin (2 * Real.pi * (n : ℝ) + Real.pi / 2) = 1 := by
        rw [add_comm, mul_comm (2 * Real.pi) (n : ℝ), Real.sin_add_nat_mul_two_pi,
          Real.sin_pi_div_two]
      simp [hsin1]
    have hdda_y : errata_dda 0 y = 0 := by
      unfold errata_dda; rw [hy_sq]
      have hsin0 : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
        simpa [mul_comm] using Real.sin_add_nat_mul_two_pi 0 n
      simp [hsin0]
    have hdist_ge : 1 ≤ (K : ℝ) * |x - y| := by
      have h := hlip.dist_le_mul x y
      rwa [Real.dist_eq, Real.dist_eq, hdda_x, hdda_y, sub_zero, abs_one] at h
    have hx_gt_y : y < x := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hxy_diff : (x - y) * (x + y) = Real.pi / 2 := by linear_combination hx_sq - hy_sq
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hx_pos : 0 < x := hy_pos.trans hx_gt_y
    have hKpi_lt : (K : ℝ) * (Real.pi / 2) < 2 * y := by
      have hsq_lt : ((K : ℝ) * (Real.pi / 2)) ^ 2 < (2 * y) ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hn (show (0 : ℝ) < 8 * Real.pi by positivity)
        have h4y2 : (2 * y) ^ 2 = 8 * Real.pi * (n : ℝ) := by linear_combination 4 * hy_sq
        rw [h4y2]; nlinarith [sq_nonneg ((K : ℝ) * Real.pi)]
      nlinarith [NNReal.coe_nonneg K]
    have hprod_lt : (K : ℝ) * (x - y) < 1 := by
      have h2 : (K : ℝ) * (x - y) * (x + y) < x + y := by
        calc (K : ℝ) * (x - y) * (x + y) = (K : ℝ) * ((x - y) * (x + y)) := by ring
          _ = (K : ℝ) * (Real.pi / 2) := by rw [hxy_diff]
          _ < 2 * y := hKpi_lt
          _ < x + y := by linarith
      exact (mul_lt_iff_lt_one_left (add_pos hx_pos hy_pos)).mp (by linarith)
    rw [abs_of_pos (sub_pos.mpr hx_gt_y)] at hdist_ge; linarith
  · rintro ⟨C, hC⟩
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((|C| + 1) ^ 2 / (8 * Real.pi))
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    let S : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ))
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hS_sq : S ^ 2 = 2 * Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hcos1 : Real.cos (S ^ 2) = 1 := by
      rw [hS_sq]; simpa [mul_comm] using Real.cos_add_nat_mul_two_pi 0 n
    have hddda_val : errata_ddda 0 S = 2 * S := by unfold errata_ddda; simp [hcos1]
    have hbound := hC 0 S
    rw [hddda_val, abs_of_pos (by positivity)] at hbound
    have hS_gt : |C| + 1 < 2 * S := by
      have hsq : (|C| + 1) ^ 2 < (2 * S) ^ 2 := by
        have hm := (div_lt_iff₀ (show (0 : ℝ) < 8 * Real.pi by positivity)).mp hn
        linarith [show (2 * S) ^ 2 = (n : ℝ) * (8 * Real.pi) by linear_combination 4 * hS_sq]
      nlinarith [abs_nonneg C]
    linarith [le_abs_self C]

end SourceErrataCounterexamples

end Papers.arxiv_2411_15930

end
end
