module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.PdmpProcessMeas
public import Papers.arxiv_2406_12493.PdmpRateGoodness
public import Papers.arxiv_2406_12493.PoissonPathLDP
public import PaperLib.Probability.LargeDeviations.InverseContraction

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Data.EReal.Operations

/-!
# Time-Rescaling Map $\Psi$ and Localized PDMP Large Deviation Bounds

Constructs the global time-rescaling map
$\Psi : \Upsilon \to \tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$ (`timeRescaleMap`) on
uniformly positive-rate PDMP systems, proves its continuity, injectivity, and exact pushforward
to the $M$-channel rescaled Poisson law `scaledPoissonLaw`, deduces the full LDP via the inverse
contraction principle, and proves localized closed-set upper bounds and open-set lower bounds for
general PDMP systems via rate clamping (`arXiv:2406.12493v1`, Section 4).

## Main declarations

- `timeRescaleMap`, `timeRescaleMap_apply`, `continuous_timeRescaleMap`,
  `injective_timeRescaleMap`, `pdmpLaw_map_timeRescaleMap_eq`
- `hasLDP_pdmpLaw_of_posRate`
- `pdmpLaw_upper_bound_of_posRate_on`, `pdmpLaw_lower_bound_of_posRate_on`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 4.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Time-Rescaling Map $\Psi$ on Uniformly Positive-Rate Systems -/

section UniformPositiveRate

private lemma tendsto_invSpeedReal_nat_zero :
    Tendsto (fun N : ℕ ↦ invSpeedReal (N : ℝ)) atTop (𝓝 0) :=
  tendsto_invSpeedReal_zero.comp tendsto_natCast_atTop_atTop

private lemma cumulIntensity_strictMono_of_pos {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M) :
    StrictMono (cumulIntensity sys ω α) := by
  intro t₁ t₂ hlt
  have hge := cumulIntensity_sub_ge_of_rate_ge sys ω α (T := (t₂ : ℝ)) (eps := ε)
    (fun s _ ↦ hpos α _ _) hlt.le le_rfl
  have hdiff : 0 < (t₂ : ℝ) - (t₁ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
  linarith [mul_pos hε hdiff]

private lemma cumulIntensity_invCumulIntensity_of_pos {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M)
    (r : ℝ≥0) :
    cumulIntensity sys ω α (invCumulIntensity sys ω α (r : ℝ)) = (r : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / ε)
  have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (T := (n : ℝ)) (eps := ε)
    (fun s _ ↦ hpos α _ _) (zero_le (a := (n : ℝ≥0))) le_rfl
  simp only [cumulIntensity_zero, sub_zero, NNReal.coe_zero, NNReal.coe_natCast] at hstep
  have hr_le : (r : ℝ) ≤ cumulIntensity sys ω α (Real.toNNReal (n : ℝ)) := by
    rw [Real.toNNReal_natCast]
    have hle : (r : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
    linarith
  exact cumulIntensity_invCumulIntensity sys ω α (NNReal.coe_nonneg r) hr_le

private def cumulIso {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M) :
    ProbabilityTheory.SkorokhodSpace.TimeChange where
  toFun t := Real.toNNReal (cumulIntensity sys ω α t)
  invFun r := invCumulIntensity sys ω α (r : ℝ)
  left_inv t := by
    dsimp only
    rw [Real.coe_toNNReal _ (cumulIntensity_nonneg sys ω α t)]
    exact invCumulIntensity_cumulIntensity sys ω α hε (fun s _ ↦ hpos α _ _) le_rfl
  right_inv r := by
    dsimp only
    rw [cumulIntensity_invCumulIntensity_of_pos sys hε hpos ω α r, Real.toNNReal_coe]
  map_rel_iff' {t₁ t₂} := by
    change Real.toNNReal (cumulIntensity sys ω α t₁) ≤
      Real.toNNReal (cumulIntensity sys ω α t₂) ↔ t₁ ≤ t₂
    rw [← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (cumulIntensity_nonneg sys ω α t₁),
      Real.coe_toNNReal _ (cumulIntensity_nonneg sys ω α t₂)]
    exact (cumulIntensity_strictMono_of_pos sys hε hpos ω α).le_iff_le

private lemma cumulIso_apply {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M)
    (t : ℝ≥0) :
    cumulIso sys hε hpos ω α t = Real.toNNReal (cumulIntensity sys ω α t) := rfl

private lemma cumulIso_symm_apply {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M)
    (r : ℝ≥0) :
    (cumulIso sys hε hpos ω α).symm r = invCumulIntensity sys ω α (r : ℝ) := rfl

private lemma coe_cumulIso_symm_le {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M)
    (r : ℝ≥0) :
    ((cumulIso sys hε hpos ω α).symm r : ℝ) ≤ (r : ℝ) / ε := by
  let t : ℝ≥0 := (cumulIso sys hε hpos ω α).symm r
  have hge := cumulIntensity_sub_ge_of_rate_ge sys ω α (T := (t : ℝ)) (eps := ε)
    (fun s _ ↦ hpos α _ _) (zero_le (a := t)) le_rfl
  simp only [cumulIntensity_zero, sub_zero, NNReal.coe_zero] at hge
  have hct : cumulIntensity sys ω α t = (r : ℝ) :=
    cumulIntensity_invCumulIntensity_of_pos sys hε hpos ω α r
  rw [hct] at hge
  exact (le_div_iff₀' hε).mpr hge

/-- Global time-rescaling map
$\Psi : \Upsilon \to \tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$, defined channelwise by
$\Psi(\omega)_\alpha(r) = z_\alpha(\Lambda_\alpha^{-1}(\omega, r))$ when every reaction rate
is uniformly bounded below by $\varepsilon > 0$. -/
def timeRescaleMap {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M) :
    MonotoneCadlagHalfLine where
  toSkorokhod :=
    ⟨fun r ↦ ω.flux α ((cumulIso sys hε hpos ω α).symm r),
      ProbabilityTheory.isCadlag_comp_continuous_strictMono (ω.flux α).toSkorokhod.isCadlag
        (cumulIso sys hε hpos ω α).symm.continuous
        (cumulIso sys hε hpos ω α).symm.strictMono⟩
  map_zero' := by
    have h0 : (cumulIso sys hε hpos ω α).symm 0 = 0 :=
      OrderIso.map_bot (cumulIso sys hε hpos ω α).symm
    change ω.flux α ((cumulIso sys hε hpos ω α).symm 0) = 0
    rw [h0, (ω.flux α).map_zero]
  monotone' := (ω.flux α).monotone.comp (cumulIso sys hε hpos ω α).symm.monotone

/-- Pointwise evaluation of `timeRescaleMap`:
`timeRescaleMap sys hε hpos ω α r = timeRescaleFlux sys ω α (r : ℝ)`. -/
@[simp]
theorem timeRescaleMap_apply {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) (α : Fin M)
    (r : ℝ≥0) :
    timeRescaleMap sys hε hpos ω α r = timeRescaleFlux sys ω α (r : ℝ) := by
  change ω.flux α ((cumulIso sys hε hpos ω α).symm r) = _
  rw [cumulIso_symm_apply, timeRescaleFlux_def]

private lemma ae_continuousAt_toNNReal_conc {M d m : ℕ} {sys : PdmpSystem M d m}
    (ω : PdmpTrajectory sys) :
    ∀ᵐ s : ℝ ∂volume, 0 < s → ContinuousAt ω.conc (Real.toNNReal s) := by
  let D : Set ℝ≥0 := { t : ℝ≥0 | ¬ ContinuousAt ω.conc t }
  have hDc : D.Countable := countable_not_continuousAt_of_isCadlag ω.conc.isCadlag
  have hnull : volume ((fun t : ℝ≥0 ↦ (t : ℝ)) '' D) = 0 :=
    (hDc.image _).measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, not_forall] at hs
  rcases hs with ⟨hs0, hdisc⟩
  exact ⟨Real.toNNReal s, hdisc, Real.coe_toNNReal s hs0.le⟩

private lemma tendsto_cumulIntensity_of_tendsto_traj {M d m : ℕ} (sys : PdmpSystem M d m)
    {ω : ℕ → PdmpTrajectory sys} {ω₀ : PdmpTrajectory sys}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (α : Fin M) (t : ℝ≥0) :
    Tendsto (fun n ↦ cumulIntensity sys (ω n) α t) atTop (𝓝 (cumulIntensity sys ω₀ α t)) := by
  have hx_lim : Tendsto (fun n ↦ (ω n).conc) atTop (𝓝 ω₀.conc) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp
      ((PdmpTrajectory.isInducing_embed (sys := sys)).tendsto_nhds_iff.mp hω)
  have hu_lim : Tendsto (fun n ↦ (ω n).slow) atTop (𝓝 ω₀.slow) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp
      ((PdmpTrajectory.isInducing_embed (sys := sys)).tendsto_nhds_iff.mp hω)
  let F : ℕ → ℝ → ℝ := fun n s ↦
    sys.rate α ((ω n).conc (Real.toNNReal s)) ((ω n).slow (Real.toNNReal s))
  let f : ℝ → ℝ := fun s ↦
    sys.rate α (ω₀.conc (Real.toNNReal s)) (ω₀.slow (Real.toNNReal s))
  have hae_lim : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)),
      Tendsto (fun n ↦ F n s) atTop (𝓝 (f s)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_continuousAt_toNNReal_conc ω₀] with s hs_cont hs_ioc
    exact (continuous_rate_prod sys α).continuousAt.tendsto.comp
      ((tendsto_apply_of_tendsto_skorokhod hx_lim (hs_cont hs_ioc.1)).prodMk_nhds
        ((continuous_eval_const (Real.toNNReal s)).continuousAt.tendsto.comp hu_lim))
  have hint := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ sys.rateBound)
    (fun n ↦ (intervalIntegrable_rate_along sys (ω n) α 0 (t : ℝ)).1.aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ Eventually.of_forall fun s ↦ by
      change |F n s| ≤ sys.rateBound
      rw [abs_of_nonneg (sys.rate_nonneg α _ _)]
      exact sys.rate_le α _ _)
    hae_lim
  simpa only [F, f, cumulIntensity_def, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    using hint

private lemma abs_cumulIntensity_sub_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) (α : Fin M) (t₁ t₂ : ℝ≥0) :
    |cumulIntensity sys ω α t₁ - cumulIntensity sys ω α t₂| ≤
      sys.rateBound * |(t₁ : ℝ) - (t₂ : ℝ)| := by
  rcases le_total t₁ t₂ with h | h
  · rw [abs_sub_comm (cumulIntensity sys ω α t₁), abs_sub_comm (t₁ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (cumulIntensity_mono sys ω α h)),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact cumulIntensity_sub_le sys ω α h
  · rw [abs_of_nonneg (sub_nonneg.mpr (cumulIntensity_mono sys ω α h)),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact cumulIntensity_sub_le sys ω α h

private lemma eventually_uniform_cumulIntensity {M d m : ℕ} (sys : PdmpSystem M d m)
    {ω : ℕ → PdmpTrajectory sys} {ω₀ : PdmpTrajectory sys}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (α : Fin M) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ≤ T,
      |cumulIntensity sys (ω n) α t - cumulIntensity sys ω₀ α t| < η := by
  let δ : ℝ := η / (3 * sys.rateBound)
  have hδ : 0 < δ := div_pos hη (mul_pos (by norm_num) sys.rateBound_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt ((T : ℝ) / δ)
  let N : ℕ := m + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let grid : Fin (N + 1) → ℝ≥0 := fun k ↦
    ⟨(k : ℝ) * (T : ℝ) / (N : ℝ), by positivity⟩
  have hgrid_step : (T : ℝ) / (N : ℝ) < δ := by
    have h1 : (T : ℝ) / δ < (N : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m)
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ).mp h1 |>.trans_eq (mul_comm _ _))
  have hgrid_conv : ∀ᶠ n in atTop, ∀ k : Fin (N + 1),
      |cumulIntensity sys (ω n) α (grid k) - cumulIntensity sys ω₀ α (grid k)| < η / 3 :=
    eventually_all.mpr fun k ↦ Metric.tendsto_nhds.mp
      (tendsto_cumulIntensity_of_tendsto_traj sys hω α (grid k)) (η / 3) (by positivity)
  filter_upwards [hgrid_conv] with n hn t ht
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht (zero_le (a := t))
    subst ht0
    simp [hη]
  · let k : ℕ := min N ⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊
    have hk_le : k ≤ N := min_le_left _ _
    let kf : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    have hstep_pos : (0 : ℝ) < (T : ℝ) / (N : ℝ) :=
      div_pos (NNReal.coe_pos.mpr hT_pos) hN_pos
    have hdist_grid : |(t : ℝ) - (grid kf : ℝ)| ≤ (T : ℝ) / (N : ℝ) := by
      have hgrid_coe : (grid kf : ℝ) = (k : ℝ) * (T : ℝ) / (N : ℝ) := rfl
      rw [hgrid_coe]
      by_cases hfl : N ≤ ⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊
      · have hkN : k = N := min_eq_left hfl
        rw [hkN, mul_div_cancel_left₀ _ hN_pos.ne']
        have ht_ge : (T : ℝ) ≤ (t : ℝ) := by
          have h1 : (N : ℝ) ≤ (t : ℝ) * (N : ℝ) / (T : ℝ) :=
            (Nat.cast_le.mpr hfl).trans (Nat.floor_le (by positivity))
          have h2 : (N : ℝ) * (T : ℝ) ≤ (t : ℝ) * (N : ℝ) :=
            (le_div_iff₀ (NNReal.coe_pos.mpr hT_pos)).mp h1
          nlinarith
        have hteq : (t : ℝ) = (T : ℝ) := le_antisymm (NNReal.coe_le_coe.mpr ht) ht_ge
        rw [hteq, sub_self, abs_zero]
        exact hstep_pos.le
      · push Not at hfl
        have hkfl : k = ⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ := min_eq_right hfl.le
        rw [hkfl]
        have hlo : (⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) * (N : ℝ) / (T : ℝ) :=
          Nat.floor_le (by positivity)
        have hhi : (t : ℝ) * (N : ℝ) / (T : ℝ) < (⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hlo' : (⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ : ℝ) * (T : ℝ) / (N : ℝ) ≤ (t : ℝ) := by
          rw [div_le_iff₀ hN_pos]
          have := (le_div_iff₀ (NNReal.coe_pos.mpr hT_pos)).mp hlo
          linarith
        have hhi' : (t : ℝ) - (⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ : ℝ) * (T : ℝ) / (N : ℝ) ≤
            (T : ℝ) / (N : ℝ) := by
          have := (div_lt_iff₀ (NNReal.coe_pos.mpr hT_pos)).mp hhi
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]
          nlinarith
        rw [abs_of_nonneg (sub_nonneg.mpr hlo')]
        exact hhi'
    have hK_dist : sys.rateBound * |(t : ℝ) - (grid kf : ℝ)| < η / 3 := by
      calc sys.rateBound * |(t : ℝ) - (grid kf : ℝ)|
          ≤ sys.rateBound * ((T : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist_grid sys.rateBound_pos.le
        _ < sys.rateBound * δ := mul_lt_mul_of_pos_left hgrid_step sys.rateBound_pos
        _ = η / 3 := by dsimp only [δ]; field_simp [sys.rateBound_pos.ne']
    have h1 := (abs_cumulIntensity_sub_le sys (ω n) α t (grid kf)).trans_lt hK_dist
    have h2 := hn kf
    have h3 := (abs_cumulIntensity_sub_le sys ω₀ α (grid kf) t).trans_lt
      (by rwa [abs_sub_comm])
    have htri : |cumulIntensity sys (ω n) α t - cumulIntensity sys ω₀ α t| ≤
        |cumulIntensity sys (ω n) α t - cumulIntensity sys (ω n) α (grid kf)| +
        |cumulIntensity sys (ω n) α (grid kf) - cumulIntensity sys ω₀ α (grid kf)| +
        |cumulIntensity sys ω₀ α (grid kf) - cumulIntensity sys ω₀ α t| := by
      calc |cumulIntensity sys (ω n) α t - cumulIntensity sys ω₀ α t|
          ≤ |cumulIntensity sys (ω n) α t - cumulIntensity sys ω₀ α (grid kf)| +
              |cumulIntensity sys ω₀ α (grid kf) - cumulIntensity sys ω₀ α t| := abs_sub_le _ _ _
        _ ≤ |cumulIntensity sys (ω n) α t - cumulIntensity sys (ω n) α (grid kf)| +
              |cumulIntensity sys (ω n) α (grid kf) - cumulIntensity sys ω₀ α (grid kf)| +
              |cumulIntensity sys ω₀ α (grid kf) - cumulIntensity sys ω₀ α t| :=
            add_le_add (abs_sub_le _ _ _) le_rfl
    linarith

/-- Continuity of the time-rescaling map `timeRescaleMap sys hε hpos` on `PdmpTrajectory sys`. -/
theorem continuous_timeRescaleMap {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) :
    Continuous (timeRescaleMap sys hε hpos) := by
  rw [continuous_iff_seqContinuous]
  intro ω ω₀ hω
  refine tendsto_pi_nhds.mpr fun α ↦ ?_
  rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff,
    ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro R η hη
  let T : ℝ≥0 := Real.toNNReal ((R : ℝ) / ε) + 1
  let η' : ℝ := min (η / 4) (η / (4 * (sys.rateBound + 1)))
  have hη' : 0 < η' := lt_min (by positivity) (div_pos hη (by linarith [sys.rateBound_pos]))
  have hflux_lim : Tendsto (fun n ↦ ((ω n).flux α).toSkorokhod) atTop
      (𝓝 (ω₀.flux α).toSkorokhod) := by
    have h1 := ((PdmpTrajectory.isInducing_embed (sys := sys)).tendsto_nhds_iff.mp hω)
    have h2 := (continuous_apply α).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp h1)
    exact MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp h2
  have hev_flux : ∀ᶠ n in atTop, ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
      ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (ω₀.flux α).toSkorokhod
        ((ω n).flux α).toSkorokhod T γ < η' :=
    (ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hflux_lim) T η' hη'
  have hev_cum := eventually_uniform_cumulIntensity sys hω α T (η := η / 4) (by positivity)
  filter_upwards [hev_flux, hev_cum] with n ⟨γ, hγ⟩ hcum
  let γ' : ProbabilityTheory.SkorokhodSpace.TimeChange :=
    ((cumulIso sys hε hpos (ω n) α).symm.trans γ).trans (cumulIso sys hε hpos ω₀ α)
  refine ⟨γ', ?_⟩
  rw [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_lt_iff]
  have ht_le : ∀ r ≤ R, (cumulIso sys hε hpos (ω n) α).symm r ≤ T := fun r hr ↦ by
    have hle : ((cumulIso sys hε hpos (ω n) α).symm r : ℝ) ≤ (R : ℝ) / ε :=
      (coe_cumulIso_symm_le sys hε hpos (ω n) α r).trans
        (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hr) hε.le)
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr hle |>.trans (le_add_right le_rfl)
  constructor
  · refine (ProbabilityTheory.SkorokhodSpace.timeDistortion_le fun r hr ↦ ?_).trans_lt
      (show (3 / 4 : ℝ) * η < η by linarith)
    let t : ℝ≥0 := (cumulIso sys hε hpos (ω n) α).symm r
    have htT : t ≤ T := ht_le r hr
    have hγ'_coe : (γ' r : ℝ) = cumulIntensity sys ω₀ α (γ t) := by
      change (cumulIso sys hε hpos ω₀ α (γ t) : ℝ) = _
      rw [cumulIso_apply, Real.coe_toNNReal _ (cumulIntensity_nonneg sys ω₀ α _)]
    have hr_coe : (r : ℝ) = cumulIntensity sys (ω n) α t :=
      (cumulIntensity_invCumulIntensity_of_pos sys hε hpos (ω n) α r).symm
    have htd : |(γ t : ℝ) - (t : ℝ)| < η' :=
      (ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ htT).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt
          (ω₀.flux α).toSkorokhod ((ω n).flux α).toSkorokhod T γ).trans_lt hγ)
    have h1 : |cumulIntensity sys ω₀ α (γ t) - cumulIntensity sys ω₀ α t| ≤ η / 4 := by
      have hK_lt : sys.rateBound * |(γ t : ℝ) - (t : ℝ)| ≤
          sys.rateBound * (η / (4 * (sys.rateBound + 1))) :=
        mul_le_mul_of_nonneg_left (htd.le.trans (min_le_right _ _)) sys.rateBound_pos.le
      have hfrac : sys.rateBound * (η / (4 * (sys.rateBound + 1))) ≤ η / 4 := by
        have hposK : 0 < sys.rateBound + 1 := by linarith [sys.rateBound_pos]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sys.rateBound_pos]
      exact (abs_cumulIntensity_sub_le sys ω₀ α (γ t) t).trans (hK_lt.trans hfrac)
    have h2 : |cumulIntensity sys ω₀ α t - cumulIntensity sys (ω n) α t| < η / 4 := by
      rw [abs_sub_comm]; exact hcum t htT
    rw [hγ'_coe, hr_coe]
    linarith [abs_sub_le (cumulIntensity sys ω₀ α (γ t)) (cumulIntensity sys ω₀ α t)
      (cumulIntensity sys (ω n) α t)]
  · refine (ProbabilityTheory.SkorokhodSpace.distSupAt_le fun r hr ↦ ?_).trans_lt
      (show η / 4 < η by linarith)
    let t : ℝ≥0 := (cumulIso sys hε hpos (ω n) α).symm r
    have htT : t ≤ T := ht_le r hr
    have hsymm : (cumulIso sys hε hpos ω₀ α).symm (γ' r) = γ t := by
      change (cumulIso sys hε hpos ω₀ α).symm (cumulIso sys hε hpos ω₀ α (γ t)) = γ t
      exact (cumulIso sys hε hpos ω₀ α).symm_apply_apply (γ t)
    change dist (ω₀.flux α ((cumulIso sys hε hpos ω₀ α).symm (γ' r)))
      ((ω n).flux α t) ≤ η / 4
    rw [hsymm]
    exact ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt (ω₀.flux α).toSkorokhod
      ((ω n).flux α).toSkorokhod γ htT).trans
      (ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt (ω₀.flux α).toSkorokhod
        ((ω n).flux α).toSkorokhod T γ)).trans (hγ.le.trans (min_le_left _ _))

/-- Global injectivity of `timeRescaleMap sys hε hpos` on `PdmpTrajectory sys`. -/
theorem injective_timeRescaleMap {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) :
    Function.Injective (timeRescaleMap sys hε hpos) := by
  intro ω₁ ω₂ heq
  refine oneToOne_injective_global sys ω₁ ω₂ (fun T _ ↦ ⟨ε, hε,
    fun α s _ ↦ hpos α _ _, fun α s _ ↦ hpos α _ _⟩) fun α r hr0 ↦ ?_
  have hfun := DFunLike.congr_fun (congrFun heq α) (Real.toNNReal r)
  simpa only [timeRescaleMap_apply, Real.coe_toNNReal r hr0] using hfun

/-- Pushforward identity: for $N > 0$ and a uniformly positive-rate PDMP system, pushing
`pdmpLaw sys N` forward by `timeRescaleMap sys hε hpos` recovers `scaledPoissonLaw M N`. -/
theorem pdmpLaw_map_timeRescaleMap_eq {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) {N : ℕ} (hN : 0 < N) :
    (pdmpLaw sys N).map (timeRescaleMap sys hε hpos) = scaledPoissonLaw M N := by
  rw [pdmpLaw_def, scaledPoissonLaw_def,
    Measure.map_map (continuous_timeRescaleMap sys hε hpos).measurable
      (measurable_pdmpSamplePath sys N)]
  refine Measure.map_congr ?_
  filter_upwards [ae_isGoodPoissonOmega M] with ω hω
  funext α
  ext r
  rw [Function.comp_apply, timeRescaleMap_apply, timeRescaleFlux_def,
    pdmpSamplePath_kurtz_identity sys hN hω α (invCumulIntensity sys (pdmpSamplePath sys N ω) α r),
    cumulIntensity_invCumulIntensity_of_pos sys hε hpos (pdmpSamplePath sys N ω) α r,
    Real.toNNReal_coe]

/-- Full large deviation principle for `pdmpLaw sys` on a uniformly positive-rate PDMP system via
the inverse contraction principle, with rate function `poissonRate ∘ timeRescaleMap sys hε hpos`. -/
theorem hasLDP_pdmpLaw_of_posRate {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u)
    (htight : IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys)) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys)
      (poissonRate ∘ timeRescaleMap sys hε hpos) := by
  have hev_law : ∀ᶠ N : ℕ in atTop,
      (pdmpLaw sys N).map (timeRescaleMap sys hε hpos) = scaledPoissonLaw M N :=
    (eventually_ge_atTop 1).mono fun N hN ↦ pdmpLaw_map_timeRescaleMap_eq sys hε hpos hN
  have hldp_pois := hasLDP_scaledPoissonLaw M
  have hldp_map : HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
      (fun N : ℕ ↦ (pdmpLaw sys N).map (timeRescaleMap sys hε hpos)) poissonRate :=
    { lowerSemicontinuous := hldp_pois.lowerSemicontinuous
      lower_bound := fun G hG ↦ by
        have hcongr : (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
            ENNReal.log (((pdmpLaw sys N).map (timeRescaleMap sys hε hpos)) G)) =ᶠ[atTop]
            (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
              ENNReal.log (scaledPoissonLaw M N G)) :=
          hev_law.mono fun N hN ↦ by simp only [hN]
        rw [liminf_congr hcongr]
        exact hldp_pois.lower_bound G hG
      upper_bound := fun F hF ↦ by
        have hcongr : (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
            ENNReal.log (((pdmpLaw sys N).map (timeRescaleMap sys hε hpos)) F)) =ᶠ[atTop]
            (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
              ENNReal.log (scaledPoissonLaw M N F)) :=
          hev_law.mono fun N hN ↦ by simp only [hN]
        rw [limsup_congr hcongr]
        exact hldp_pois.upper_bound F hF }
  exact TauCeti.Probability.hasLDP_of_continuous_injective_map tendsto_invSpeedReal_nat_zero
    (continuous_timeRescaleMap sys hε hpos) (injective_timeRescaleMap sys hε hpos) htight hldp_map

end UniformPositiveRate

/-! ### 2. Rate-Clamping Localization for General PDMP Systems -/

section RateClampingLocalization

private lemma pdmpTrajectory_agreeOn_of_flux_agreeOn {M d m : ℕ} (sys : PdmpSystem M d m)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0)
    (ω : PdmpTrajectory sys) (ω' : PdmpTrajectory (clampRateSystem sys hε))
    (hflux : ∀ α, ∀ s ≤ T, ω'.flux α s = ω.flux α s) :
    (∀ s ≤ T, ω'.conc s = ω.conc s) ∧ (∀ s ≤ T, ω'.slow s = ω.slow s) := by
  let ω₂ : PdmpTrajectory sys := (clampCastTraj sys hε).symm ω'
  have hflux₂ : ∀ α, ∀ s ≤ T, ω₂.flux α s = ω.flux α s := fun α s hs ↦ hflux α s hs
  have hconc : ∀ s ≤ T, ω'.conc s = ω.conc s := fun s hs ↦ by
    ext i
    rw [ω'.conc_eq s i, ω.conc_eq s i]
    simp only [clampRateSystem_initConc, clampRateSystem_stoich]
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hflux α s hs]
  have hslow : ∀ s ≤ T, ω'.slow s = ω.slow s := fun s hs ↦ by
    have hgron := pdmpTrajectory_slow_gronwall_bound sys ω₂ ω (T := (T : ℝ)) (δ := 0) le_rfl
      (fun α r hr ↦ by rw [hflux₂ α r (NNReal.coe_le_coe.mp hr), sub_self, abs_zero])
      (NNReal.coe_le_coe.mpr hs)
    simp only [mul_zero, gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at hgron
    exact hgron
  exact ⟨hconc, hslow⟩

private lemma exists_seq_common_continuousAt_ge {M : ℕ}
    (z₁ z₂ : Fin M → MonotoneCadlagHalfLine) (α : Fin M) {s T : ℝ≥0} (hsT : s < T) :
    ∃ seq : ℕ → ℝ≥0,
      (∀ k : ℕ, ContinuousAt (z₁ α).toSkorokhod (seq k) ∧
        ContinuousAt (z₂ α).toSkorokhod (seq k) ∧ s ≤ seq k ∧ seq k < T) ∧
      Tendsto seq atTop (𝓝 s) := by
  let D : Set ℝ≥0 :=
    { r : ℝ≥0 | ¬ ContinuousAt (z₁ α).toSkorokhod r } ∪
      { r : ℝ≥0 | ¬ ContinuousAt (z₂ α).toSkorokhod r }
  have hDc : D.Countable :=
    (countable_not_continuousAt_of_isCadlag (z₁ α).toSkorokhod.isCadlag).union
      (countable_not_continuousAt_of_isCadlag (z₂ α).toSkorokhod.isCadlag)
  have hmem : ∀ k : ℕ, (Set.Ioo s (min T (s + 1 / ((k : ℝ≥0) + 1))) \ D).Nonempty := by
    intro k
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    let b : ℝ≥0 := min T (s + 1 / ((k : ℝ≥0) + 1))
    have hsub : Set.Ioo (s : ℝ) (b : ℝ) ⊆ (fun r : ℝ≥0 ↦ (r : ℝ)) '' D := by
      rintro r ⟨hr1, hr2⟩
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg s).trans hr1.le
      refine ⟨Real.toNNReal r, hempty ⟨?_, ?_⟩, Real.coe_toNNReal r hr0⟩ <;>
        rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
    have hvol0 := measure_mono_null hsub ((hDc.image _).measure_zero volume)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith [NNReal.coe_lt_coe.mpr
      (lt_min hsT (lt_add_of_pos_right s (by positivity)) : s < b)]
  choose seq hseq using hmem
  refine ⟨seq, fun k ↦ ⟨?_, ?_, (hseq k).1.1.le, (hseq k).1.2.trans_le (min_le_left _ _)⟩, ?_⟩
  · by_contra hdisc; exact (hseq k).2 (Or.inl hdisc)
  · by_contra hdisc; exact (hseq k).2 (Or.inr hdisc)
  · rw [← NNReal.tendsto_coe]
    have hlim0 : Tendsto (fun k : ℕ ↦ (s : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (s : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun k ↦ NNReal.coe_le_coe.mpr (hseq k).1.1.le) fun k ↦ ?_
    have hlt := NNReal.coe_lt_coe.mpr ((hseq k).1.2.trans_le (min_le_right _ _))
    push_cast at hlt
    exact hlt.le

private lemma compact_upper_bound_of_posRate_on {M d m : ℕ} (sys : PdmpSystem M d m)
    (htight : ∀ (sys' : PdmpSystem M d m),
      IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys'))
    (hrate_eq : ∀ (sys' : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε)
      (hpos : ∀ α x u, ε ≤ sys'.rate α x u) (ω : PdmpTrajectory sys'),
      poissonRate (timeRescaleMap sys' hε hpos ω) = pdmpRate sys' ω)
    {K : Set (PdmpTrajectory sys)} (hK : IsCompact K)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ K, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s)) :
    limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N K)) atTop ≤
      -((⨅ ω ∈ K, pdmpRate sys ω : ℝ≥0∞) : EReal) := by
  have hT_bound : ∀ T : ℕ,
      limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N K)) atTop ≤
        -((⨅ ω ∈ K, pdmpRateUpTo sys (T : ℝ≥0) ω : ℝ≥0∞) : EReal) := by
    intro T
    obtain ⟨ε, hε, hε_K⟩ := hpos ((T + 1 : ℕ) : ℝ≥0)
    let sys' := clampRateSystem sys hε
    have hpos' : ∀ α x u, ε ≤ sys'.rate α x u := fun _ _ _ ↦ le_max_left _ _
    let S_T' : Set (PdmpTrajectory sys') :=
      { ω' | ∃ ω ∈ K, ∀ α, ∀ s ≤ ((T + 1 : ℕ) : ℝ≥0), ω'.flux α s = ω.flux α s }
    let F_T' : Set (PdmpTrajectory sys') := closure S_T'
    have hmeas_le : ∀ N : ℕ, 0 < N → pdmpLaw sys N K ≤ pdmpLaw sys' N F_T' := by
      intro N hN
      rw [pdmpLaw_def, pdmpLaw_def,
        Measure.map_apply (measurable_pdmpSamplePath sys N) hK.isClosed.measurableSet,
        Measure.map_apply (measurable_pdmpSamplePath sys' N) isClosed_closure.measurableSet]
      refine measure_mono_ae ?_
      filter_upwards [ae_isGoodPoissonOmega M] with ω_p hω_p hmem
      have hlow : ∀ α (s : ℝ≥0), s ≤ ((T + 1 : ℕ) : ℝ≥0) →
          ε ≤ sys.rate α ((pdmpSamplePath sys N ω_p).conc s)
            ((pdmpSamplePath sys N ω_p).slow s) :=
        fun α s hs ↦ hε_K (pdmpSamplePath sys N ω_p) hmem α s hs
      have hagr := pdmpSamplePath_clamp_agreeOn sys hN hω_p ((T + 1 : ℕ) : ℝ≥0) hε hlow
      exact subset_closure ⟨pdmpSamplePath sys N ω_p, hmem, fun α s hs ↦ (hagr s hs).1 α⟩
    have hldp' := hasLDP_pdmpLaw_of_posRate sys' hε hpos' (htight sys')
    have hub_F' : limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys' N F_T')) atTop ≤
        -((⨅ ω' ∈ F_T', pdmpRate sys' ω' : ℝ≥0∞) : EReal) := by
      have h := hldp'.upper_bound F_T' isClosed_closure
      have heq_inf : (⨅ ω' ∈ F_T', (poissonRate ∘ timeRescaleMap sys' hε hpos') ω') =
          ⨅ ω' ∈ F_T', pdmpRate sys' ω' :=
        iInf_congr fun ω' ↦ iInf_congr fun _ ↦ hrate_eq sys' hε hpos' ω'
      simpa only [sInf_image, heq_inf] using h
    have hlimsup_le : limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N K)) atTop ≤
        limsup (fun N : ℕ ↦
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys' N F_T')) atTop :=
      limsup_le_limsup ((eventually_ge_atTop 1).mono fun N hN ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le N hN))
          (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))
    have hinf_le : (⨅ ω ∈ K, pdmpRateUpTo sys (T : ℝ≥0) ω) ≤
        ⨅ ω' ∈ F_T', pdmpRate sys' ω' := by
      refine le_iInf₂ fun ω' hω' ↦ ?_
      obtain ⟨u', hu'_mem, hu'_lim⟩ := mem_closure_iff_seq_limit.mp hω'
      choose u hu_K hu_agr using hu'_mem
      let _ : MetricSpace (PdmpTrajectory sys) :=
        TopologicalSpace.metrizableSpaceMetric (PdmpTrajectory sys)
      obtain ⟨ω, hωK, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hu_K
      have hu'_sub_lim : Tendsto (fun n ↦ u' (φ n)) atTop (𝓝 ω') :=
        hu'_lim.comp hφ_mono.tendsto_atTop
      have hflux_eq : ∀ α : Fin M, ∀ s ≤ (T : ℝ≥0), ω'.flux α s = ω.flux α s := by
        intro α s hs
        have hTlt : s < ((T + 1 : ℕ) : ℝ≥0) := hs.trans_lt (by exact_mod_cast Nat.lt_succ_self T)
        obtain ⟨seq, hseq_prop, hseq_lim⟩ :=
          exists_seq_common_continuousAt_ge ω'.flux ω.flux α hTlt
        have hseq_eq : ∀ k : ℕ, ω'.flux α (seq k) = ω.flux α (seq k) := by
          intro k
          have hlim' : Tendsto (fun n ↦ ((u' (φ n)).flux α).toSkorokhod) atTop
              (𝓝 (ω'.flux α).toSkorokhod) :=
            MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp
              ((continuous_apply α).continuousAt.tendsto.comp
                (continuous_fst.continuousAt.tendsto.comp
                  ((PdmpTrajectory.isInducing_embed (sys := sys')).tendsto_nhds_iff.mp
                    hu'_sub_lim)))
          have hlim : Tendsto (fun n ↦ ((u (φ n)).flux α).toSkorokhod) atTop
              (𝓝 (ω.flux α).toSkorokhod) :=
            MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp
              ((continuous_apply α).continuousAt.tendsto.comp
                (continuous_fst.continuousAt.tendsto.comp
                  ((PdmpTrajectory.isInducing_embed (sys := sys)).tendsto_nhds_iff.mp hφ_lim)))
          have h1 : Tendsto (fun n ↦ (u' (φ n)).flux α (seq k)) atTop (𝓝 (ω'.flux α (seq k))) :=
            tendsto_apply_of_tendsto_skorokhod hlim' (hseq_prop k).1
          have h2 : Tendsto (fun n ↦ (u (φ n)).flux α (seq k)) atTop (𝓝 (ω.flux α (seq k))) :=
            tendsto_apply_of_tendsto_skorokhod hlim (hseq_prop k).2.1
          have heq_n : ∀ n : ℕ, (u' (φ n)).flux α (seq k) = (u (φ n)).flux α (seq k) := fun n ↦
            hu_agr (φ n) α (seq k) (hseq_prop k).2.2.2.le
          exact tendsto_nhds_unique h1 (by simpa only [heq_n] using h2)
        have hrc' : Tendsto (fun k ↦ ω'.flux α (seq k)) atTop (𝓝 (ω'.flux α s)) :=
          (continuousWithinAt_Ioi_iff_Ici.mp
            ((ω'.flux α).toSkorokhod.isRightContinuous s)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (Eventually.of_forall fun k ↦ (hseq_prop k).2.2.1))
        have hrc : Tendsto (fun k ↦ ω.flux α (seq k)) atTop (𝓝 (ω.flux α s)) :=
          (continuousWithinAt_Ioi_iff_Ici.mp
            ((ω.flux α).toSkorokhod.isRightContinuous s)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (Eventually.of_forall fun k ↦ (hseq_prop k).2.2.1))
        exact tendsto_nhds_unique hrc' (by simpa only [hseq_eq] using hrc)
      obtain ⟨hconc_eq, hslow_eq⟩ :=
        pdmpTrajectory_agreeOn_of_flux_agreeOn sys hε (T : ℝ≥0) ω ω' hflux_eq
      have hrate_agree : ∀ α, ∀ s ≤ (T : ℝ≥0),
          sys.rate α (ω.conc s) (ω.slow s) = sys'.rate α (ω'.conc s) (ω'.slow s) := by
        intro α s hs
        rw [hconc_eq s hs, hslow_eq s hs]
        change sys.rate α (ω.conc s) (ω.slow s) = max ε (sys.rate α (ω.conc s) (ω.slow s))
        exact (max_eq_right (hε_K ω hωK α s
          (hs.trans (by exact_mod_cast Nat.le_succ T)))).symm
      have hup_eq := pdmpRateUpTo_eq_of_agreeOn (T : ℝ≥0) ω ω'
        (fun α s hs ↦ (hflux_eq α s hs).symm)
        (fun s hs ↦ (hconc_eq s hs).symm)
        (fun s hs ↦ (hslow_eq s hs).symm)
        hrate_agree
      exact (biInf_le (pdmpRateUpTo sys (T : ℝ≥0)) hωK).trans
        (hup_eq.trans_le (pdmpRateUpTo_le_pdmpRate sys' (T : ℝ≥0) ω'))
    exact hlimsup_le.trans (hub_F'.trans
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)))
  have hmini : (⨆ T : ℕ, ⨅ ω ∈ K, pdmpRateUpTo sys (T : ℝ≥0) ω) =
      ⨅ ω ∈ K, pdmpRate sys ω := by
    rw [iSup_iInf_eq_iInf_iSup_of_isCompact hK
      (fun ω _ _ _ h ↦ pdmpRateUpTo_mono sys (Nat.cast_le.mpr h) ω)
      (fun T ↦ lowerSemicontinuous_pdmpRateUpTo sys (T : ℝ≥0))]
    exact iInf_congr fun ω ↦ iInf_congr fun _ ↦ (pdmpRate_eq_iSup_pdmpRateUpTo sys ω).symm
  rw [← hmini, EReal.le_neg]
  have hT_neg : ∀ T : ℕ, ((⨅ ω ∈ K, pdmpRateUpTo sys (T : ℝ≥0) ω : ℝ≥0∞) : EReal) ≤
      -(limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N K)) atTop) :=
    fun T ↦ EReal.le_neg.mp (hT_bound T)
  set L : EReal := -(limsup (fun N : ℕ ↦
    ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N K)) atTop)
  have hL_nonneg : (0 : EReal) ≤ L := (EReal.coe_ennreal_nonneg _).trans (hT_neg 0)
  have hle_toENN : (⨆ T : ℕ, ⨅ ω ∈ K, pdmpRateUpTo sys (T : ℝ≥0) ω) ≤ L.toENNReal :=
    iSup_le fun T ↦ by
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hL_nonneg]
      exact hT_neg T
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_toENN).trans_eq
    (EReal.coe_toENNReal hL_nonneg)

/-- **Localized closed-set LDP upper bound**: for any PDMP system `sys` (with no global
positive-rate assumption), if `pdmpLaw sys'` is exponentially tight for every system `sys'` and
`poissonRate ∘ timeRescaleMap = pdmpRate` on uniformly positive-rate systems, then every closed set
`A` on which reaction rates stay uniformly positive on compact time horizons satisfies the large
deviation upper bound with rate `pdmpRate sys`. -/
theorem pdmpLaw_upper_bound_of_posRate_on {M d m : ℕ} (sys : PdmpSystem M d m)
    (htight : ∀ (sys' : PdmpSystem M d m),
      IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys'))
    (hrate_eq : ∀ (sys' : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε)
      (hpos : ∀ α x u, ε ≤ sys'.rate α x u) (ω : PdmpTrajectory sys'),
      poissonRate (timeRescaleMap sys' hε hpos ω) = pdmpRate sys' ω)
    {A : Set (PdmpTrajectory sys)} (hA : IsClosed A)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ A, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s)) :
    limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N A)) atTop ≤
      -((⨅ ω ∈ A, pdmpRate sys ω : ℝ≥0∞) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  obtain ⟨K, hK, hKc⟩ := isExponentiallyTight_iff_forall_real.mp (htight sys) (-z)
  have hAK_cpt : IsCompact (A ∩ K) := hK.inter_left hA
  have hAK_pos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ A ∩ K, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s) := by
    intro T
    obtain ⟨ε, hε, hε_A⟩ := hpos T
    exact ⟨ε, hε, fun ω hω ↦ hε_A ω hω.1⟩
  have hub_AK := compact_upper_bound_of_posRate_on sys htight hrate_eq hAK_cpt hAK_pos
  have hinf_le : (⨅ ω ∈ A, pdmpRate sys ω) ≤ ⨅ ω ∈ A ∩ K, pdmpRate sys ω :=
    le_iInf₂ fun ω hω ↦ biInf_le (pdmpRate sys) hω.1
  have hub_AK' : limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N (A ∩ K))) atTop ≤
      (z : EReal) :=
    hub_AK.trans ((EReal.neg_le_neg_iff.mpr
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)).trans hz.le)
  have hub_Kc : limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N Kᶜ)) atTop ≤
      (z : EReal) := by
    have : -((-z : ℝ) : EReal) = (z : EReal) := by simp [← EReal.coe_neg]
    exact this ▸ hKc.le
  have hsub : A ⊆ (A ∩ K) ∪ Kᶜ := fun ω hω ↦ by
    by_cases hKω : ω ∈ K
    · exact Or.inl ⟨hω, hKω⟩
    · exact Or.inr hKω
  have hle_add : ∀ N : ℕ, pdmpLaw sys N A ≤ pdmpLaw sys N (A ∩ K) + pdmpLaw sys N Kᶜ :=
    fun N ↦ (measure_mono hsub).trans (measure_union_le (A ∩ K) Kᶜ)
  exact ((limsup_le_limsup (Eventually.of_forall fun N ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle_add N))
      (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))).trans_eq
    (TauCeti.Probability.limsup_mul_log_add tendsto_invSpeedReal_nat_zero _ _)).trans
    (max_le hub_AK' hub_Kc)

private lemma exists_horizon_nhds {M d m : ℕ} (sys : PdmpSystem M d m)
    {W : Set (PdmpTrajectory sys)} (hW : IsOpen W) {ω₀ : PdmpTrajectory sys} (hω₀ : ω₀ ∈ W) :
    ∃ (T : ℝ≥0) (V : Set (PdmpTrajectory sys)),
      V ∈ 𝓝 ω₀ ∧ V ⊆ W ∧
      ∀ ω₁ ∈ V, ∀ ω₂ : PdmpTrajectory sys,
        (∀ α, ∀ s ≤ T, ω₂.flux α s = ω₁.flux α s) →
        (∀ s ≤ T, ω₂.conc s = ω₁.conc s) →
        (∀ s ≤ T, ω₂.slow s = ω₁.slow s) →
        ω₂ ∈ V := by
  have hmem : W ∈ 𝓝 ω₀ := hW.mem_nhds hω₀
  rw [(PdmpTrajectory.isInducing_embed (sys := sys)).nhds_eq_comap, mem_comap] at hmem
  obtain ⟨P, hP_nhds, hP_sub⟩ := hmem
  rw [nhds_prod_eq, nhds_prod_eq] at hP_nhds
  obtain ⟨U_z, hU_z, U_xu, hU_xu, hU_prod⟩ := Filter.mem_prod_iff.mp hP_nhds
  obtain ⟨U_x, hU_x, U_u, hU_u, hU_xu_prod⟩ := Filter.mem_prod_iff.mp hU_xu
  rw [nhds_pi] at hU_z
  obtain ⟨I, t_z, ht_z, ht_z_sub⟩ := Filter.mem_pi'.mp hU_z
  have hflux_ball : ∀ α : Fin M, ∃ (Tα : ℝ≥0) (ηα : ℝ), 0 < ηα ∧
      { y : MonotoneCadlagHalfLine | ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
        ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (ω₀.flux α).toSkorokhod y.toSkorokhod
          Tα γ < ηα } ⊆ t_z α := by
    intro α
    have hα : t_z α ∈ 𝓝 (ω₀.flux α) := ht_z α
    rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.nhds_eq_comap, mem_comap] at hα
    obtain ⟨S, hS_nhds, hS_sub⟩ := hα
    obtain ⟨Tα, ηα, hηα, hball⟩ := ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mp hS_nhds
    exact ⟨Tα, ηα, hηα, fun y hy ↦ hS_sub (hball hy)⟩
  choose Tz ηz hηz htz_ball using hflux_ball
  obtain ⟨Tx, ηx, hηx, hUx_ball⟩ := ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mp hU_x
  obtain ⟨S_u, hSu_fin, hSu_prop, hSu_sub⟩ := ContinuousMap.mem_nhds_iff.mp hU_u
  have hSu_bdd : ∃ Tu : ℝ≥0, ∀ p ∈ S_u, ∀ t ∈ p.1, t ≤ Tu := by
    let B : Set ℝ≥0 := ⋃ p ∈ S_u, p.1
    have hB_cpt : IsCompact B := hSu_fin.isCompact_biUnion fun p hp ↦ (hSu_prop p.1 p.2 hp).1
    rcases B.eq_empty_or_nonempty with hBe | _
    · exact ⟨0, fun p hp t ht ↦ False.elim (by
        have : t ∈ B := Set.mem_biUnion hp ht
        rw [hBe] at this; exact this)⟩
    · obtain ⟨Tu, hTu⟩ := hB_cpt.bddAbove
      exact ⟨Tu, fun p hp t ht ↦ hTu (Set.mem_biUnion hp ht)⟩
  obtain ⟨Tu, hTu⟩ := hSu_bdd
  let T : ℝ≥0 := max (Finset.univ.sup Tz) (max Tx Tu)
  let V : Set (PdmpTrajectory sys) :=
    { ω | (∀ α : Fin M, ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
            ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (ω₀.flux α).toSkorokhod
              (ω.flux α).toSkorokhod (Tz α) γ < ηz α) ∧
          (∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
            ProbabilityTheory.SkorokhodSpace.skorokhodCostAt ω₀.conc ω.conc Tx γ < ηx) ∧
          (∀ K U, (K, U) ∈ S_u → Set.MapsTo ω.slow K U) }
  refine ⟨T, V, ?_, ?_, ?_⟩
  · have hV1 : { ω : PdmpTrajectory sys | ∀ α : Fin M,
        ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
          ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (ω₀.flux α).toSkorokhod
            (ω.flux α).toSkorokhod (Tz α) γ < ηz α } ∈ 𝓝 ω₀ := by
      have heq : { ω : PdmpTrajectory sys | ∀ α : Fin M,
          ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
            ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (ω₀.flux α).toSkorokhod
              (ω.flux α).toSkorokhod (Tz α) γ < ηz α } =
          ⋂ α : Fin M, (fun ω : PdmpTrajectory sys ↦ (ω.flux α).toSkorokhod) ⁻¹'
            { y | ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
              ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (ω₀.flux α).toSkorokhod y
                (Tz α) γ < ηz α } := by
        ext ω; simp
      rw [heq]
      refine Filter.iInter_mem.mpr fun α ↦ ?_
      have hcont : Continuous (fun ω : PdmpTrajectory sys ↦ (ω.flux α).toSkorokhod) :=
        MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.comp
          ((continuous_apply α).comp
            (continuous_fst.comp PdmpTrajectory.isInducing_embed.continuous))
      exact hcont.continuousAt.preimage_mem_nhds
        (ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mpr ⟨Tz α, ηz α, hηz α, Subset.rfl⟩)
    have hV2 : { ω : PdmpTrajectory sys |
        ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
          ProbabilityTheory.SkorokhodSpace.skorokhodCostAt ω₀.conc ω.conc Tx γ < ηx } ∈ 𝓝 ω₀ := by
      have hcont : Continuous (fun ω : PdmpTrajectory sys ↦ ω.conc) :=
        (continuous_fst.comp continuous_snd).comp PdmpTrajectory.isInducing_embed.continuous
      exact hcont.continuousAt.preimage_mem_nhds
        (ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mpr ⟨Tx, ηx, hηx, Subset.rfl⟩)
    have hV3 : { ω : PdmpTrajectory sys |
        ∀ K U, (K, U) ∈ S_u → Set.MapsTo ω.slow K U } ∈ 𝓝 ω₀ := by
      have hcont : Continuous (fun ω : PdmpTrajectory sys ↦ ω.slow) :=
        (continuous_snd.comp continuous_snd).comp PdmpTrajectory.isInducing_embed.continuous
      exact hcont.continuousAt.preimage_mem_nhds
        (ContinuousMap.mem_nhds_iff.mpr ⟨S_u, hSu_fin, hSu_prop, Subset.rfl⟩)
    exact Filter.inter_mem hV1 (Filter.inter_mem hV2 hV3)
  · intro ω ⟨h1, h2, h3⟩
    have hz_mem : ω.flux ∈ U_z := ht_z_sub fun α _ ↦ htz_ball α (h1 α)
    have hx_mem : ω.conc ∈ U_x := hUx_ball h2
    have hu_mem : ω.slow ∈ U_u := hSu_sub h3
    exact hP_sub (hU_prod ⟨hz_mem, hU_xu_prod ⟨hx_mem, hu_mem⟩⟩)
  · intro ω₁ ⟨h1, h2, h3⟩ ω₂ hflux hconc hslow
    refine ⟨fun α ↦ ?_, ?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := h1 α
      refine ⟨γ, ?_⟩
      have hTα : Tz α ≤ T := (Finset.le_sup (Finset.mem_univ α)).trans (le_max_left _ _)
      have hsup_eq : ProbabilityTheory.SkorokhodSpace.distSupAt (ω₀.flux α).toSkorokhod
          (ω₂.flux α).toSkorokhod γ (Tz α) =
          ProbabilityTheory.SkorokhodSpace.distSupAt (ω₀.flux α).toSkorokhod
            (ω₁.flux α).toSkorokhod γ (Tz α) := by
        rw [ProbabilityTheory.SkorokhodSpace.distSupAt_def,
          ProbabilityTheory.SkorokhodSpace.distSupAt_def]
        refine iSup_congr fun t ↦ ?_
        change dist (ω₀.flux α (γ t.1)) (ω₂.flux α t.1) =
          dist (ω₀.flux α (γ t.1)) (ω₁.flux α t.1)
        rw [hflux α t.1 (t.2.trans hTα)]
      rwa [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def, hsup_eq,
        ← ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def]
    · obtain ⟨γ, hγ⟩ := h2
      refine ⟨γ, ?_⟩
      have hTx : Tx ≤ T := (le_max_left Tx Tu).trans (le_max_right _ _)
      have hsup_eq : ProbabilityTheory.SkorokhodSpace.distSupAt ω₀.conc ω₂.conc γ Tx =
          ProbabilityTheory.SkorokhodSpace.distSupAt ω₀.conc ω₁.conc γ Tx := by
        rw [ProbabilityTheory.SkorokhodSpace.distSupAt_def,
          ProbabilityTheory.SkorokhodSpace.distSupAt_def]
        refine iSup_congr fun t ↦ ?_
        rw [hconc t.1 (t.2.trans hTx)]
      rwa [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def, hsup_eq,
        ← ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def]
    · intro K U hKU t ht
      have htT : t ≤ T :=
        (hTu (K, U) hKU t ht).trans ((le_max_right Tx Tu).trans (le_max_right _ _))
      rw [hslow t htT]
      exact h3 K U hKU ht

/-- **Localized open-set LDP lower bound**: for any PDMP system `sys` (with no global
positive-rate assumption), if `pdmpLaw sys'` is exponentially tight for every system `sys'` and
`poissonRate ∘ timeRescaleMap = pdmpRate` on uniformly positive-rate systems, then every open set
`O` on which reaction rates stay uniformly positive on compact time horizons satisfies the large
deviation lower bound with rate `pdmpRate sys`. -/
theorem pdmpLaw_lower_bound_of_posRate_on {M d m : ℕ} (sys : PdmpSystem M d m)
    (htight : ∀ (sys' : PdmpSystem M d m),
      IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys'))
    (hrate_eq : ∀ (sys' : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε)
      (hpos : ∀ α x u, ε ≤ sys'.rate α x u) (ω : PdmpTrajectory sys'),
      poissonRate (timeRescaleMap sys' hε hpos ω) = pdmpRate sys' ω)
    {O : Set (PdmpTrajectory sys)} (hO : IsOpen O)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s)) :
    -((⨅ ω ∈ O, pdmpRate sys ω : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N O)) atTop := by
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]
  intro ω₀ hω₀
  rcases eq_top_or_lt_top (pdmpRate sys ω₀) with htop | _
  · simp [htop]
  obtain ⟨T₁, V₁, hV₁_nhds, hV₁_sub, hV₁_dep⟩ := exists_horizon_nhds sys hO hω₀
  let U : Set (PdmpTrajectory sys) := interior V₁
  have hU_open : IsOpen U := isOpen_interior
  have hω₀_U : ω₀ ∈ U := mem_interior_iff_mem_nhds.mpr hV₁_nhds
  obtain ⟨T₂', V₂, hV₂_nhds, hV₂_sub, hV₂_dep⟩ := exists_horizon_nhds sys hU_open hω₀_U
  let T₂ : ℝ≥0 := max T₁ T₂'
  obtain ⟨ε, hε, hε_O⟩ := hpos T₂
  let sys' := clampRateSystem sys hε
  have hpos' : ∀ α x u, ε ≤ sys'.rate α x u := fun _ _ _ ↦ le_max_left _ _
  let U' : Set (PdmpTrajectory sys') := clampCastTraj sys hε '' U
  have hU'_open : IsOpen U' := (clampCastTraj sys hε).isOpenMap U hU_open
  have hmeas_le : ∀ N : ℕ, 0 < N → pdmpLaw sys' N U' ≤ pdmpLaw sys N O := by
    intro N hN
    rw [pdmpLaw_def, pdmpLaw_def,
      Measure.map_apply (measurable_pdmpSamplePath sys' N) hU'_open.measurableSet,
      Measure.map_apply (measurable_pdmpSamplePath sys N) hO.measurableSet]
    refine measure_mono_ae ?_
    filter_upwards [ae_isGoodPoissonOmega M] with ω_p hω_p hmem'
    obtain ⟨ω_u, hω_u, hcast_eq⟩ := hmem'
    have hω_u_O : ω_u ∈ O := hV₁_sub (interior_subset hω_u)
    have hlow : ∀ α (s : ℝ≥0), s ≤ T₂ →
        ε ≤ sys.rate α ((pdmpSamplePath sys' N ω_p).conc s)
          ((pdmpSamplePath sys' N ω_p).slow s) := fun α s hs ↦ by
      rw [← hcast_eq]
      exact hε_O ω_u hω_u_O α s hs
    have hagr := pdmpSamplePath_clamp_agreeOn_of_clamp sys hN hω_p T₂ hε hlow
    have hω_u_V₁ : ω_u ∈ V₁ := interior_subset hω_u
    have hV₁_mem : pdmpSamplePath sys N ω_p ∈ V₁ := by
      refine hV₁_dep ω_u hω_u_V₁ (pdmpSamplePath sys N ω_p)
        (fun α s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs₂ : s ≤ T₂ := hs.trans (le_max_left T₁ T₂')
        rw [← (hagr s hs₂).1 α, ← hcast_eq]; rfl
      · have hs₂ : s ≤ T₂ := hs.trans (le_max_left T₁ T₂')
        rw [← (hagr s hs₂).2.1, ← hcast_eq]; rfl
      · have hs₂ : s ≤ T₂ := hs.trans (le_max_left T₁ T₂')
        rw [← (hagr s hs₂).2.2, ← hcast_eq]; rfl
    exact hV₁_sub hV₁_mem
  have hldp' := hasLDP_pdmpLaw_of_posRate sys' hε hpos' (htight sys')
  have hlb_U' : -((⨅ ω' ∈ U', pdmpRate sys' ω' : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys' N U')) atTop := by
    have h := hldp'.lower_bound U' hU'_open
    have heq_inf : (⨅ ω' ∈ U', (poissonRate ∘ timeRescaleMap sys' hε hpos') ω') =
        ⨅ ω' ∈ U', pdmpRate sys' ω' :=
      iInf_congr fun ω' ↦ iInf_congr fun _ ↦ hrate_eq sys' hε hpos' ω'
    simpa only [sInf_image, heq_inf] using h
  have hliminf_le : liminf (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys' N U')) atTop ≤
      liminf (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N O)) atTop :=
    liminf_le_liminf ((eventually_ge_atTop 1).mono fun N hN ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le N hN))
        (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))
  let ω₀_ext : PdmpTrajectory sys' := meanFieldContinuation sys' (clampCastTraj sys hε ω₀) T₂
  have hω₀_ext_mem : ω₀_ext ∈ U' := by
    refine ⟨(clampCastTraj sys hε).symm ω₀_ext, ?_, (clampCastTraj sys hε).apply_symm_apply _⟩
    refine hV₂_sub (hV₂_dep ω₀ (mem_of_mem_nhds hV₂_nhds) ((clampCastTraj sys hε).symm ω₀_ext)
      (fun α s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_))
    · exact meanFieldContinuation_flux_eq_of_le sys' (clampCastTraj sys hε ω₀) T₂
        (hs.trans (le_max_right T₁ T₂'))
    · exact meanFieldContinuation_conc_eq_of_le sys' (clampCastTraj sys hε ω₀) T₂
        (hs.trans (le_max_right T₁ T₂'))
    · exact meanFieldContinuation_slow_eq_of_le sys' (clampCastTraj sys hε ω₀) T₂
        (hs.trans (le_max_right T₁ T₂'))
  have hrate_ext_le : pdmpRate sys' ω₀_ext ≤ pdmpRate sys ω₀ := by
    rw [pdmpRate_def]
    refine le_iInf₂ fun zdot hzdot ↦ ?_
    have hzdot' : ∀ α, HasLocallyIntegrableDeriv ((clampCastTraj sys hε ω₀).flux α) (zdot α) :=
      hzdot
    refine (pdmpRate_meanFieldContinuation_le sys' (clampCastTraj sys hε ω₀) T₂ zdot hzdot').trans
      (Finset.sum_le_sum fun α _ ↦ ?_)
    have hcongr : EqOn
        (fun r : ℝ ↦ reactionCostENN
          (sys'.rate α ((clampCastTraj sys hε ω₀).conc r.toNNReal)
            ((clampCastTraj sys hε ω₀).slow r.toNNReal)) (zdot α r))
        (fun r : ℝ ↦ reactionCostENN
          (sys.rate α (ω₀.conc r.toNNReal) (ω₀.slow r.toNNReal)) (zdot α r))
        (Set.Ioo (0 : ℝ) (T₂ : ℝ)) := fun r hr ↦ by
      have hr_le : r.toNNReal ≤ T₂ := Real.toNNReal_le_iff_le_coe.mpr hr.2.le
      change reactionCostENN (max ε (sys.rate α (ω₀.conc r.toNNReal) (ω₀.slow r.toNNReal)))
        (zdot α r) = _
      rw [max_eq_right (hε_O ω₀ hω₀ α r.toNNReal hr_le)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    exact lintegral_mono_set Set.Ioo_subset_Ioi_self
  have hinf_le : (⨅ ω' ∈ U', pdmpRate sys' ω') ≤ pdmpRate sys ω₀ :=
    (biInf_le (pdmpRate sys') hω₀_ext_mem).trans hrate_ext_le
  exact ((EReal.neg_le_neg_iff.mpr
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)).trans hlb_U').trans hliminf_le

end RateClampingLocalization

end Papers.arxiv_2406_12493
