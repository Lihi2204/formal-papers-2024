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

public import Papers.arxiv_2406_12493.ConvergingInitTightness

import Papers.arxiv_2406_12493.LargeDeviations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Data.EReal.Operations

/-!
# Positive-Rate PDMP Large Deviation Principle for $N$-Dependent Converging Initial Conditions

Establishes the global time-rescaling map and positive-rate Large Deviation Principle for
$N$-dependent deterministic initial conditions
$(\hat{x}_0^N, \hat{u}_0^N) \to (\hat{x}_0, \hat{u}_0)$ on `PdmpAmbientPath M d m`
(`arXiv:2406.12493v1`, Section 1 lines 335–342 and Section 4):

1. **Ambient time-rescaling map `ambientTimeRescaleMap`**: continuous extension of
   `timeRescaleMap` to `PdmpAmbientPath M d m` for uniformly positive-rate systems, pushing
   `pdmpAmbientLaw` forward to `scaledPoissonLaw`.
2. **Uniformly positive-rate LDP on `PdmpAmbientPath`** (`hasLDP_pdmpAmbientLaw_of_posRate`):
   closed-set upper bound and open-set lower bound for `pdmpAmbientLaw` with good rate
   `pdmpAmbientRate sys` whenever $\lambda_\alpha \ge \varepsilon > 0$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval Uniformity ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Ambient Time-Rescaling Map and Pushforward Identity -/

section AmbientTimeRescale

private lemma tendsto_invSpeedReal_nat_zero_amb :
    Tendsto (fun N : ℕ ↦ invSpeedReal (N : ℝ)) atTop (𝓝 0) :=
  tendsto_invSpeedReal_zero.comp tendsto_natCast_atTop_atTop

/-- Ambient cumulative reaction intensity
$\Lambda_\alpha(p, t) = \int_0^t \lambda_\alpha(x(s), u(s))\,ds$ on `PdmpAmbientPath M d m`. -/
def ambientCumulIntensity {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) (t : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), sys.rate α (p.conc (Real.toNNReal s)) (p.slow (Real.toNNReal s))

/-- Definitional expansion of `ambientCumulIntensity`. -/
theorem ambientCumulIntensity_def {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) (t : ℝ≥0) :
    ambientCumulIntensity sys p α t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        sys.rate α (p.conc (Real.toNNReal s)) (p.slow (Real.toNNReal s)) := by
  let _ := sys.rate
  let _ := p.conc
  rw [ambientCumulIntensity]

@[simp]
private lemma ambientCumulIntensity_zero {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) :
    ambientCumulIntensity sys p α 0 = 0 := by
  simp [ambientCumulIntensity]

private lemma intervalIntegrable_rate_along_amb {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) (a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ sys.rate α (p.conc (Real.toNNReal s)) (p.slow (Real.toNNReal s)))
      volume a b := by
  have hmeas : StronglyMeasurable
      (fun s : ℝ ↦ sys.rate α (p.conc (Real.toNNReal s)) (p.slow (Real.toNNReal s))) := by
    have hconc_m : StronglyMeasurable p.conc :=
      ProbabilityTheory.stronglyMeasurable_of_isRightContinuous p.conc.isRightContinuous
    have hslow_m : StronglyMeasurable p.slow := p.slow.continuous.stronglyMeasurable
    exact (continuous_rate_prod sys α).comp_stronglyMeasurable
      ((hconc_m.comp_measurable continuous_real_toNNReal.measurable).prodMk
        (hslow_m.comp_measurable continuous_real_toNNReal.measurable))
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ sys.rateBound)
    intervalIntegrable_const hmeas.aestronglyMeasurable (Eventually.of_forall fun _ ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sys.rate_nonneg α _ _)]
  exact sys.rate_le α _ _

private lemma ambientCumulIntensity_nonneg {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) (t : ℝ≥0) :
    0 ≤ ambientCumulIntensity sys p α t :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun _ _ ↦ sys.rate_nonneg α _ _

private lemma ambientCumulIntensity_sub_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) :
    ambientCumulIntensity sys p α t₂ - ambientCumulIntensity sys p α t₁ ≤
      sys.rateBound * ((t₂ : ℝ) - (t₁ : ℝ)) := by
  rw [ambientCumulIntensity, ambientCumulIntensity,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rate_along_amb sys p α 0 (t₁ : ℝ))
      (intervalIntegrable_rate_along_amb sys p α (t₁ : ℝ) (t₂ : ℝ)),
    add_sub_cancel_left]
  have hle : ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
      sys.rate α (p.conc (Real.toNNReal s)) (p.slow (Real.toNNReal s)) ≤
      ∫ _ in (t₁ : ℝ)..(t₂ : ℝ), sys.rateBound :=
    intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr h)
      (intervalIntegrable_rate_along_amb sys p α (t₁ : ℝ) (t₂ : ℝ))
      intervalIntegrable_const fun _ _ ↦ sys.rate_le α _ _
  simpa [smul_eq_mul, mul_comm] using hle

private lemma ambientCumulIntensity_mono {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) :
    Monotone (ambientCumulIntensity sys p α) := by
  intro t₁ t₂ h
  rw [ambientCumulIntensity, ambientCumulIntensity,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rate_along_amb sys p α 0 (t₁ : ℝ))
      (intervalIntegrable_rate_along_amb sys p α (t₁ : ℝ) (t₂ : ℝ))]
  have hnn : 0 ≤ ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
      sys.rate α (p.conc (Real.toNNReal s)) (p.slow (Real.toNNReal s)) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr h) fun _ _ ↦ sys.rate_nonneg α _ _
  linarith

private lemma abs_ambientCumulIntensity_sub_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) (t₁ t₂ : ℝ≥0) :
    |ambientCumulIntensity sys p α t₁ - ambientCumulIntensity sys p α t₂| ≤
      sys.rateBound * |(t₁ : ℝ) - (t₂ : ℝ)| := by
  rcases le_total t₁ t₂ with h | h
  · rw [abs_sub_comm (ambientCumulIntensity sys p α t₁), abs_sub_comm (t₁ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (ambientCumulIntensity_mono sys p α h)),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact ambientCumulIntensity_sub_le sys p α h
  · rw [abs_of_nonneg (sub_nonneg.mpr (ambientCumulIntensity_mono sys p α h)),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact ambientCumulIntensity_sub_le sys p α h

private lemma continuous_ambientCumulIntensity_toNNReal {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) :
    Continuous fun s : ℝ ↦ ambientCumulIntensity sys p α (Real.toNNReal s) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε / sys.rateBound, div_pos hε sys.rateBound_pos, fun r hr ↦ ?_⟩
  rw [Real.dist_eq] at hr ⊢
  wlog hsr : s ≤ r generalizing s r
  · rw [abs_sub_comm] at hr ⊢
    exact this r s hr (le_of_not_ge hsr)
  have hnn : Real.toNNReal s ≤ Real.toNNReal r := Real.toNNReal_mono hsr
  have hdiff_nonneg : 0 ≤ ambientCumulIntensity sys p α (Real.toNNReal r) -
      ambientCumulIntensity sys p α (Real.toNNReal s) :=
    sub_nonneg.mpr (ambientCumulIntensity_mono sys p α hnn)
  rw [abs_of_nonneg hdiff_nonneg]
  have hsub := ambientCumulIntensity_sub_le sys p α hnn
  have hdiff_nnreal : (Real.toNNReal r : ℝ) - (Real.toNNReal s : ℝ) ≤ r - s := by
    rcases le_total r 0 with hr0 | hr0
    · have hs0 : s ≤ 0 := hsr.trans hr0
      simp [Real.toNNReal_of_nonpos hr0, Real.toNNReal_of_nonpos hs0]; linarith
    · rw [Real.coe_toNNReal r hr0]; linarith [Real.le_coe_toNNReal s]
  calc ambientCumulIntensity sys p α (Real.toNNReal r) -
        ambientCumulIntensity sys p α (Real.toNNReal s)
      ≤ sys.rateBound * ((Real.toNNReal r : ℝ) - (Real.toNNReal s : ℝ)) := hsub
    _ ≤ sys.rateBound * (r - s) := mul_le_mul_of_nonneg_left hdiff_nnreal sys.rateBound_pos.le
    _ < sys.rateBound * (ε / sys.rateBound) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hsr)] at hr
        exact mul_lt_mul_of_pos_left hr sys.rateBound_pos
    _ = ε := mul_div_cancel₀ _ sys.rateBound_pos.ne'

private lemma ambientCumulIntensity_sub_ge_of_pos {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m) (α : Fin M)
    {t₁ t₂ : ℝ≥0} (h12 : t₁ ≤ t₂) :
    ε * ((t₂ : ℝ) - (t₁ : ℝ)) ≤
      ambientCumulIntensity sys p α t₂ - ambientCumulIntensity sys p α t₁ := by
  rw [ambientCumulIntensity, ambientCumulIntensity,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rate_along_amb sys p α 0 (t₁ : ℝ))
      (intervalIntegrable_rate_along_amb sys p α (t₁ : ℝ) (t₂ : ℝ)),
    add_sub_cancel_left]
  have hge : ∫ _ in (t₁ : ℝ)..(t₂ : ℝ), ε ≤
      ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
        sys.rate α (p.conc (Real.toNNReal s)) (p.slow (Real.toNNReal s)) :=
    intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr h12)
      intervalIntegrable_const (intervalIntegrable_rate_along_amb sys p α (t₁ : ℝ) (t₂ : ℝ))
      fun _ _ ↦ hpos α _ _
  simpa [smul_eq_mul, mul_comm] using hge

private lemma ambientCumulIntensity_strictMono_of_pos {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m) (α : Fin M) :
    StrictMono (ambientCumulIntensity sys p α) := fun t₁ t₂ hlt ↦ by
  have hge := ambientCumulIntensity_sub_ge_of_pos sys hpos p α hlt.le
  have hdiff : 0 < (t₂ : ℝ) - (t₁ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
  linarith [mul_pos hε hdiff]

/-- Ambient right-continuous inverse time change on `PdmpAmbientPath M d m`. -/
def ambientInvCumulIntensity {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) (r : ℝ) : ℝ≥0 :=
  Real.toNNReal (sInf { s : ℝ | 0 ≤ s ∧ r ≤ ambientCumulIntensity sys p α (Real.toNNReal s) })

/-- Definitional expansion of `ambientInvCumulIntensity`. -/
theorem ambientInvCumulIntensity_def {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) (α : Fin M) (r : ℝ) :
    ambientInvCumulIntensity sys p α r =
      Real.toNNReal
        (sInf { s : ℝ | 0 ≤ s ∧ r ≤ ambientCumulIntensity sys p α (Real.toNNReal s) }) := by
  let _ := sys.rate
  let _ := p.conc
  rw [ambientInvCumulIntensity]

private lemma ambientCumulIntensity_invCumulIntensity_of_pos {M d m : ℕ} (sys : PdmpSystem M d m)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) (r : ℝ≥0) :
    ambientCumulIntensity sys p α (ambientInvCumulIntensity sys p α (r : ℝ)) = (r : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / ε)
  have hstep := ambientCumulIntensity_sub_ge_of_pos sys hpos p α (zero_le (a := (n : ℝ≥0)))
  simp only [ambientCumulIntensity_zero, sub_zero, NNReal.coe_zero, NNReal.coe_natCast] at hstep
  have hr_le : (r : ℝ) ≤ ambientCumulIntensity sys p α (Real.toNNReal (n : ℝ)) := by
    rw [Real.toNNReal_natCast]
    have hle : (r : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
    linarith
  let S : Set ℝ :=
    { s : ℝ | 0 ≤ s ∧ (r : ℝ) ≤ ambientCumulIntensity sys p α (Real.toNNReal s) }
  have hS_ne : S.Nonempty := ⟨(n : ℝ), Nat.cast_nonneg n, hr_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  have hS_closed : IsClosed S := isClosed_Ici.inter
    (isClosed_le continuous_const (continuous_ambientCumulIntensity_toNNReal sys p α))
  have hs0_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hge :
      (r : ℝ) ≤ ambientCumulIntensity sys p α (ambientInvCumulIntensity sys p α (r : ℝ)) := by
    simpa [ambientInvCumulIntensity, S] using hs0_mem.2
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  have hs0_pos : 0 < sInf S := by
    by_contra h0
    push Not at h0
    have heq0 : sInf S = 0 := le_antisymm h0 hs0_mem.1
    rw [ambientInvCumulIntensity, heq0, Real.toNNReal_zero, ambientCumulIntensity_zero] at hlt
    linarith [NNReal.coe_nonneg r]
  have hev : ∀ᶠ s in 𝓝 (sInf S), (r : ℝ) < ambientCumulIntensity sys p α (Real.toNNReal s) := by
    refine (continuous_ambientCumulIntensity_toNNReal sys p α).continuousAt.eventually
      (Ioi_mem_nhds ?_)
    simpa [ambientInvCumulIntensity] using hlt
  obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let s' : ℝ := max 0 (sInf S - δ / 2)
  have hs'_lt : s' < sInf S := max_lt hs0_pos (by linarith)
  have hs'_mem : s' ∈ S := by
    refine ⟨le_max_left _ _, (hball ?_).le⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'_lt.le)]
    have h1 : sInf S - δ / 2 ≤ s' := le_max_right _ _
    linarith
  exact not_lt_of_ge (csInf_le hS_bdd hs'_mem) hs'_lt

private lemma ambientInvCumulIntensity_cumulIntensity_of_pos {M d m : ℕ} (sys : PdmpSystem M d m)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) (t : ℝ≥0) :
    ambientInvCumulIntensity sys p α (ambientCumulIntensity sys p α t) = t := by
  have hleft := ambientCumulIntensity_invCumulIntensity_of_pos sys hε hpos p α
    ⟨ambientCumulIntensity sys p α t, ambientCumulIntensity_nonneg sys p α t⟩
  exact (ambientCumulIntensity_strictMono_of_pos sys hε hpos p α).injective hleft

private def ambientCumulIso {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) : ProbabilityTheory.SkorokhodSpace.TimeChange where
  toFun t := Real.toNNReal (ambientCumulIntensity sys p α t)
  invFun r := ambientInvCumulIntensity sys p α (r : ℝ)
  left_inv t := by
    dsimp only
    rw [Real.coe_toNNReal _ (ambientCumulIntensity_nonneg sys p α t)]
    exact ambientInvCumulIntensity_cumulIntensity_of_pos sys hε hpos p α t
  right_inv r := by
    dsimp only
    rw [ambientCumulIntensity_invCumulIntensity_of_pos sys hε hpos p α r, Real.toNNReal_coe]
  map_rel_iff' {t₁ t₂} := by
    change Real.toNNReal (ambientCumulIntensity sys p α t₁) ≤
      Real.toNNReal (ambientCumulIntensity sys p α t₂) ↔ t₁ ≤ t₂
    rw [← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (ambientCumulIntensity_nonneg sys p α t₁),
      Real.coe_toNNReal _ (ambientCumulIntensity_nonneg sys p α t₂)]
    exact (ambientCumulIntensity_strictMono_of_pos sys hε hpos p α).le_iff_le

private lemma ambientCumulIso_apply {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) (t : ℝ≥0) :
    ambientCumulIso sys hε hpos p α t = Real.toNNReal (ambientCumulIntensity sys p α t) := rfl

private lemma ambientCumulIso_symm_apply {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) (r : ℝ≥0) :
    (ambientCumulIso sys hε hpos p α).symm r = ambientInvCumulIntensity sys p α (r : ℝ) := rfl

private lemma coe_ambientCumulIso_symm_le {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) (r : ℝ≥0) :
    ((ambientCumulIso sys hε hpos p α).symm r : ℝ) ≤ (r : ℝ) / ε := by
  let t : ℝ≥0 := (ambientCumulIso sys hε hpos p α).symm r
  have hge := ambientCumulIntensity_sub_ge_of_pos sys hpos p α (zero_le (a := t))
  simp only [ambientCumulIntensity_zero, sub_zero, NNReal.coe_zero] at hge
  have hct : ambientCumulIntensity sys p α t = (r : ℝ) :=
    ambientCumulIntensity_invCumulIntensity_of_pos sys hε hpos p α r
  rw [hct] at hge
  exact (le_div_iff₀' hε).mpr hge

/-- Ambient time-rescaling map
$\Psi : \mathrm{PdmpAmbientPath}\;M\;d\;m \to \tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$,
defined channelwise by $\Psi(p)_\alpha(r) = p.\mathrm{flux}_\alpha(\Lambda_\alpha^{-1}(p, r))$
whenever every reaction intensity is uniformly bounded below by $\varepsilon > 0$. -/
def ambientTimeRescaleMap {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) : MonotoneCadlagHalfLine where
  toSkorokhod :=
    ⟨fun r ↦ p.flux α ((ambientCumulIso sys hε hpos p α).symm r),
      ProbabilityTheory.isCadlag_comp_continuous_strictMono (p.flux α).toSkorokhod.isCadlag
        (ambientCumulIso sys hε hpos p α).symm.continuous
        (ambientCumulIso sys hε hpos p α).symm.strictMono⟩
  map_zero' := by
    have h0 : (ambientCumulIso sys hε hpos p α).symm 0 = 0 :=
      OrderIso.map_bot (ambientCumulIso sys hε hpos p α).symm
    change p.flux α ((ambientCumulIso sys hε hpos p α).symm 0) = 0
    rw [h0, (p.flux α).map_zero]
  monotone' := (p.flux α).monotone.comp (ambientCumulIso sys hε hpos p α).symm.monotone

@[simp]
private lemma ambientTimeRescaleMap_apply {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) (p : PdmpAmbientPath M d m)
    (α : Fin M) (r : ℝ≥0) :
    ambientTimeRescaleMap sys hε hpos p α r =
      p.flux α (ambientInvCumulIntensity sys p α (r : ℝ)) := rfl

private lemma ambientTimeRescaleMap_ofTraj_eq {M d m : ℕ} (sys sys' : PdmpSystem M d m)
    (hrate : sys'.rate = sys.rate) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys') :
    ambientTimeRescaleMap sys hε hpos (PdmpAmbientPath.ofTraj ω) =
      timeRescaleMap sys' hε (fun α x u ↦ hrate ▸ hpos α x u) ω := by
  funext α; ext r
  have hcum_eq : ∀ s : ℝ≥0,
      ambientCumulIntensity sys (PdmpAmbientPath.ofTraj ω) α s = cumulIntensity sys' ω α s := by
    intro s
    simp only [ambientCumulIntensity, cumulIntensity_def, PdmpAmbientPath.ofTraj_conc,
      PdmpAmbientPath.ofTraj_slow, hrate]
  have hinv_eq : ambientInvCumulIntensity sys (PdmpAmbientPath.ofTraj ω) α (r : ℝ) =
      invCumulIntensity sys' ω α (r : ℝ) := by
    let u : ℝ≥0 := invCumulIntensity sys' ω α (r : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / ε)
    have hstep := ambientCumulIntensity_sub_ge_of_pos sys hpos (PdmpAmbientPath.ofTraj ω) α
      (zero_le (a := (n : ℝ≥0)))
    simp only [ambientCumulIntensity_zero, sub_zero, NNReal.coe_zero,
      NNReal.coe_natCast] at hstep
    have hr_le : (r : ℝ) ≤ cumulIntensity sys' ω α (Real.toNNReal (n : ℝ)) := by
      rw [← hcum_eq, Real.toNNReal_natCast]
      have hle : (r : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
      linarith
    have hcum_u : cumulIntensity sys' ω α u = (r : ℝ) :=
      cumulIntensity_invCumulIntensity sys' ω α (NNReal.coe_nonneg r) hr_le
    calc ambientInvCumulIntensity sys (PdmpAmbientPath.ofTraj ω) α (r : ℝ)
        = ambientInvCumulIntensity sys (PdmpAmbientPath.ofTraj ω) α
            (ambientCumulIntensity sys (PdmpAmbientPath.ofTraj ω) α u) := by
          rw [hcum_eq u, hcum_u]
      _ = u := ambientInvCumulIntensity_cumulIntensity_of_pos sys hε hpos
          (PdmpAmbientPath.ofTraj ω) α u
  rw [ambientTimeRescaleMap_apply, timeRescaleMap_apply, timeRescaleFlux_def,
    PdmpAmbientPath.ofTraj_flux, hinv_eq]

private lemma ae_continuousAt_toNNReal_conc_amb {M d m : ℕ} (p : PdmpAmbientPath M d m) :
    ∀ᵐ s : ℝ ∂volume, 0 < s → ContinuousAt p.conc (Real.toNNReal s) := by
  let D : Set ℝ≥0 := { t : ℝ≥0 | ¬ ContinuousAt p.conc t }
  have hDc : D.Countable := countable_not_continuousAt_of_isCadlag p.conc.isCadlag
  have hnull : volume ((fun t : ℝ≥0 ↦ (t : ℝ)) '' D) = 0 :=
    (hDc.image _).measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, not_forall] at hs
  rcases hs with ⟨hs0, hdisc⟩
  exact ⟨Real.toNNReal s, hdisc, Real.coe_toNNReal s hs0.le⟩

private lemma tendsto_ambientCumulIntensity {M d m : ℕ} (sys : PdmpSystem M d m)
    {p : ℕ → PdmpAmbientPath M d m} {p₀ : PdmpAmbientPath M d m}
    (hp : Tendsto p atTop (𝓝 p₀)) (α : Fin M) (t : ℝ≥0) :
    Tendsto (fun n ↦ ambientCumulIntensity sys (p n) α t) atTop
      (𝓝 (ambientCumulIntensity sys p₀ α t)) := by
  have hx_lim : Tendsto (fun n ↦ (p n).conc) atTop (𝓝 p₀.conc) :=
    PdmpAmbientPath.continuous_conc.continuousAt.tendsto.comp hp
  have hu_lim : Tendsto (fun n ↦ (p n).slow) atTop (𝓝 p₀.slow) :=
    PdmpAmbientPath.continuous_slow.continuousAt.tendsto.comp hp
  let F : ℕ → ℝ → ℝ := fun n s ↦
    sys.rate α ((p n).conc (Real.toNNReal s)) ((p n).slow (Real.toNNReal s))
  let f : ℝ → ℝ := fun s ↦
    sys.rate α (p₀.conc (Real.toNNReal s)) (p₀.slow (Real.toNNReal s))
  have hae_lim : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)),
      Tendsto (fun n ↦ F n s) atTop (𝓝 (f s)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_continuousAt_toNNReal_conc_amb p₀] with s hs_cont hs_ioc
    exact (continuous_rate_prod sys α).continuousAt.tendsto.comp
      ((tendsto_apply_of_tendsto_skorokhod hx_lim (hs_cont hs_ioc.1)).prodMk_nhds
        ((continuous_eval_const (Real.toNNReal s)).continuousAt.tendsto.comp hu_lim))
  have hint := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ sys.rateBound)
    (fun n ↦ (intervalIntegrable_rate_along_amb sys (p n) α 0 (t : ℝ)).1.aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ Eventually.of_forall fun s ↦ by
      change |F n s| ≤ sys.rateBound
      rw [abs_of_nonneg (sys.rate_nonneg α _ _)]
      exact sys.rate_le α _ _)
    hae_lim
  simpa only [F, f, ambientCumulIntensity, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    using hint

private lemma eventually_uniform_ambientCumulIntensity {M d m : ℕ} (sys : PdmpSystem M d m)
    {p : ℕ → PdmpAmbientPath M d m} {p₀ : PdmpAmbientPath M d m}
    (hp : Tendsto p atTop (𝓝 p₀)) (α : Fin M) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ≤ T,
      |ambientCumulIntensity sys (p n) α t - ambientCumulIntensity sys p₀ α t| < η := by
  let δ : ℝ := η / (3 * sys.rateBound)
  have hδ : 0 < δ := div_pos hη (mul_pos (by norm_num) sys.rateBound_pos)
  obtain ⟨m₀, hm⟩ := exists_nat_gt ((T : ℝ) / δ)
  let N : ℕ := m₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m₀)
  let grid : Fin (N + 1) → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * (T : ℝ) / (N : ℝ), by positivity⟩
  have hgrid_step : (T : ℝ) / (N : ℝ) < δ := by
    have h1 : (T : ℝ) / δ < (N : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m₀)
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ).mp h1 |>.trans_eq (mul_comm _ _))
  have hgrid_conv : ∀ᶠ n in atTop, ∀ k : Fin (N + 1),
      |ambientCumulIntensity sys (p n) α (grid k) - ambientCumulIntensity sys p₀ α (grid k)| <
        η / 3 :=
    eventually_all.mpr fun k ↦ Metric.tendsto_nhds.mp
      (tendsto_ambientCumulIntensity sys hp α (grid k)) (η / 3) (by positivity)
  filter_upwards [hgrid_conv] with n hn t ht
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht (zero_le (a := t))
    subst ht0; simp [hη]
  · let k : ℕ := min N ⌊(t : ℝ) * (N : ℝ) / (T : ℝ)⌋₊
    let kf : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩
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
    have h1 := (abs_ambientCumulIntensity_sub_le sys (p n) α t (grid kf)).trans_lt hK_dist
    have h2 := hn kf
    have h3 := (abs_ambientCumulIntensity_sub_le sys p₀ α (grid kf) t).trans_lt
      (by rwa [abs_sub_comm])
    have htri : |ambientCumulIntensity sys (p n) α t - ambientCumulIntensity sys p₀ α t| ≤
        |ambientCumulIntensity sys (p n) α t - ambientCumulIntensity sys (p n) α (grid kf)| +
        |ambientCumulIntensity sys (p n) α (grid kf) - ambientCumulIntensity sys p₀ α (grid kf)| +
        |ambientCumulIntensity sys p₀ α (grid kf) - ambientCumulIntensity sys p₀ α t| := by
      calc _ ≤ |ambientCumulIntensity sys (p n) α t - ambientCumulIntensity sys p₀ α (grid kf)| +
              |ambientCumulIntensity sys p₀ α (grid kf) - ambientCumulIntensity sys p₀ α t| :=
            abs_sub_le _ _ _
        _ ≤ _ := add_le_add (abs_sub_le _ _ _) le_rfl
    linarith

/-- Continuity of `ambientTimeRescaleMap sys hε hpos` on `PdmpAmbientPath M d m`. -/
theorem continuous_ambientTimeRescaleMap {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) :
    Continuous (ambientTimeRescaleMap sys hε hpos) := by
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  refine tendsto_pi_nhds.mpr fun α ↦ ?_
  rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff,
    ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro R η hη
  let T : ℝ≥0 := Real.toNNReal ((R : ℝ) / ε) + 1
  let η' : ℝ := min (η / 4) (η / (4 * (sys.rateBound + 1)))
  have hη' : 0 < η' := lt_min (by positivity) (div_pos hη (by linarith [sys.rateBound_pos]))
  have hflux_lim : Tendsto (fun n ↦ ((p n).flux α).toSkorokhod) atTop
      (𝓝 (p₀.flux α).toSkorokhod) := by
    have h1 := PdmpAmbientPath.continuous_flux.continuousAt.tendsto.comp hp
    have h2 := (continuous_apply α).continuousAt.tendsto.comp h1
    exact MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp h2
  have hev_flux : ∀ᶠ n in atTop, ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
      ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (p₀.flux α).toSkorokhod
        ((p n).flux α).toSkorokhod T γ < η' :=
    (ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hflux_lim) T η' hη'
  have hev_cum := eventually_uniform_ambientCumulIntensity sys hp α T (η := η / 4) (by positivity)
  filter_upwards [hev_flux, hev_cum] with n ⟨γ, hγ⟩ hcum
  let γ' : ProbabilityTheory.SkorokhodSpace.TimeChange :=
    ((ambientCumulIso sys hε hpos (p n) α).symm.trans γ).trans (ambientCumulIso sys hε hpos p₀ α)
  refine ⟨γ', ?_⟩
  rw [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_lt_iff]
  have ht_le : ∀ r ≤ R, (ambientCumulIso sys hε hpos (p n) α).symm r ≤ T := fun r hr ↦ by
    have hle : ((ambientCumulIso sys hε hpos (p n) α).symm r : ℝ) ≤ (R : ℝ) / ε :=
      (coe_ambientCumulIso_symm_le sys hε hpos (p n) α r).trans
        (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hr) hε.le)
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr hle |>.trans (le_add_right le_rfl)
  constructor
  · refine (ProbabilityTheory.SkorokhodSpace.timeDistortion_le fun r hr ↦ ?_).trans_lt
      (show (3 / 4 : ℝ) * η < η by linarith)
    let t : ℝ≥0 := (ambientCumulIso sys hε hpos (p n) α).symm r
    have htT : t ≤ T := ht_le r hr
    have hγ'_coe : (γ' r : ℝ) = ambientCumulIntensity sys p₀ α (γ t) := by
      change (ambientCumulIso sys hε hpos p₀ α (γ t) : ℝ) = _
      rw [ambientCumulIso_apply, Real.coe_toNNReal _ (ambientCumulIntensity_nonneg sys p₀ α _)]
    have hr_coe : (r : ℝ) = ambientCumulIntensity sys (p n) α t :=
      (ambientCumulIntensity_invCumulIntensity_of_pos sys hε hpos (p n) α r).symm
    have htd : |(γ t : ℝ) - (t : ℝ)| < η' :=
      (ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ htT).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt
          (p₀.flux α).toSkorokhod ((p n).flux α).toSkorokhod T γ).trans_lt hγ)
    have h1 : |ambientCumulIntensity sys p₀ α (γ t) - ambientCumulIntensity sys p₀ α t| ≤
        η / 4 := by
      have hK_lt : sys.rateBound * |(γ t : ℝ) - (t : ℝ)| ≤
          sys.rateBound * (η / (4 * (sys.rateBound + 1))) :=
        mul_le_mul_of_nonneg_left (htd.le.trans (min_le_right _ _)) sys.rateBound_pos.le
      have hfrac : sys.rateBound * (η / (4 * (sys.rateBound + 1))) ≤ η / 4 := by
        have hposK : 0 < sys.rateBound + 1 := by linarith [sys.rateBound_pos]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sys.rateBound_pos]
      exact (abs_ambientCumulIntensity_sub_le sys p₀ α (γ t) t).trans (hK_lt.trans hfrac)
    have h2 : |ambientCumulIntensity sys p₀ α t - ambientCumulIntensity sys (p n) α t| < η / 4 :=
      by rw [abs_sub_comm]; exact hcum t htT
    rw [hγ'_coe, hr_coe]
    linarith [abs_sub_le (ambientCumulIntensity sys p₀ α (γ t))
      (ambientCumulIntensity sys p₀ α t) (ambientCumulIntensity sys (p n) α t)]
  · refine (ProbabilityTheory.SkorokhodSpace.distSupAt_le fun r hr ↦ ?_).trans_lt
      (show η / 4 < η by linarith)
    let t : ℝ≥0 := (ambientCumulIso sys hε hpos (p n) α).symm r
    have htT : t ≤ T := ht_le r hr
    have hsymm : (ambientCumulIso sys hε hpos p₀ α).symm (γ' r) = γ t := by
      change (ambientCumulIso sys hε hpos p₀ α).symm (ambientCumulIso sys hε hpos p₀ α (γ t)) = γ t
      exact (ambientCumulIso sys hε hpos p₀ α).symm_apply_apply (γ t)
    change dist (p₀.flux α ((ambientCumulIso sys hε hpos p₀ α).symm (γ' r)))
      ((p n).flux α t) ≤ η / 4
    rw [hsymm]
    exact ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt (p₀.flux α).toSkorokhod
      ((p n).flux α).toSkorokhod γ htT).trans
      (ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt (p₀.flux α).toSkorokhod
        ((p n).flux α).toSkorokhod T γ)).trans (hγ.le.trans (min_le_left _ _))

/-- Pushforward identity on `PdmpAmbientPath M d m`: for $N > 0$ and a uniformly positive-rate
system, pushing `pdmpAmbientLaw` forward by `ambientTimeRescaleMap` recovers `scaledPoissonLaw`. -/
theorem pdmpAmbientLaw_map_ambientTimeRescaleMap_eq {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConcSeq : ℕ → Fin d → ℝ) (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (initSlowSeq : ℕ → Fin m → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) {N : ℕ} (hN : 0 < N) :
    (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N).map
        (ambientTimeRescaleMap sys hε hpos) =
      scaledPoissonLaw M N := by
  let sysN := sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)
  rw [pdmpAmbientLaw_def, Measure.map_map
    (continuous_ambientTimeRescaleMap sys hε hpos).measurable
    PdmpAmbientPath.continuous_ofTraj.measurable]
  have hcomp : ambientTimeRescaleMap sys hε hpos ∘ (PdmpAmbientPath.ofTraj (sys := sysN)) =
      timeRescaleMap sysN hε (fun α x u ↦ hpos α x u) :=
    funext fun ω ↦ ambientTimeRescaleMap_ofTraj_eq sys sysN rfl hε hpos ω
  rw [hcomp]
  exact pdmpLaw_map_timeRescaleMap_eq sysN hε hpos hN

end AmbientTimeRescale

/-! ### 2. Uniformly Positive-Rate LDP on `PdmpAmbientPath` -/

section AmbientPositiveRateLDP

private lemma continuous_of_hasLocallyIntegrableDeriv {f : ℝ≥0 → ℝ} {f' : ℝ → ℝ}
    (hf : HasLocallyIntegrableDeriv f f') : Continuous f := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f' volume a b := fun a b ↦
    (hf.2.1.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hcont_prim : Continuous fun t : ℝ≥0 ↦ f 0 + ∫ s in (0 : ℝ)..(t : ℝ), f' s :=
    continuous_const.add ((intervalIntegral.continuous_primitive hint 0).comp NNReal.continuous_coe)
  simpa only [show (fun t : ℝ≥0 ↦ f 0 + ∫ s in (0 : ℝ)..(t : ℝ), f' s) = f from
    funext fun t ↦ (hf.2.2 t).symm] using hcont_prim

private lemma tendsto_uniform_of_tendsto_skorokhod_continuous
    {y : ℕ → MonotoneCadlagHalfLine} {y₀ : MonotoneCadlagHalfLine}
    (hy₀ : Continuous y₀) (hy : Tendsto y atTop (𝓝 y₀)) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ r ≤ T, |y k r - y₀ r| < ε := by
  have huc : UniformContinuousOn (fun r : ℝ≥0 ↦ y₀ r) (Set.Icc 0 (T + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hy₀.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_unif⟩ := huc (ε / 2) (half_pos hε)
  let δ' : ℝ := min δ (min 1 (ε / 2))
  have hδ' : 0 < δ' := lt_min hδ (lt_min zero_lt_one (half_pos hε))
  have hy_sk : Tendsto (fun k ↦ (y k).toSkorokhod) atTop (𝓝 y₀.toSkorokhod) :=
    MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp hy
  have hev := (ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hy_sk)
    T δ' hδ'
  filter_upwards [hev] with k ⟨γ, hγ⟩ r hr
  rw [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_lt_iff] at hγ
  have htd : |(γ r : ℝ) - (r : ℝ)| < δ' :=
    (ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ hr).trans_lt hγ.1
  have hdist : dist (y₀ (γ r)) (y k r) < δ' :=
    (ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt y₀.toSkorokhod (y k).toSkorokhod γ
      hr).trans_lt hγ.2
  have hγ_le : γ r ≤ T + 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    have hlt1 : (γ r : ℝ) - (r : ℝ) < 1 := (abs_lt.mp htd).2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    have hr_coe : (r : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hr
    linarith
  have hγ_mem : γ r ∈ Set.Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le (a := γ r), hγ_le⟩
  have hr_mem : r ∈ Set.Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le (a := r), hr.trans (le_add_right le_rfl)⟩
  have hdist_r : dist (γ r) r < δ := by
    rw [NNReal.dist_eq]
    exact htd.trans_le (min_le_left _ _)
  have h1 : |y₀ (γ r) - y₀ r| < ε / 2 := by
    simpa [Real.dist_eq] using hδ_unif (γ r) hγ_mem r hr_mem hdist_r
  have h2 : |y k r - y₀ (γ r)| < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  linarith [abs_sub_le (y k r) (y₀ (γ r)) (y₀ r)]

private def ambRatGridLdp (a b : ℕ) : ℝ≥0 :=
  (a : ℝ≥0) / ((b : ℝ≥0) + 1)

private lemma ambRatGridLdp_coe (a b : ℕ) :
    (ambRatGridLdp a b : ℝ) = (a : ℝ) / ((b : ℝ) + 1) := by
  simp [ambRatGridLdp]

private lemma ambRatGridLdp_le_nat (a b : ℕ) : ambRatGridLdp a b ≤ (a : ℝ≥0) := by
  simpa [ambRatGridLdp] using div_le_self (zero_le (a := (a : ℝ≥0)))
    (by exact_mod_cast Nat.succ_pos b : (1 : ℝ≥0) ≤ (b : ℝ≥0) + 1)

private lemma extract_subseq_cumulIntensity_amb {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : ℕ → PdmpAmbientPath M d m) :
    ∃ (Λ_lim : Fin M → ℝ≥0 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ α t₁ t₂, |Λ_lim α t₁ - Λ_lim α t₂| ≤ sys.rateBound * |(t₁ : ℝ) - (t₂ : ℝ)|) ∧
      (∀ (T : ℝ≥0) (α : Fin M), ∀ η > 0,
        ∀ᶠ k in atTop, ∀ t ≤ T, |ambientCumulIntensity sys (p (φ k)) α t - Λ_lim α t| < η) := by
  let I : Fin M × ℕ × ℕ → Type := fun q ↦ Set.Icc (0 : ℝ) (sys.rateBound * (q.2.1 : ℝ))
  have : ∀ q, CompactSpace (I q) := fun q ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → ∀ q : Fin M × ℕ × ℕ, I q := fun k q ↦
    ⟨ambientCumulIntensity sys (p k) q.1 (ambRatGridLdp q.2.1 q.2.2),
      ambientCumulIntensity_nonneg sys (p k) q.1 _,
      (by
        have hsub := ambientCumulIntensity_sub_le sys (p k) q.1
          (zero_le (a := ambRatGridLdp q.2.1 q.2.2))
        rw [ambientCumulIntensity_zero, sub_zero, NNReal.coe_zero, sub_zero] at hsub
        exact hsub.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast ambRatGridLdp_le_nat q.2.1 q.2.2) sys.rateBound_pos.le))⟩
  obtain ⟨g_sub, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (∀ q : Fin M × ℕ × ℕ, I q))).isSeqCompact
      (fun _ ↦ Set.mem_univ _) (x := F)
  let g : Fin M → ℕ → ℕ → ℝ := fun α a b ↦ (g_sub (α, a, b)).1
  have hg_lim : ∀ α a b,
      Tendsto (fun k ↦ ambientCumulIntensity sys (p (φ k)) α (ambRatGridLdp a b)) atTop
        (𝓝 (g α a b)) := fun α a b ↦
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) (α, a, b))
  have hg_nonneg : ∀ α a b, 0 ≤ g α a b := fun α a b ↦ (g_sub (α, a, b)).2.1
  have hg_mono : ∀ (α : Fin M) {a₁ b₁ a₂ b₂ : ℕ},
      ambRatGridLdp a₁ b₁ ≤ ambRatGridLdp a₂ b₂ → g α a₁ b₁ ≤ g α a₂ b₂ :=
    fun α {_ _ _ _} hle ↦
      le_of_tendsto_of_tendsto (hg_lim α _ _) (hg_lim α _ _)
        (Eventually.of_forall fun k ↦ ambientCumulIntensity_mono sys (p (φ k)) α hle)
  have hg_lip : ∀ (α : Fin M) (a₁ b₁ a₂ b₂ : ℕ),
      |g α a₁ b₁ - g α a₂ b₂| ≤
        sys.rateBound * |(ambRatGridLdp a₁ b₁ : ℝ) - (ambRatGridLdp a₂ b₂ : ℝ)| := by
    intro α a₁ b₁ a₂ b₂
    refine le_of_tendsto ((hg_lim α a₁ b₁).sub (hg_lim α a₂ b₂)).abs ?_
    exact Eventually.of_forall fun k ↦ abs_ambientCumulIntensity_sub_le sys (p (φ k)) α _ _
  let Λ_lim : Fin M → ℝ≥0 → ℝ := fun α t ↦
    sInf { r : ℝ | ∃ a b : ℕ, t ≤ ambRatGridLdp a b ∧ g α a b = r }
  have hne : ∀ α t, { r : ℝ | ∃ a b : ℕ, t ≤ ambRatGridLdp a b ∧ g α a b = r }.Nonempty :=
    fun α t ↦ ⟨g α (Nat.ceil (t : ℝ)) 0, Nat.ceil (t : ℝ), 0, by
      rw [← NNReal.coe_le_coe, ambRatGridLdp_coe]; simp [Nat.le_ceil], rfl⟩
  have hbdd : ∀ α t, BddBelow { r : ℝ | ∃ a b : ℕ, t ≤ ambRatGridLdp a b ∧ g α a b = r } :=
    fun α t ↦ ⟨0, by rintro _ ⟨a, b, _, rfl⟩; exact hg_nonneg α a b⟩
  have hle_grid : ∀ α t a b, t ≤ ambRatGridLdp a b → Λ_lim α t ≤ g α a b := fun α t a b h ↦
    csInf_le (hbdd α t) ⟨a, b, h, rfl⟩
  have hgrid_le : ∀ α t a b, ambRatGridLdp a b ≤ t → g α a b ≤ Λ_lim α t := fun α t a b h ↦
    le_csInf (hne α t) fun _ ⟨a', b', ht', hr⟩ ↦ hr ▸ hg_mono α (h.trans ht')
  have h_at_grid : ∀ α a b, Λ_lim α (ambRatGridLdp a b) = g α a b := fun α a b ↦
    le_antisymm (hle_grid α _ a b le_rfl) (hgrid_le α _ a b le_rfl)
  have hΛ_mono : ∀ α, Monotone (Λ_lim α) := fun α s t hst ↦
    le_csInf (hne α t) fun _ ⟨a, b, ht, hr⟩ ↦ hr ▸ hle_grid α s a b (hst.trans ht)
  have hΛ_lip : ∀ α t₁ t₂, |Λ_lim α t₁ - Λ_lim α t₂| ≤ sys.rateBound * |(t₁ : ℝ) - (t₂ : ℝ)| := by
    intro α t₁ t₂
    wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [abs_sub_comm (Λ_lim α t₁), abs_sub_comm (t₁ : ℝ)]
      exact this t₂ t₁ (le_of_not_ge h12)
    rw [abs_sub_comm (Λ_lim α t₁), abs_sub_comm (t₁ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (hΛ_mono α h12)),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h12))]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨m₀, hm₀⟩ :=
      exists_nat_one_div_lt (div_pos hδ (mul_pos two_pos sys.rateBound_pos))
    have hm1 : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
    let j₁ : ℕ := Nat.floor ((t₁ : ℝ) * ((m₀ : ℝ) + 1))
    let j₂ : ℕ := Nat.floor ((t₂ : ℝ) * ((m₀ : ℝ) + 1)) + 1
    have hj₁ : ambRatGridLdp j₁ m₀ ≤ t₁ := by
      rw [← NNReal.coe_le_coe, ambRatGridLdp_coe, div_le_iff₀ hm1]
      exact Nat.floor_le (by positivity)
    have hj₂ : t₂ ≤ ambRatGridLdp j₂ m₀ := by
      rw [← NNReal.coe_le_coe, ambRatGridLdp_coe, le_div_iff₀ hm1]
      dsimp only [j₂]; push_cast
      exact (Nat.lt_floor_add_one ((t₂ : ℝ) * ((m₀ : ℝ) + 1))).le
    have hdiff_j₁ : (t₁ : ℝ) - (ambRatGridLdp j₁ m₀ : ℝ) ≤ 1 / ((m₀ : ℝ) + 1) := by
      rw [ambRatGridLdp_coe]
      have h1 : (t₁ : ℝ) * ((m₀ : ℝ) + 1) ≤ (j₁ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have h2 : (t₁ : ℝ) ≤ ((j₁ : ℝ) + 1) / ((m₀ : ℝ) + 1) := (le_div_iff₀ hm1).mpr h1
      rw [add_div] at h2; linarith
    have hdiff_j₂ : (ambRatGridLdp j₂ m₀ : ℝ) - (t₂ : ℝ) ≤ 1 / ((m₀ : ℝ) + 1) := by
      rw [ambRatGridLdp_coe]
      have h1 : (Nat.floor ((t₂ : ℝ) * ((m₀ : ℝ) + 1)) : ℝ) ≤ (t₂ : ℝ) * ((m₀ : ℝ) + 1) :=
        Nat.floor_le (by positivity)
      dsimp only [j₂]; push_cast; rw [add_div]
      have h2 : (Nat.floor ((t₂ : ℝ) * ((m₀ : ℝ) + 1)) : ℝ) / ((m₀ : ℝ) + 1) ≤ (t₂ : ℝ) :=
        (div_le_iff₀ hm1).mpr h1
      linarith
    have h_g12 := hg_lip α j₂ m₀ j₁ m₀
    rw [abs_of_nonneg (sub_nonneg.mpr (hg_mono α (hj₁.trans (h12.trans hj₂)))),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hj₁.trans (h12.trans hj₂))))] at h_g12
    have h1 : Λ_lim α t₂ - Λ_lim α t₁ ≤ g α j₂ m₀ - g α j₁ m₀ :=
      sub_le_sub (hle_grid α t₂ j₂ m₀ hj₂) (hgrid_le α t₁ j₁ m₀ hj₁)
    have h2 : sys.rateBound * (2 / ((m₀ : ℝ) + 1)) ≤ δ := by
      have hm_lt : 2 / ((m₀ : ℝ) + 1) < δ / sys.rateBound := calc
        2 / ((m₀ : ℝ) + 1) = 2 * (1 / ((m₀ : ℝ) + 1)) := by ring
        _ < 2 * (δ / (2 * sys.rateBound)) := mul_lt_mul_of_pos_left hm₀ two_pos
        _ = δ / sys.rateBound := by field_simp [sys.rateBound_pos.ne']
      calc sys.rateBound * (2 / ((m₀ : ℝ) + 1))
          ≤ sys.rateBound * (δ / sys.rateBound) :=
            mul_le_mul_of_nonneg_left hm_lt.le sys.rateBound_pos.le
        _ = δ := mul_div_cancel₀ _ sys.rateBound_pos.ne'
    have h2_div : (2 : ℝ) / ((m₀ : ℝ) + 1) = 1 / ((m₀ : ℝ) + 1) + 1 / ((m₀ : ℝ) + 1) := by ring
    calc Λ_lim α t₂ - Λ_lim α t₁
        ≤ sys.rateBound * ((ambRatGridLdp j₂ m₀ : ℝ) - (ambRatGridLdp j₁ m₀ : ℝ)) :=
          h1.trans h_g12
      _ ≤ sys.rateBound * ((t₂ : ℝ) - (t₁ : ℝ) + 2 / ((m₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [hdiff_j₁, hdiff_j₂, h2_div])
            sys.rateBound_pos.le
      _ = sys.rateBound * ((t₂ : ℝ) - (t₁ : ℝ)) + sys.rateBound * (2 / ((m₀ : ℝ) + 1)) := by ring
      _ ≤ sys.rateBound * ((t₂ : ℝ) - (t₁ : ℝ)) + δ := add_le_add le_rfl h2
  refine ⟨Λ_lim, φ, hφ_mono, hΛ_lip, fun T α η hη ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ :=
    exists_nat_one_div_lt (div_pos hη (mul_pos (by norm_num : (0 : ℝ) < 3) sys.rateBound_pos))
  have hm1 : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  let T' : ℕ := Nat.ceil (T : ℝ)
  let P : ℕ := T' * (m₀ + 1) + 1
  have hgrid_ev : ∀ᶠ k in atTop, ∀ j : Fin (P + 1),
      |ambientCumulIntensity sys (p (φ k)) α (ambRatGridLdp j.1 m₀) - g α j.1 m₀| < η / 3 := by
    rw [eventually_all]
    intro j
    have h := Metric.tendsto_nhds.mp (hg_lim α j.1 m₀) (η / 3) (by positivity)
    exact h.mono fun k hk ↦ by simpa [Real.dist_eq] using hk
  filter_upwards [hgrid_ev] with k hk t ht
  let j : ℕ := Nat.floor ((t : ℝ) * ((m₀ : ℝ) + 1))
  have hj_lt_P : j < P := by
    have htT' : (t : ℝ) ≤ (T' : ℝ) := (NNReal.coe_le_coe.mpr ht).trans (Nat.le_ceil (T : ℝ))
    have h1 : (j : ℝ) ≤ (T' : ℝ) * ((m₀ : ℝ) + 1) :=
      (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right htT' hm1.le)
    have h2 : j ≤ T' * (m₀ + 1) := by
      exact_mod_cast (by push_cast; exact h1 : (j : ℝ) ≤ (T' * (m₀ + 1) : ℕ))
    dsimp only [P]; omega
  have hj_le_t : ambRatGridLdp j m₀ ≤ t := by
    rw [← NNReal.coe_le_coe, ambRatGridLdp_coe, div_le_iff₀ hm1]
    exact Nat.floor_le (by positivity)
  have ht_diff : |(t : ℝ) - (ambRatGridLdp j m₀ : ℝ)| ≤ 1 / ((m₀ : ℝ) + 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hj_le_t)), ambRatGridLdp_coe]
    have h1 := (Nat.lt_floor_add_one ((t : ℝ) * ((m₀ : ℝ) + 1))).le
    have h2 : (t : ℝ) ≤ ((j : ℝ) + 1) / ((m₀ : ℝ) + 1) := (le_div_iff₀ hm1).mpr h1
    rw [add_div] at h2; linarith
  have hK_lt : sys.rateBound * |(t : ℝ) - (ambRatGridLdp j m₀ : ℝ)| < η / 3 := by
    calc sys.rateBound * |(t : ℝ) - (ambRatGridLdp j m₀ : ℝ)|
        ≤ sys.rateBound * (1 / ((m₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ht_diff sys.rateBound_pos.le
      _ < sys.rateBound * (η / (3 * sys.rateBound)) :=
          mul_lt_mul_of_pos_left hm₀ sys.rateBound_pos
      _ = η / 3 := by field_simp [sys.rateBound_pos.ne']
  have h1 : |ambientCumulIntensity sys (p (φ k)) α t -
      ambientCumulIntensity sys (p (φ k)) α (ambRatGridLdp j m₀)| < η / 3 :=
    (abs_ambientCumulIntensity_sub_le sys (p (φ k)) α t (ambRatGridLdp j m₀)).trans_lt hK_lt
  have h2 : |ambientCumulIntensity sys (p (φ k)) α (ambRatGridLdp j m₀) -
      Λ_lim α (ambRatGridLdp j m₀)| < η / 3 := by
    rw [h_at_grid]; exact hk ⟨j, Nat.lt_succ_of_lt hj_lt_P⟩
  have h3 : |Λ_lim α (ambRatGridLdp j m₀) - Λ_lim α t| < η / 3 := by
    rw [abs_sub_comm] at ht_diff ⊢
    exact (hΛ_lip α t (ambRatGridLdp j m₀)).trans_lt hK_lt
  have htri : |ambientCumulIntensity sys (p (φ k)) α t - Λ_lim α t| ≤
      |ambientCumulIntensity sys (p (φ k)) α t -
        ambientCumulIntensity sys (p (φ k)) α (ambRatGridLdp j m₀)| +
      |ambientCumulIntensity sys (p (φ k)) α (ambRatGridLdp j m₀) - Λ_lim α (ambRatGridLdp j m₀)| +
      |Λ_lim α (ambRatGridLdp j m₀) - Λ_lim α t| := by
    calc _ ≤ |ambientCumulIntensity sys (p (φ k)) α t - Λ_lim α (ambRatGridLdp j m₀)| +
            |Λ_lim α (ambRatGridLdp j m₀) - Λ_lim α t| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (abs_sub_le _ _ _) le_rfl
  linarith

private lemma metrizableSpace_fin_monotone {M : ℕ} :
    TopologicalSpace.MetrizableSpace (Fin M → MonotoneCadlagHalfLine) := by
  have : TopologicalSpace.PseudoMetrizableSpace MonotoneCadlagHalfLine :=
    MonotoneCadlagHalfLine.isInducing_toSkorokhod.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace (Fin M → MonotoneCadlagHalfLine) :=
    inferInstance
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

/-- **Full Large Deviation Principle on `PdmpAmbientPath M d m`** under a uniform positive rate
assumption $\lambda_\alpha(x, u) \ge \varepsilon > 0$ and converging initial conditions
$(\hat{x}_0^N, \hat{u}_0^N) \to (\hat{x}_0, \hat{u}_0)$. -/
theorem hasLDP_pdmpAmbientLaw_of_posRate {M d m : ℕ} (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ α x u, ε ≤ sys.rate α x u) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
      (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq) (pdmpAmbientRate sys) := by
  let P_N := pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq
  let sysSeq : ℕ → PdmpSystem M d m := fun N ↦
    sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)
  let Ψ := ambientTimeRescaleMap sys hε hpos
  have hΨ_cont : Continuous Ψ := continuous_ambientTimeRescaleMap sys hε hpos
  have htight := isExponentiallyTight_pdmpAmbientLaw sys hConcNonneg hConcLim hSlowLim
  refine
    { lowerSemicontinuous := (isGoodRateFunction_pdmpAmbientRate sys).lowerSemicontinuous
      lower_bound := fun O hO ↦ ?_
      upper_bound := fun F hF ↦ ?_ }
  · rw [EReal.neg_le, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]
    intro p₀ hp₀
    rcases eq_top_or_lt_top (pdmpAmbientRate sys p₀) with htop | hlt
    · simp [htop]
    obtain ⟨ω₀, rfl⟩ := mem_range_ofTraj_of_pdmpAmbientRate_lt_top sys hlt
    have hω₀_rate : pdmpRate sys ω₀ < ⊤ := by simpa using hlt
    let y₀ : Fin M → MonotoneCadlagHalfLine := Ψ (PdmpAmbientPath.ofTraj ω₀)
    have hy₀_eq : y₀ = timeRescaleMap sys hε hpos ω₀ :=
      ambientTimeRescaleMap_ofTraj_eq sys sys rfl hε hpos ω₀
    have hy₀_rate : poissonRate y₀ = pdmpRate sys ω₀ := by
      rw [hy₀_eq]; exact poissonRate_timeRescaleMap_eq_pdmpRate sys hε hpos ω₀
    have hy₀_cont : ∀ α : Fin M, Continuous (y₀ α) := by
      have hy₀_lt : poissonRate y₀ < ⊤ := hy₀_rate.symm ▸ hω₀_rate
      rw [poissonRate_def] at hy₀_lt
      have h_ne_top : (⨅ (ydot : Fin M → ℝ → ℝ)
          (_ : ∀ α, HasLocallyIntegrableDeriv (y₀ α) (ydot α)),
          ∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot α r))) <
          ⊤ := hy₀_lt
      by_contra hnot
      push Not at hnot
      obtain ⟨α₀, hα₀⟩ := hnot
      have h_empty : ∀ ydot : Fin M → ℝ → ℝ, ¬ ∀ α, HasLocallyIntegrableDeriv (y₀ α) (ydot α) :=
        fun ydot h ↦ hα₀ (continuous_of_hasLocallyIntegrableDeriv (h α₀))
      have htop_eq : (⨅ (ydot : Fin M → ℝ → ℝ)
          (_ : ∀ α, HasLocallyIntegrableDeriv (y₀ α) (ydot α)),
          ∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot α r))) =
          ⊤ := by
        simp [h_empty]
      rw [htop_eq] at h_ne_top
      exact lt_irrefl ⊤ h_ne_top
    have hopen_win : ∃ (W : Set (Fin M → MonotoneCadlagHalfLine)) (N₀ : ℕ),
        IsOpen W ∧ y₀ ∈ W ∧
        ∀ N ≥ N₀, ∀ ω : PdmpTrajectory (sysSeq N),
          Ψ (PdmpAmbientPath.ofTraj ω) ∈ W → PdmpAmbientPath.ofTraj ω ∈ O := by
      have := metrizableSpace_fin_monotone (M := M)
      let _ : MetricSpace (Fin M → MonotoneCadlagHalfLine) :=
        TopologicalSpace.metrizableSpaceMetric (Fin M → MonotoneCadlagHalfLine)
      let _ : MetricSpace (PdmpAmbientPath M d m) :=
        TopologicalSpace.metrizableSpaceMetric (PdmpAmbientPath M d m)
      obtain ⟨b, hb⟩ := (𝓝 y₀).exists_antitone_basis
      by_contra hbad
      push Not at hbad
      have hstep : ∀ k : ℕ, ∃ (N : ℕ) (ω : PdmpTrajectory (sysSeq N)),
          k ≤ N ∧ Ψ (PdmpAmbientPath.ofTraj ω) ∈ b k ∧ PdmpAmbientPath.ofTraj ω ∉ O := by
        intro k
        obtain ⟨W_k, hWk_sub, hWk_open, hWk_y0⟩ :=
          mem_nhds_iff.mp (hb.toHasBasis.mem_of_mem trivial : b k ∈ 𝓝 y₀)
        obtain ⟨N, hNk, ω, hωW, hωO⟩ := hbad W_k k hWk_open hWk_y0
        exact ⟨N, ω, hNk, hWk_sub hωW, hωO⟩
      choose Nseq ωseq hNseq_ge hΨ_mem hnotO using hstep
      have hNseq_top : Tendsto Nseq atTop atTop :=
        tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ hk.trans (hNseq_ge k)⟩
      have hy_lim : Tendsto (fun k ↦ Ψ (PdmpAmbientPath.ofTraj (ωseq k))) atTop (𝓝 y₀) :=
        hb.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
          eventually_atTop.mpr ⟨k, fun m hm ↦ hb.antitone hm (hΨ_mem m)⟩
      obtain ⟨Λ_lim, φ, hφ_mono, hΛ_lip, hΛ_unif⟩ :=
        extract_subseq_cumulIntensity_amb sys (fun k ↦ PdmpAmbientPath.ofTraj (ωseq k))
      let N' := Nseq ∘ φ
      have hN'_top : Tendsto N' atTop atTop := hNseq_top.comp hφ_mono.tendsto_atTop
      have hy'_lim : Tendsto (fun k ↦ Ψ (PdmpAmbientPath.ofTraj (ωseq (φ k)))) atTop (𝓝 y₀) :=
        hy_lim.comp hφ_mono.tendsto_atTop
      have hΛ_tendsto : ∀ α t,
          Tendsto (fun k ↦ ambientCumulIntensity sys (PdmpAmbientPath.ofTraj (ωseq (φ k))) α t)
            atTop (𝓝 (Λ_lim α t)) := fun α t ↦
        Metric.tendsto_nhds.mpr fun η hη ↦ (hΛ_unif t α η hη).mono fun k hk ↦ by
          simpa [Real.dist_eq] using hk t le_rfl
      have hflux_unif : ∀ (T : ℝ≥0) (α : Fin M), ∀ δ > 0,
          ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ≤ T,
            |(ωseq (φ k)).flux α t - y₀ α (Real.toNNReal (Λ_lim α t))| < δ := by
        intro T α δ hδ
        let R : ℝ≥0 := Real.toNNReal (sys.rateBound * (T : ℝ)) + 1
        have hΛ_bdd : ∀ (k : ℕ) (t : ℝ≥0), t ≤ T →
            Real.toNNReal (ambientCumulIntensity sys (PdmpAmbientPath.ofTraj (ωseq (φ k))) α t) ≤
              R := fun k t ht ↦ by
          refine (Real.toNNReal_mono ?_).trans (le_add_right le_rfl)
          have hsub := ambientCumulIntensity_sub_le sys (PdmpAmbientPath.ofTraj (ωseq (φ k))) α
            (zero_le (a := t))
          rw [ambientCumulIntensity_zero, sub_zero, NNReal.coe_zero, sub_zero] at hsub
          exact hsub.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
            sys.rateBound_pos.le)
        have hΛ_lim_nn : ∀ t : ℝ≥0, 0 ≤ Λ_lim α t := fun t ↦
          ge_of_tendsto (hΛ_tendsto α t)
            (Eventually.of_forall fun k ↦ ambientCumulIntensity_nonneg sys _ α t)
        have hΛ_lim_bdd : ∀ t ≤ T, Real.toNNReal (Λ_lim α t) ≤ R := fun t ht ↦ by
          refine (Real.toNNReal_mono ?_).trans (le_add_right le_rfl)
          refine le_of_tendsto (hΛ_tendsto α t) (Eventually.of_forall fun k ↦ ?_)
          have hsub := ambientCumulIntensity_sub_le sys (PdmpAmbientPath.ofTraj (ωseq (φ k))) α
            (zero_le (a := t))
          rw [ambientCumulIntensity_zero, sub_zero, NNReal.coe_zero, sub_zero] at hsub
          exact hsub.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
            sys.rateBound_pos.le)
        have hy_comp : Tendsto (fun k ↦ Ψ (PdmpAmbientPath.ofTraj (ωseq (φ k))) α) atTop
            (𝓝 (y₀ α)) :=
          (continuous_apply α).continuousAt.tendsto.comp hy'_lim
        have hy_unif := tendsto_uniform_of_tendsto_skorokhod_continuous (hy₀_cont α) hy_comp
          R (half_pos hδ)
        have huc : UniformContinuousOn (fun r : ℝ≥0 ↦ y₀ α r) (Set.Icc 0 R) :=
          isCompact_Icc.uniformContinuousOn_of_continuous (hy₀_cont α).continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨η, hη, hη_unif⟩ := huc (δ / 2) (half_pos hδ)
        have hcum_ev := hΛ_unif T α η hη
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hy_unif.and hcum_ev)
        refine ⟨K₀, fun k hk t ht ↦ ?_⟩
        obtain ⟨hky, hkcum⟩ := hK₀ k hk
        let r_k : ℝ≥0 := Real.toNNReal
          (ambientCumulIntensity sys (PdmpAmbientPath.ofTraj (ωseq (φ k))) α t)
        let r_lim : ℝ≥0 := Real.toNNReal (Λ_lim α t)
        have hflux_eq : (ωseq (φ k)).flux α t =
            Ψ (PdmpAmbientPath.ofTraj (ωseq (φ k))) α r_k := by
          dsimp only [Ψ]
          rw [ambientTimeRescaleMap_apply,
            Real.coe_toNNReal _ (ambientCumulIntensity_nonneg _ _ _ _),
            ambientInvCumulIntensity_cumulIntensity_of_pos sys hε hpos _ α t,
            PdmpAmbientPath.ofTraj_flux]
        have hdist_r : dist r_k r_lim < η := by
          rw [NNReal.dist_eq]
          have hnn1 := ambientCumulIntensity_nonneg sys (PdmpAmbientPath.ofTraj (ωseq (φ k))) α t
          have hnn2 := hΛ_lim_nn t
          dsimp only [r_k, r_lim]
          rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2]
          exact hkcum t ht
        have h1 : |Ψ (PdmpAmbientPath.ofTraj (ωseq (φ k))) α r_k - y₀ α r_k| < δ / 2 :=
          hky r_k (hΛ_bdd k t ht)
        have h2 : |y₀ α r_k - y₀ α r_lim| < δ / 2 := by
          simpa [Real.dist_eq] using hη_unif r_k ⟨zero_le (a := r_k), hΛ_bdd k t ht⟩
            r_lim ⟨zero_le (a := r_lim), hΛ_lim_bdd t ht⟩ hdist_r
        rw [hflux_eq]
        linarith [abs_sub_le (Ψ (PdmpAmbientPath.ofTraj (ωseq (φ k))) α r_k) (y₀ α r_k)
          (y₀ α r_lim)]
      have hΛ_nonneg : ∀ α t, 0 ≤ Λ_lim α t := fun α t ↦
        ge_of_tendsto (hΛ_tendsto α t)
          (Eventually.of_forall fun k ↦ ambientCumulIntensity_nonneg sys _ α t)
      have hΛ_mono : ∀ α, Monotone (Λ_lim α) := fun α s t hst ↦
        le_of_tendsto_of_tendsto (hΛ_tendsto α s) (hΛ_tendsto α t)
          (Eventually.of_forall fun k ↦ ambientCumulIntensity_mono sys _ α hst)
      have hΛ_zero : ∀ α, Λ_lim α 0 = 0 := fun α ↦ by
        have hlim := hΛ_tendsto α 0
        have h0 : (fun k ↦ ambientCumulIntensity sys (PdmpAmbientPath.ofTraj (ωseq (φ k))) α 0) =
            fun _ ↦ 0 := funext fun k ↦ ambientCumulIntensity_zero sys _ α
        rw [h0] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      have hΛ_cont : ∀ α, Continuous (Λ_lim α) := fun α ↦ by
        rw [Metric.continuous_iff]
        intro t₀ δ hδ
        refine ⟨δ / sys.rateBound, div_pos hδ sys.rateBound_pos, fun t ht ↦ ?_⟩
        rw [Real.dist_eq]
        rw [NNReal.dist_eq] at ht
        calc |Λ_lim α t - Λ_lim α t₀| ≤ sys.rateBound * |(t : ℝ) - (t₀ : ℝ)| := hΛ_lip α t t₀
          _ < sys.rateBound * (δ / sys.rateBound) := mul_lt_mul_of_pos_left ht sys.rateBound_pos
          _ = δ := mul_div_cancel₀ _ sys.rateBound_pos.ne'
      let z_lim : Fin M → MonotoneCadlagHalfLine := fun α ↦
        ⟨⟨fun t ↦ y₀ α (Real.toNNReal (Λ_lim α t)),
          ((hy₀_cont α).comp (continuous_real_toNNReal.comp (hΛ_cont α))).isCadlag⟩,
          by simp [hΛ_zero α, (y₀ α).map_zero],
          fun s t hst ↦ (y₀ α).monotone (Real.toNNReal_mono (hΛ_mono α hst))⟩
      let x_fun : ℝ≥0 → Fin d → ℝ := fun t j ↦
        sys.initConc j + ∑ α : Fin M, z_lim α t * sys.stoich α j
      have hx_cont : Continuous x_fun := by
        refine continuous_pi fun j ↦ continuous_const.add ?_
        change Continuous fun t ↦
          ∑ α ∈ (Finset.univ : Finset (Fin M)), y₀ α (Real.toNNReal (Λ_lim α t)) * sys.stoich α j
        refine Finset.induction_on (Finset.univ : Finset (Fin M)) continuous_const
          fun α s ha ih ↦ ?_
        simp_rw [Finset.sum_insert ha]
        exact (((hy₀_cont α).comp (continuous_real_toNNReal.comp (hΛ_cont α))).mul
          continuous_const).add ih
      let x_lim : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ) := ⟨x_fun, hx_cont.isCadlag⟩
      have hx0_lim : Tendsto (fun k ↦ initConcSeq (N' k)) atTop (𝓝 sys.initConc) :=
        hConcLim.comp hN'_top
      have hu0_lim : Tendsto (fun k ↦ initSlowSeq (N' k)) atTop (𝓝 sys.initSlow) :=
        hSlowLim.comp hN'_top
      have hx_unif : ∀ (T : ℝ≥0), ∀ δ > 0,
          ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ≤ T, ‖(ωseq (φ k)).conc t - x_lim t‖ < δ := by
        intro T δ hδ
        let Cξ : ℝ := stoichNormConst sys + 1
        have hCξ : 0 < Cξ := by linarith [stoichNormConst_nonneg sys]
        let η : ℝ := δ / (2 * Cξ)
        have hη : 0 < η := div_pos hδ (by positivity)
        have hev_init : ∀ᶠ k in atTop, ‖initConcSeq (N' k) - sys.initConc‖ < δ / 2 :=
          (Metric.tendsto_nhds.mp hx0_lim (δ / 2) (half_pos hδ)).mono fun k hk ↦ by
            rwa [← dist_eq_norm]
        have hev_flux : ∀ᶠ k in atTop, ∀ α : Fin M, ∀ t ≤ T,
            |(ωseq (φ k)).flux α t - z_lim α t| < η := by
          rw [eventually_all]
          intro α
          obtain ⟨Kα, hKα⟩ := hflux_unif T α η hη
          exact eventually_atTop.mpr ⟨Kα, hKα⟩
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hev_init.and hev_flux)
        refine ⟨K₀, fun k hk t ht ↦ ?_⟩
        obtain ⟨hk_init, hk_flux⟩ := hK₀ k hk
        rw [pi_norm_lt_iff hδ]
        intro j
        rw [Pi.sub_apply, Real.norm_eq_abs, (ωseq (φ k)).conc_eq t j]
        change |(initConcSeq (N' k) j + ∑ α : Fin M, (ωseq (φ k)).flux α t * sys.stoich α j) -
          (sys.initConc j + ∑ α : Fin M, z_lim α t * sys.stoich α j)| < δ
        have hdiff : (initConcSeq (N' k) j +
              ∑ α : Fin M, (ωseq (φ k)).flux α t * sys.stoich α j) -
            (sys.initConc j + ∑ α : Fin M, z_lim α t * sys.stoich α j) =
            (initConcSeq (N' k) j - sys.initConc j) +
              ∑ α : Fin M, ((ωseq (φ k)).flux α t - z_lim α t) * sys.stoich α j := by
          calc _ = (initConcSeq (N' k) j - sys.initConc j) +
                  (∑ α : Fin M, (ωseq (φ k)).flux α t * sys.stoich α j -
                    ∑ α : Fin M, z_lim α t * sys.stoich α j) := by ring
            _ = _ := by
                rw [← Finset.sum_sub_distrib]
                congr 1; exact Finset.sum_congr rfl fun α _ ↦ (sub_mul _ _ _).symm
        rw [hdiff]
        have h1 : |initConcSeq (N' k) j - sys.initConc j| < δ / 2 := by
          have hle := norm_le_pi_norm (initConcSeq (N' k) - sys.initConc) j
          rw [Real.norm_eq_abs] at hle
          exact hle.trans_lt hk_init
        have h2 : |∑ α : Fin M, ((ωseq (φ k)).flux α t - z_lim α t) * sys.stoich α j| < δ / 2 := by
          calc _ ≤ ∑ α : Fin M, |((ωseq (φ k)).flux α t - z_lim α t) * sys.stoich α j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ α : Fin M, |(ωseq (φ k)).flux α t - z_lim α t| * |sys.stoich α j| :=
                Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
            _ ≤ ∑ α : Fin M, η * ‖sys.stoich α‖ := by
                refine Finset.sum_le_sum fun α _ ↦ ?_
                have hle : |sys.stoich α j| ≤ ‖sys.stoich α‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys.stoich α) j
                exact mul_le_mul (hk_flux α t ht).le hle (abs_nonneg _) hη.le
            _ = stoichNormConst sys * η := by
                rw [stoichNormConst_def, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            _ < Cξ * η := mul_lt_mul_of_pos_right (by linarith) hη
            _ = δ / 2 := by dsimp only [η]; field_simp [hCξ.ne']
        exact ((abs_add_le _ _).trans_lt (add_lt_add h1 h2)).trans_eq (add_halves δ)
      have hu_cauchy : ∀ (T : ℝ≥0), ∀ δ > 0,
          ∃ K₀ : ℕ, ∀ k₁ ≥ K₀, ∀ k₂ ≥ K₀, ∀ t ≤ T,
            ‖(ωseq (φ k₁)).slow t - (ωseq (φ k₂)).slow t‖ < δ := by
        intro T δ hδ
        let E : ℝ := Real.exp (sys.lipschitzConst * (T : ℝ))
        have hE : 0 < E := Real.exp_pos _
        let Cξ : ℝ := stoichNormConst sys + 1
        have hCξ : 0 < Cξ := by linarith [stoichNormConst_nonneg sys]
        let η : ℝ := δ / (4 * E * Cξ)
        have hη : 0 < η := div_pos hδ (by positivity)
        obtain ⟨Ic, hIc⟩ := Metric.cauchySeq_iff.mp hx0_lim.cauchySeq (δ / (4 * E)) (by positivity)
        obtain ⟨Is, hIs⟩ := Metric.cauchySeq_iff.mp hu0_lim.cauchySeq (δ / (4 * E)) (by positivity)
        have hev : ∀ᶠ k in atTop, ∀ α : Fin M, ∀ t ≤ T,
            |(ωseq (φ k)).flux α t - z_lim α t| < η / 2 := by
          rw [eventually_all]
          intro α
          obtain ⟨Kα, hKα⟩ := hflux_unif T α (η / 2) (half_pos hη)
          exact eventually_atTop.mpr ⟨Kα, hKα⟩
        obtain ⟨If, hIf⟩ := eventually_atTop.mp hev
        refine ⟨max (max Ic Is) If, fun k₁ hk₁ k₂ hk₂ t ht ↦ ?_⟩
        have hk₁c : Ic ≤ k₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hk₁)
        have hk₂c : Ic ≤ k₂ := (le_max_left _ _).trans ((le_max_left _ _).trans hk₂)
        have hk₁s : Is ≤ k₁ := (le_max_right _ _).trans ((le_max_left _ _).trans hk₁)
        have hk₂s : Is ≤ k₂ := (le_max_right _ _).trans ((le_max_left _ _).trans hk₂)
        have hk₁f : If ≤ k₁ := (le_max_right _ _).trans hk₁
        have hk₂f : If ≤ k₂ := (le_max_right _ _).trans hk₂
        have hflux12 : ∀ α (r : ℝ≥0), (r : ℝ) ≤ (T : ℝ) →
            |(ωseq (φ k₁)).flux α r - (ωseq (φ k₂)).flux α r| ≤ η := fun α r hr ↦ by
          have hr' : r ≤ T := NNReal.coe_le_coe.mp hr
          have h1 := hIf k₁ hk₁f α r hr'
          have h2 := hIf k₂ hk₂f α r hr'
          linarith [abs_sub_le ((ωseq (φ k₁)).flux α r) (z_lim α r) ((ωseq (φ k₂)).flux α r),
            abs_sub_comm (z_lim α r) ((ωseq (φ k₂)).flux α r)]
        have hgr := pdmpTrajectory_slow_gronwall_bound_cross (sys₁ := sysSeq (N' k₁))
          (sys₂ := sysSeq (N' k₂)) rfl rfl (ωseq (φ k₁)) (ωseq (φ k₂)) hη.le hflux12
          (NNReal.coe_le_coe.mpr ht)
        have hstoich_eq : stoichNormConst (sysSeq (N' k₁)) = stoichNormConst sys := by
          simp [stoichNormConst_def, sysSeq]
        simp only [sysSeq, PdmpSystem.withInit_initSlow, PdmpSystem.withInit_initConc,
          PdmpSystem.withInit_lipschitzConst] at hgr
        rw [hstoich_eq] at hgr
        have hinit_c : ‖initConcSeq (N' k₁) - initConcSeq (N' k₂)‖ < δ / (4 * E) := by
          rw [← dist_eq_norm]; exact hIc k₁ hk₁c k₂ hk₂c
        have hinit_s : ‖initSlowSeq (N' k₁) - initSlowSeq (N' k₂)‖ < δ / (4 * E) := by
          rw [← dist_eq_norm]; exact hIs k₁ hk₁s k₂ hk₂s
        have hle := gronwallBound_cross_le_exp
          (norm_nonneg (initSlowSeq (N' k₁) - initSlowSeq (N' k₂)))
          sys.lipschitzConst_nonneg
          (add_nonneg (norm_nonneg (initConcSeq (N' k₁) - initConcSeq (N' k₂)))
            (mul_nonneg (stoichNormConst_nonneg sys) hη.le))
          (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr ht)
        have hstoich_lt : stoichNormConst sys * η < δ / (4 * E) := by
          calc stoichNormConst sys * η < Cξ * η := mul_lt_mul_of_pos_right (by linarith) hη
            _ = δ / (4 * E) := by dsimp only [η]; field_simp [hE.ne', hCξ.ne']
        have hsum_lt : ‖initSlowSeq (N' k₁) - initSlowSeq (N' k₂)‖ +
            (‖initConcSeq (N' k₁) - initConcSeq (N' k₂)‖ + stoichNormConst sys * η) < δ / E := by
          have h34 : 3 * (δ / (4 * E)) < δ / E := by
            have hpos_q : 0 < δ / (4 * E) := by positivity
            linarith [show δ / E = 4 * (δ / (4 * E)) by ring]
          linarith
        have hmul_lt : (‖initSlowSeq (N' k₁) - initSlowSeq (N' k₂)‖ +
            (‖initConcSeq (N' k₁) - initConcSeq (N' k₂)‖ + stoichNormConst sys * η)) * E < δ := by
          calc _ < (δ / E) * E := mul_lt_mul_of_pos_right hsum_lt hE
            _ = δ := div_mul_cancel₀ δ hE.ne'
        exact hgr.trans_lt (hle.trans_lt hmul_lt)
      have hu_pt_lim : ∀ t : ℝ≥0, ∃ v : Fin m → ℝ,
          Tendsto (fun k ↦ (ωseq (φ k)).slow t) atTop (𝓝 v) := fun t ↦ by
        refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
        obtain ⟨K₀, hK₀⟩ := hu_cauchy t δ hδ
        exact ⟨K₀, fun k₁ hk₁ k₂ hk₂ ↦ by rw [dist_eq_norm]; exact hK₀ k₁ hk₁ k₂ hk₂ t le_rfl⟩
      choose u_fun hu_lim using hu_pt_lim
      have hu_unif : ∀ (T : ℝ≥0), ∀ δ > 0,
          ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ≤ T, ‖(ωseq (φ k)).slow t - u_fun t‖ < δ := by
        intro T δ hδ
        obtain ⟨K₀, hK₀⟩ := hu_cauchy T (δ / 2) (half_pos hδ)
        refine ⟨K₀, fun k hk t ht ↦ ?_⟩
        have hle : ‖(ωseq (φ k)).slow t - u_fun t‖ ≤ δ / 2 := by
          have htend : Tendsto (fun j ↦ ‖(ωseq (φ k)).slow t - (ωseq (φ j)).slow t‖) atTop
              (𝓝 ‖(ωseq (φ k)).slow t - u_fun t‖) :=
            (tendsto_const_nhds.sub (hu_lim t)).norm
          exact le_of_tendsto htend (eventually_atTop.mpr ⟨K₀, fun j hj ↦ (hK₀ k hk j hj t ht).le⟩)
        linarith
      have hu_cont : Continuous u_fun := by
        rw [Metric.continuous_iff]
        intro t₀ δ hδ
        obtain ⟨K₀, hK₀⟩ := hu_unif (t₀ + 1) (δ / 3) (by positivity)
        obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp (ωseq (φ K₀)).slow.continuous t₀ (δ / 3)
          (by positivity)
        refine ⟨min r 1, lt_min hr zero_lt_one, fun t ht ↦ ?_⟩
        have ht1 : t ≤ t₀ + 1 := NNReal.coe_le_coe.mp (by
          rw [NNReal.dist_eq] at ht; rw [NNReal.coe_add, NNReal.coe_one]
          linarith [(abs_lt.mp (ht.trans_le (min_le_right r 1))).2])
        have ht01 : t₀ ≤ t₀ + 1 := le_add_right le_rfl
        have h1 : dist (u_fun t) ((ωseq (φ K₀)).slow t) < δ / 3 := by
          rw [dist_comm, dist_eq_norm]; exact hK₀ K₀ le_rfl t ht1
        have h2 : dist ((ωseq (φ K₀)).slow t) ((ωseq (φ K₀)).slow t₀) < δ / 3 :=
          hball t (ht.trans_le (min_le_left r 1))
        have h3 : dist ((ωseq (φ K₀)).slow t₀) (u_fun t₀) < δ / 3 := by
          rw [dist_eq_norm]; exact hK₀ K₀ le_rfl t₀ ht01
        linarith [dist_triangle (u_fun t) ((ωseq (φ K₀)).slow t) (u_fun t₀),
          dist_triangle ((ωseq (φ K₀)).slow t) ((ωseq (φ K₀)).slow t₀) (u_fun t₀)]
      let p_lim : PdmpAmbientPath M d m := ⟨z_lim, x_lim, ⟨u_fun, hu_cont⟩⟩
      have hp_lim : Tendsto (fun k ↦ PdmpAmbientPath.ofTraj (ωseq (φ k))) atTop (𝓝 p_lim) := by
        rw [PdmpAmbientPath.isInducing_toTuple.tendsto_nhds_iff]
        simp_rw [Function.comp_def, PdmpAmbientPath.toTuple_def, PdmpAmbientPath.ofTraj_flux,
          PdmpAmbientPath.ofTraj_conc, PdmpAmbientPath.ofTraj_slow]
        dsimp only [p_lim]
        refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun α ↦ ?_) (Tendsto.prodMk_nhds ?_ ?_)
        · rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff]
          refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T δ hδ ↦ ?_
          obtain ⟨K₀, hK₀⟩ := hflux_unif T α δ hδ
          exact eventually_atTop.mpr ⟨K₀, fun k hk t ht ↦ hK₀ k hk t ht⟩
        · refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T δ hδ ↦ ?_
          obtain ⟨K₀, hK₀⟩ := hx_unif T δ hδ
          exact eventually_atTop.mpr ⟨K₀, fun k hk t ht ↦ by rw [dist_eq_norm]; exact hK₀ k hk t ht⟩
        · rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
          intro K_cpt hK_cpt; rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
          rcases K_cpt.eq_empty_or_nonempty with rfl | _
          · simp
          · obtain ⟨T, hT⟩ := hK_cpt.bddAbove
            obtain ⟨K₀, hK₀⟩ := hu_unif T δ hδ
            exact eventually_atTop.mpr ⟨K₀, fun k hk t ht ↦ by
              rw [dist_comm, dist_eq_norm]; exact hK₀ k hk t (hT ht)⟩
      obtain ⟨ω_lim, hω_lim⟩ := isClosed_range_ofTraj_of_tendsto_init sys hConcNonneg hConcLim
        hSlowLim hN'_top hp_lim
      have hΨ_eq : ambientTimeRescaleMap sys hε hpos p_lim = y₀ :=
        tendsto_nhds_unique (hΨ_cont.continuousAt.tendsto.comp hp_lim) hy'_lim
      have hω_eq : ω_lim = ω₀ := by
        refine injective_timeRescaleMap sys hε hpos ?_
        rw [← ambientTimeRescaleMap_ofTraj_eq sys sys rfl hε hpos ω_lim, hω_lim, hΨ_eq, hy₀_eq]
      have hp_memO : ∀ᶠ k in atTop, PdmpAmbientPath.ofTraj (ωseq (φ k)) ∈ O := by
        rw [← hω_lim, hω_eq] at hp_lim
        exact hp_lim.eventually (hO.mem_nhds hp₀)
      obtain ⟨k, hk⟩ := hp_memO.exists
      exact hnotO (φ k) hk
    obtain ⟨W, N₀, hW_open, hy₀W, hW_sub⟩ := hopen_win
    have hmeas_le : ∀ N ≥ max 1 N₀, scaledPoissonLaw M N W ≤ P_N N O := by
      intro N hN
      have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
      have hNN₀ : N₀ ≤ N := (le_max_right 1 N₀).trans hN
      rw [← pdmpAmbientLaw_map_ambientTimeRescaleMap_eq sys initConcSeq hConcNonneg initSlowSeq
        hε hpos hN1]
      rw [Measure.map_apply hΨ_cont.measurable hW_open.measurableSet]
      have hsub : (Ψ ⁻¹' W) ∩ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)) ⊆ O :=
        fun p ⟨hpW, ω, hω⟩ ↦ hω ▸ hW_sub N hNN₀ ω (hω ▸ hpW)
      have hrange : P_N N (Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)))ᶜ = 0 := by
        dsimp only [P_N]
        rw [pdmpAmbientLaw_def, Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable
          (PdmpAmbientPath.isClosed_range_ofTraj (sysSeq N)).isOpen_compl.measurableSet]
        have hem : (PdmpAmbientPath.ofTraj (sys := sysSeq N)) ⁻¹'
            (Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)))ᶜ = ∅ := by
          ext ω; simp
        rw [hem, measure_empty]
      calc P_N N (Ψ ⁻¹' W)
          ≤ P_N N ((Ψ ⁻¹' W) ∩ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N))) +
              P_N N (Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)))ᶜ := by
            refine (measure_mono fun p hp ↦ ?_).trans (measure_union_le _ _)
            by_cases hmem : p ∈ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N))
            · exact Or.inl ⟨hp, hmem⟩
            · exact Or.inr hmem
        _ = P_N N ((Ψ ⁻¹' W) ∩ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N))) := by
            rw [hrange, add_zero]
        _ ≤ P_N N O := measure_mono hsub
    have hlb_W : -(poissonRate y₀ : EReal) ≤
        liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLaw M N W)) atTop := by
      have h1 := (hasLDP_scaledPoissonLaw M).lower_bound W hW_open
      have hle : (⨅ y ∈ W, poissonRate y) ≤ poissonRate y₀ := biInf_le poissonRate hy₀W
      exact (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle)).trans h1
    have hliminf_le : liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLaw M N W)) atTop ≤
        liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (P_N N O)) atTop :=
      liminf_le_liminf ((eventually_ge_atTop (max 1 N₀)).mono fun N hN ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le N hN))
          (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))
    simpa only [pdmpAmbientRate_ofTraj, ← hy₀_rate] using hlb_W.trans hliminf_le
  · refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    obtain ⟨K, hK, hKc⟩ := isExponentiallyTight_iff_forall_real.mp htight (-z)
    have hFK_cpt : IsCompact (F ∩ K) := hK.inter_left hF
    let R_lim : Set (PdmpAmbientPath M d m) :=
      Set.range (PdmpAmbientPath.ofTraj (sys := sys))
    let FK_lim : Set (PdmpAmbientPath M d m) := (F ∩ K) ∩ R_lim
    let Y_lim : Set (Fin M → MonotoneCadlagHalfLine) := Ψ '' FK_lim
    have hFK_lim_cpt : IsCompact FK_lim :=
      hFK_cpt.inter_right (PdmpAmbientPath.isClosed_range_ofTraj sys)
    have hY_lim_cpt : IsCompact Y_lim := hFK_lim_cpt.image hΨ_cont
    have hub_FK : limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (F ∩ K))) atTop ≤
        (z : EReal) := by
      rcases le_or_gt (0 : ℝ) z with hz0 | hz0
      · have hprob : ∀ N : ℕ, P_N N Set.univ = 1 := fun N ↦ by
          dsimp only [P_N]
          rw [pdmpAmbientLaw_def,
            Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable MeasurableSet.univ,
            Set.preimage_univ, pdmpLaw_def,
            Measure.map_apply (measurable_pdmpSamplePath _ N) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]
        have hle0 : ∀ N : ℕ,
            ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (F ∩ K)) ≤ (z : EReal) :=
          fun N ↦ by
          have hlog : ENNReal.log (P_N N (F ∩ K)) ≤ 0 := by
            rw [← ENNReal.log_one]
            exact ENNReal.log_monotone ((measure_mono (Set.subset_univ _)).trans_eq (hprob N))
          have hmul : ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (F ∩ K)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2) hlog
          exact hmul.trans (EReal.coe_nonneg.mpr hz0)
        exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hle0)
      · have hinf_eq : (⨅ y ∈ Y_lim, poissonRate y) = ⨅ p ∈ FK_lim, pdmpAmbientRate sys p := by
          refine le_antisymm ?_ ?_
          · refine le_iInf₂ fun p hp ↦ ?_
            obtain ⟨ω, rfl⟩ := hp.2
            have hle := biInf_le poissonRate (show Ψ (PdmpAmbientPath.ofTraj ω) ∈ Y_lim from
              ⟨PdmpAmbientPath.ofTraj ω, hp, rfl⟩)
            rw [show Ψ (PdmpAmbientPath.ofTraj ω) = timeRescaleMap sys hε hpos ω from
              ambientTimeRescaleMap_ofTraj_eq sys sys rfl hε hpos ω,
              poissonRate_timeRescaleMap_eq_pdmpRate sys hε hpos ω] at hle
            rw [pdmpAmbientRate_ofTraj]
            exact hle
          · refine le_iInf₂ fun y ⟨p, hp, hy⟩ ↦ ?_
            subst hy
            obtain ⟨ω, rfl⟩ := hp.2
            have hle := biInf_le (pdmpAmbientRate sys) hp
            rw [pdmpAmbientRate_ofTraj,
              ← poissonRate_timeRescaleMap_eq_pdmpRate sys hε hpos ω,
              ← ambientTimeRescaleMap_ofTraj_eq sys sys rfl hε hpos ω] at hle
            exact hle
        have hinf_le_Y : (⨅ p ∈ F, pdmpAmbientRate sys p) ≤ ⨅ y ∈ Y_lim, poissonRate y := by
          rw [hinf_eq]
          exact le_iInf₂ fun p hp ↦ biInf_le (pdmpAmbientRate sys) hp.1.1
        have hz_Y : -((⨅ y ∈ Y_lim, poissonRate y : ℝ≥0∞) : EReal) < (z : EReal) :=
          (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le_Y)).trans_lt
            hz
        have hofReal_lt : ENNReal.ofReal (-z) < ⨅ y ∈ Y_lim, poissonRate y := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
            max_eq_left (by linarith : 0 ≤ -z), EReal.coe_neg]
          simpa using EReal.neg_lt_neg_iff.mpr hz_Y
        obtain ⟨b, hzb, hb_lt⟩ : ∃ b : ℝ≥0, -z < (b : ℝ) ∧
            (b : ℝ≥0∞) < ⨅ y ∈ Y_lim, poissonRate y := by
          rcases eq_top_or_lt_top (⨅ y ∈ Y_lim, poissonRate y) with htop | hlt
          · refine ⟨Real.toNNReal (-z + 1), ?_, htop ▸ ENNReal.coe_lt_top⟩
            rw [Real.coe_toNNReal _ (by linarith)]
            linarith
          · set J := (⨅ y ∈ Y_lim, poissonRate y).toNNReal
            have hJ_coe : (J : ℝ≥0∞) = ⨅ y ∈ Y_lim, poissonRate y := ENNReal.coe_toNNReal hlt.ne
            have hzbJ : -z < (J : ℝ) := by
              have h1 : ENNReal.ofReal (-z) < (J : ℝ≥0∞) := hJ_coe ▸ hofReal_lt
              have h2 : Real.toNNReal (-z) < J := by
                simpa [ENNReal.ofReal, ENNReal.coe_lt_coe] using h1
              have h3 : (Real.toNNReal (-z) : ℝ) < (J : ℝ) := NNReal.coe_lt_coe.mpr h2
              rwa [Real.coe_toNNReal _ (by linarith)] at h3
            refine ⟨Real.toNNReal ((-z + (J : ℝ)) / 2), ?_, ?_⟩
            · rw [Real.coe_toNNReal _ (by linarith)]
              linarith
            · rw [← hJ_coe, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
                Real.coe_toNNReal _ (by linarith)]
              linarith
        have := metrizableSpace_fin_monotone (M := M)
        let _ : MetricSpace (Fin M → MonotoneCadlagHalfLine) :=
          TopologicalSpace.metrizableSpaceMetric (Fin M → MonotoneCadlagHalfLine)
        let _ : MetricSpace (PdmpAmbientPath M d m) :=
          TopologicalSpace.metrizableSpaceMetric (PdmpAmbientPath M d m)
        let K_b : Set (Fin M → MonotoneCadlagHalfLine) := { y | poissonRate y ≤ (b : ℝ≥0∞) }
        have hKb_closed : IsClosed K_b :=
          (hasLDP_scaledPoissonLaw M).lowerSemicontinuous.isClosed_preimage (b : ℝ≥0∞)
        have hdisj : Disjoint Y_lim K_b := disjoint_left.mpr fun y hyY hyK ↦
          not_lt_of_ge ((biInf_le poissonRate hyY).trans hyK) hb_lt
        obtain ⟨δ, hδ_pos, hdisj_δ⟩ := hdisj.exists_cthickenings hY_lim_cpt hKb_closed
        let V : Set (Fin M → MonotoneCadlagHalfLine) := Metric.thickening δ Y_lim
        let F_V : Set (Fin M → MonotoneCadlagHalfLine) := Metric.cthickening δ Y_lim
        have hV_open : IsOpen V := Metric.isOpen_thickening
        have hYV : Y_lim ⊆ V := Metric.self_subset_thickening hδ_pos Y_lim
        have hVF : V ⊆ F_V := Metric.thickening_subset_cthickening δ Y_lim
        have hFV_closed : IsClosed F_V := Metric.isClosed_cthickening
        have hFV_disj : Disjoint F_V K_b := hdisj_δ.mono_right (Metric.self_subset_cthickening _)
        have hb_le_FV : (b : ℝ≥0∞) ≤ ⨅ y ∈ F_V, poissonRate y := by
          refine le_iInf₂ fun y hy ↦ ?_
          by_contra! hlt
          exact disjoint_left.mp hFV_disj hy hlt.le
        have hN₀ : ∃ N₀ : ℕ, ∀ N ≥ N₀,
            (F ∩ K) ∩ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)) ⊆ Ψ ⁻¹' V := by
          by_contra hbad
          push Not at hbad
          have hstep : ∀ k : ℕ, ∃ (N : ℕ) (p : PdmpAmbientPath M d m),
              k ≤ N ∧ p ∈ F ∩ K ∧ p ∈ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)) ∧
              p ∉ Ψ ⁻¹' V := fun k ↦ by
            obtain ⟨N, hkN, hnot⟩ := hbad k
            obtain ⟨p, ⟨hpFK, hpR⟩, hpV⟩ := Set.not_subset.mp hnot
            exact ⟨N, p, hkN, hpFK, hpR, hpV⟩
          choose Nseq pseq hNseq_ge hpseq_FK hpseq_R hpseq_notV using hstep
          have hNseq_top : Tendsto Nseq atTop atTop :=
            tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ hk.trans (hNseq_ge k)⟩
          choose ωseq hωseq using hpseq_R
          obtain ⟨p_lim, hp_lim_FK, φ, hφ_mono, hp_lim⟩ := hFK_cpt.isSeqCompact hpseq_FK
          have hN'_top : Tendsto (Nseq ∘ φ) atTop atTop := hNseq_top.comp hφ_mono.tendsto_atTop
          have hp_lim' : Tendsto (fun k ↦ PdmpAmbientPath.ofTraj (ωseq (φ k))) atTop (𝓝 p_lim) :=
            hp_lim.congr fun k ↦ (hωseq (φ k)).symm
          have hp_lim_R : p_lim ∈ R_lim :=
            isClosed_range_ofTraj_of_tendsto_init sys hConcNonneg hConcLim hSlowLim hN'_top hp_lim'
          have hp_lim_V : p_lim ∈ Ψ ⁻¹' V := hYV ⟨p_lim, ⟨hp_lim_FK, hp_lim_R⟩, rfl⟩
          have hev_V : ∀ᶠ k in atTop, pseq (φ k) ∈ Ψ ⁻¹' V :=
            hp_lim.eventually ((hV_open.preimage hΨ_cont).mem_nhds hp_lim_V)
          obtain ⟨k, hk⟩ := hev_V.exists
          exact hpseq_notV (φ k) hk
        obtain ⟨N₀, hN₀⟩ := hN₀
        have hmeas_le : ∀ N ≥ max 1 N₀, P_N N (F ∩ K) ≤ scaledPoissonLaw M N F_V := fun N hN ↦ by
          have hN1 : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_left 1 N₀).trans hN)
          have hNN₀ : N₀ ≤ N := (le_max_right 1 N₀).trans hN
          have hrange : P_N N (Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)))ᶜ = 0 := by
            dsimp only [P_N]
            rw [pdmpAmbientLaw_def, Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable
              (PdmpAmbientPath.isClosed_range_ofTraj (sysSeq N)).isOpen_compl.measurableSet]
            have hem : (PdmpAmbientPath.ofTraj (sys := sysSeq N)) ⁻¹'
                (Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)))ᶜ = ∅ := by
              ext ω; simp
            rw [hem, measure_empty]
          rw [← pdmpAmbientLaw_map_ambientTimeRescaleMap_eq sys initConcSeq hConcNonneg initSlowSeq
            hε hpos hN1, Measure.map_apply hΨ_cont.measurable hFV_closed.measurableSet]
          calc P_N N (F ∩ K)
              ≤ P_N N ((F ∩ K) ∩ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N))) +
                  P_N N (Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)))ᶜ := by
                refine (measure_mono fun p hp ↦ ?_).trans (measure_union_le _ _)
                by_cases hmem : p ∈ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N))
                · exact Or.inl ⟨hp, hmem⟩
                · exact Or.inr hmem
            _ = P_N N ((F ∩ K) ∩ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N))) := by
                rw [hrange, add_zero]
            _ ≤ P_N N (Ψ ⁻¹' F_V) := measure_mono ((hN₀ N hNN₀).trans (Set.preimage_mono hVF))
        have hlimsup_le : limsup (fun N : ℕ ↦
              ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (F ∩ K))) atTop ≤
            limsup (fun N : ℕ ↦
              ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (scaledPoissonLaw M N F_V))
              atTop :=
          limsup_le_limsup ((eventually_ge_atTop (max 1 N₀)).mono fun N hN ↦
            mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le N hN))
              (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))
        have hub_FV := (hasLDP_scaledPoissonLaw M).upper_bound F_V hFV_closed
        have hrate_le : -((⨅ y ∈ F_V, poissonRate y : ℝ≥0∞) : EReal) ≤ (z : EReal) := by
          have h1 : -((⨅ y ∈ F_V, poissonRate y : ℝ≥0∞) : EReal) ≤ -((b : ℝ≥0∞) : EReal) :=
            EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hb_le_FV)
          have h2 : -((b : ℝ≥0∞) : EReal) ≤ (z : EReal) := by
            rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, EReal.coe_le_coe_iff]
            linarith
          exact h1.trans h2
        exact (hlimsup_le.trans hub_FV).trans hrate_le
    have hub_Kc : limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N Kᶜ)) atTop ≤ (z : EReal) := by
      have : -((-z : ℝ) : EReal) = (z : EReal) := by simp [← EReal.coe_neg]
      exact this ▸ hKc.le
    have hsub : F ⊆ (F ∩ K) ∪ Kᶜ := fun p hp ↦ by
      by_cases hpK : p ∈ K
      · exact Or.inl ⟨hp, hpK⟩
      · exact Or.inr hpK
    have hle_add : ∀ N : ℕ, P_N N F ≤ P_N N (F ∩ K) + P_N N Kᶜ :=
      fun N ↦ (measure_mono hsub).trans (measure_union_le (F ∩ K) Kᶜ)
    exact ((limsup_le_limsup (Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle_add N))
        (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))).trans_eq
      (TauCeti.Probability.limsup_mul_log_add tendsto_invSpeedReal_nat_zero_amb _ _)).trans
      (max_le hub_FK hub_Kc)

end AmbientPositiveRateLDP

end Papers.arxiv_2406_12493
