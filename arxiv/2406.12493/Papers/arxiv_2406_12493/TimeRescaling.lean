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

public import Papers.arxiv_2406_12493.TrajectoryTopology

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cumulative Intensity, Time-Rescaling Map $\Psi$, and One-to-One Lemma

Formalization of Section 4 (Lemma 4.3, Eq. (125) and Eq. (131)) of Barbet,
MacLaurin, and Silverstein (`arXiv:2406.12493v1`):

1. **Cumulative reaction intensity and right-continuous inverse**:
   - $\Lambda_\alpha(\omega, t) = \int_0^t \lambda_\alpha(x(s), u(s))\,ds$ (`cumulIntensity`),
     monotonicity, Lipschitz upper bound, and positive-rate lower bound
     (`cumulIntensity_sub_ge_of_rate_ge`).
   - Right-continuous inverse $\Lambda^{-1}_\alpha(\omega, r) = \inf\{s \ge 0 \mid r \le
     \Lambda_\alpha(\omega, s)\}$ (`invCumulIntensity`) and exact left/right inverse identities
     (`cumulIntensity_invCumulIntensity`, `invCumulIntensity_cumulIntensity`).
   - Time-rescaled flux $w_\alpha(r) = z_\alpha(\Lambda^{-1}_\alpha(\omega, r))$
     (`timeRescaleFlux`) and positive-intensity locus $\mathcal{A}_\epsilon$
     (`positiveRateTrajectorySet`).
2. **`One to One Lemma`**:
   - Gronwall stability (`oneToOne_gronwall_bound`), Lipschitz injectivity
     (`oneToOne_injective_of_lipschitz`), full càdlàg injectivity on $\mathcal{A}_\epsilon$
     without Lipschitz assumptions (`oneToOne_injective_on_positiveRate`), and global injectivity
     (`oneToOne_injective_global`).

## Main declarations

- `cumulIntensity`, `cumulIntensity_le`, `cumulIntensity_sub_ge_of_rate_ge`,
  `invCumulIntensity`, `cumulIntensity_invCumulIntensity`, `invCumulIntensity_cumulIntensity`,
  `timeRescaleFlux`, `timeRescaleFlux_monotoneOn`, `timeRescaleFlux_cumulIntensity`,
  `positiveRateTrajectorySet`, `oneToOne_gronwall_bound`, `oneToOne_injective_of_lipschitz`,
  `oneToOne_injective_on_positiveRate`, `oneToOne_injective_global`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 4 (Lemma 4.3, Eq. (125) and Eq. (131)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators Interval

namespace Papers.arxiv_2406_12493

section TimeRescaling

variable {M d m : ℕ} (sys : PdmpSystem M d m)

/-- Cumulative reaction intensity $\Lambda_\alpha(\omega, t) =
\int_0^t \lambda_\alpha(x(s), u(s))\,ds$ for $\alpha \in \mathscr{R}$ and $t \ge 0$. -/
@[expose]
def cumulIntensity (ω : PdmpTrajectory sys) (α : Fin M) (t : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s))

/-- Definitional expansion of `cumulIntensity`. -/
theorem cumulIntensity_def (ω : PdmpTrajectory sys) (α : Fin M) (t : ℝ≥0) :
    cumulIntensity sys ω α t =
      ∫ s in (0 : ℝ)..(t : ℝ), sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s)) :=
  rfl

@[simp]
theorem cumulIntensity_zero (ω : PdmpTrajectory sys) (α : Fin M) :
    cumulIntensity sys ω α 0 = 0 := by
  simp [cumulIntensity]

/-- Interval integrability of reaction intensity $\lambda_\alpha(x(s), u(s))$ along any PDMP
trajectory. -/
lemma intervalIntegrable_rate_along (ω : PdmpTrajectory sys) (α : Fin M) (a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s)))
      volume a b := by
  have hmeas : StronglyMeasurable
      (fun s : ℝ ↦ sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s))) := by
    have hconc_m : StronglyMeasurable ω.conc :=
      ProbabilityTheory.stronglyMeasurable_of_isRightContinuous ω.conc.isRightContinuous
    have hslow_m : StronglyMeasurable ω.slow := ω.slow.continuous.stronglyMeasurable
    exact (continuous_rate_prod sys α).comp_stronglyMeasurable
      ((hconc_m.comp_measurable continuous_real_toNNReal.measurable).prodMk
        (hslow_m.comp_measurable continuous_real_toNNReal.measurable))
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ sys.rateBound)
    intervalIntegrable_const hmeas.aestronglyMeasurable (Eventually.of_forall fun _ ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sys.rate_nonneg α _ _)]
  exact sys.rate_le α _ _

/-- Nonnegativity $\Lambda_\alpha(\omega, t) \ge 0$. -/
theorem cumulIntensity_nonneg (ω : PdmpTrajectory sys) (α : Fin M) (t : ℝ≥0) :
    0 ≤ cumulIntensity sys ω α t :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun _ _ ↦ sys.rate_nonneg α _ _

/-- Increment upper bound $\Lambda_\alpha(\omega, t_2) - \Lambda_\alpha(\omega, t_1) \le
K (t_2 - t_1)$ for $t_1 \le t_2$. -/
theorem cumulIntensity_sub_le (ω : PdmpTrajectory sys) (α : Fin M) {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) :
    cumulIntensity sys ω α t₂ - cumulIntensity sys ω α t₁ ≤
      sys.rateBound * ((t₂ : ℝ) - (t₁ : ℝ)) := by
  rw [cumulIntensity, cumulIntensity,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rate_along sys ω α 0 (t₁ : ℝ))
      (intervalIntegrable_rate_along sys ω α (t₁ : ℝ) (t₂ : ℝ)),
    add_sub_cancel_left]
  have hle : ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
      sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s)) ≤
      ∫ _ in (t₁ : ℝ)..(t₂ : ℝ), sys.rateBound :=
    intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr h)
      (intervalIntegrable_rate_along sys ω α (t₁ : ℝ) (t₂ : ℝ))
      intervalIntegrable_const fun _ _ ↦ sys.rate_le α _ _
  simpa [smul_eq_mul, mul_comm] using hle

/-- Global upper bound $\Lambda_\alpha(\omega, t) \le K t$. -/
theorem cumulIntensity_le (ω : PdmpTrajectory sys) (α : Fin M) (t : ℝ≥0) :
    cumulIntensity sys ω α t ≤ sys.rateBound * (t : ℝ) := by
  have h := cumulIntensity_sub_le sys ω α (OrderBot.bot_le t)
  simpa using h

/-- Monotonicity of $\Lambda_\alpha(\omega, \cdot)$ on $[0, \infty)$. -/
theorem cumulIntensity_mono (ω : PdmpTrajectory sys) (α : Fin M) :
    Monotone (cumulIntensity sys ω α) := by
  intro t₁ t₂ h
  rw [cumulIntensity, cumulIntensity,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rate_along sys ω α 0 (t₁ : ℝ))
      (intervalIntegrable_rate_along sys ω α (t₁ : ℝ) (t₂ : ℝ))]
  have hnn : 0 ≤ ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
      sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s)) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr h) fun _ _ ↦ sys.rate_nonneg α _ _
  linarith

/-- Continuity of $s \mapsto \Lambda_\alpha(\omega, \mathrm{toNNReal}(s))$ on $\mathbb{R}$. -/
theorem continuous_cumulIntensity_toNNReal (ω : PdmpTrajectory sys) (α : Fin M) :
    Continuous fun s : ℝ ↦ cumulIntensity sys ω α (Real.toNNReal s) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε / sys.rateBound, div_pos hε sys.rateBound_pos, fun r hr ↦ ?_⟩
  rw [Real.dist_eq] at hr ⊢
  wlog hsr : s ≤ r generalizing s r
  · rw [abs_sub_comm] at hr ⊢
    exact this r s hr (le_of_not_ge hsr)
  have hnn : Real.toNNReal s ≤ Real.toNNReal r := Real.toNNReal_mono hsr
  have hdiff_nonneg : 0 ≤ cumulIntensity sys ω α (Real.toNNReal r) -
      cumulIntensity sys ω α (Real.toNNReal s) :=
    sub_nonneg.mpr (cumulIntensity_mono sys ω α hnn)
  rw [abs_of_nonneg hdiff_nonneg]
  have hsub := cumulIntensity_sub_le sys ω α hnn
  have hdiff_nnreal : (Real.toNNReal r : ℝ) - (Real.toNNReal s : ℝ) ≤ r - s := by
    rcases le_total r 0 with hr0 | hr0
    · have hs0 : s ≤ 0 := hsr.trans hr0
      simp [Real.toNNReal_of_nonpos hr0, Real.toNNReal_of_nonpos hs0]
      linarith
    · rw [Real.coe_toNNReal r hr0]
      linarith [Real.le_coe_toNNReal s]
  calc cumulIntensity sys ω α (Real.toNNReal r) - cumulIntensity sys ω α (Real.toNNReal s)
      ≤ sys.rateBound * ((Real.toNNReal r : ℝ) - (Real.toNNReal s : ℝ)) := hsub
    _ ≤ sys.rateBound * (r - s) := mul_le_mul_of_nonneg_left hdiff_nnreal sys.rateBound_pos.le
    _ < sys.rateBound * (ε / sys.rateBound) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hsr)] at hr
        exact mul_lt_mul_of_pos_left hr sys.rateBound_pos
    _ = ε := mul_div_cancel₀ _ sys.rateBound_pos.ne'

/-- Increment lower bound $\Lambda_\alpha(\omega, t_2) - \Lambda_\alpha(\omega, t_1) \ge
\epsilon (t_2 - t_1)$ whenever $\lambda_\alpha \ge \epsilon$ on $[0, T]$. -/
theorem cumulIntensity_sub_ge_of_rate_ge (ω : PdmpTrajectory sys) (α : Fin M) {T eps : ℝ}
    (hrate : ∀ s : ℝ≥0, (s : ℝ) ≤ T → eps ≤ sys.rate α (ω.conc s) (ω.slow s))
    {t₁ t₂ : ℝ≥0} (h12 : t₁ ≤ t₂) (h2T : (t₂ : ℝ) ≤ T) :
    eps * ((t₂ : ℝ) - (t₁ : ℝ)) ≤ cumulIntensity sys ω α t₂ - cumulIntensity sys ω α t₁ := by
  rw [cumulIntensity, cumulIntensity,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rate_along sys ω α 0 (t₁ : ℝ))
      (intervalIntegrable_rate_along sys ω α (t₁ : ℝ) (t₂ : ℝ)),
    add_sub_cancel_left]
  have hge : ∫ _ in (t₁ : ℝ)..(t₂ : ℝ), eps ≤
      ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
        sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s)) := by
    refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr h12)
      intervalIntegrable_const (intervalIntegrable_rate_along sys ω α (t₁ : ℝ) (t₂ : ℝ))
      fun s hs ↦ ?_
    refine hrate (Real.toNNReal s) ?_
    rw [Real.coe_toNNReal s ((NNReal.coe_nonneg t₁).trans hs.1)]
    exact hs.2.trans h2T
  simpa [smul_eq_mul, mul_comm] using hge

/-- Right-continuous inverse time change $\Lambda^{-1}_\alpha(\omega, r) =
\inf \{ s \ge 0 \mid r \le \Lambda_\alpha(\omega, s) \}$. -/
@[expose]
def invCumulIntensity (ω : PdmpTrajectory sys) (α : Fin M) (r : ℝ) : ℝ≥0 :=
  Real.toNNReal (sInf { s : ℝ | 0 ≤ s ∧ r ≤ cumulIntensity sys ω α (Real.toNNReal s) })

/-- Exact left-inverse identity $\Lambda_\alpha(\omega, \Lambda^{-1}_\alpha(\omega, r)) = r$ for
$0 \le r \le \Lambda_\alpha(\omega, T)$. -/
theorem cumulIntensity_invCumulIntensity (ω : PdmpTrajectory sys) (α : Fin M) {T r : ℝ}
    (hr0 : 0 ≤ r) (hrT : r ≤ cumulIntensity sys ω α (Real.toNNReal T)) :
    cumulIntensity sys ω α (invCumulIntensity sys ω α r) = r := by
  let S : Set ℝ := { s : ℝ | 0 ≤ s ∧ r ≤ cumulIntensity sys ω α (Real.toNNReal s) }
  have hS_ne : S.Nonempty := by
    refine ⟨max T 0, le_max_right T 0, ?_⟩
    rcases le_total T 0 with hT | hT
    · rw [max_eq_right hT]
      simpa [Real.toNNReal_of_nonpos hT] using hrT
    · rw [max_eq_left hT]
      exact hrT
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_le continuous_const (continuous_cumulIntensity_toNNReal sys ω α))
  have hs0_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hge : r ≤ cumulIntensity sys ω α (invCumulIntensity sys ω α r) := by
    simpa [invCumulIntensity, S] using hs0_mem.2
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  have hs0_pos : 0 < sInf S := by
    by_contra h0
    push Not at h0
    have heq0 : sInf S = 0 := le_antisymm h0 hs0_mem.1
    rw [invCumulIntensity, heq0, Real.toNNReal_zero, cumulIntensity_zero] at hlt
    linarith
  have hcont : ContinuousAt (fun s : ℝ ↦ cumulIntensity sys ω α (Real.toNNReal s)) (sInf S) :=
    (continuous_cumulIntensity_toNNReal sys ω α).continuousAt
  have hev : ∀ᶠ s in 𝓝 (sInf S), r < cumulIntensity sys ω α (Real.toNNReal s) := by
    refine hcont.eventually (Ioi_mem_nhds ?_)
    simpa [invCumulIntensity] using hlt
  obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let s' : ℝ := max 0 (sInf S - δ / 2)
  have hs'_lt : s' < sInf S := max_lt hs0_pos (by linarith)
  have hs'_mem : s' ∈ S := by
    refine ⟨le_max_left _ _, (hball ?_).le⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'_lt.le)]
    have h1 : sInf S - δ / 2 ≤ s' := le_max_right _ _
    linarith
  exact not_lt_of_ge (csInf_le hS_bdd hs'_mem) hs'_lt

/-- Exact right-inverse identity $\Lambda^{-1}_\alpha(\omega, \Lambda_\alpha(\omega, t)) = t$ for
$t \in [0, T]$ when $\lambda_\alpha \ge \epsilon > 0$ on $[0, T]$. -/
theorem invCumulIntensity_cumulIntensity (ω : PdmpTrajectory sys) (α : Fin M) {T eps : ℝ}
    (heps : 0 < eps)
    (hrate : ∀ s : ℝ≥0, (s : ℝ) ≤ T → eps ≤ sys.rate α (ω.conc s) (ω.slow s))
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    invCumulIntensity sys ω α (cumulIntensity sys ω α t) = t := by
  have ht_le : t ≤ Real.toNNReal T := by
    have hT0 : 0 ≤ T := (NNReal.coe_nonneg t).trans ht
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal T hT0]
    exact ht
  have hleft := cumulIntensity_invCumulIntensity sys ω α
    (cumulIntensity_nonneg sys ω α t)
    (cumulIntensity_mono sys ω α ht_le)
  let u : ℝ≥0 := invCumulIntensity sys ω α (cumulIntensity sys ω α t)
  have hu_le_T : (u : ℝ) ≤ T := by
    have hmem : (t : ℝ) ∈ { s : ℝ | 0 ≤ s ∧ cumulIntensity sys ω α t ≤
        cumulIntensity sys ω α (Real.toNNReal s) } :=
      ⟨NNReal.coe_nonneg t, by rw [Real.toNNReal_coe]⟩
    have hle : sInf { s : ℝ | 0 ≤ s ∧ cumulIntensity sys ω α t ≤
        cumulIntensity sys ω α (Real.toNNReal s) } ≤ (t : ℝ) :=
      csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem
    have hu_le_t : u ≤ t := Real.toNNReal_le_iff_le_coe.mpr hle
    exact (NNReal.coe_le_coe.mpr hu_le_t).trans ht
  rcases lt_trichotomy u t with hlt | heq | hgt
  · have hpos := cumulIntensity_sub_ge_of_rate_ge sys ω α hrate hlt.le ht
    have hdiff : (0 : ℝ) < (t : ℝ) - (u : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    have hprod : 0 < eps * ((t : ℝ) - (u : ℝ)) := mul_pos heps hdiff
    linarith [show cumulIntensity sys ω α u = cumulIntensity sys ω α t from hleft]
  · exact heq
  · have hpos := cumulIntensity_sub_ge_of_rate_ge sys ω α hrate hgt.le hu_le_T
    have hdiff : (0 : ℝ) < (u : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hgt)
    have hprod : 0 < eps * ((u : ℝ) - (t : ℝ)) := mul_pos heps hdiff
    linarith [show cumulIntensity sys ω α u = cumulIntensity sys ω α t from hleft]

/-- Time-rescaled reaction flux path $w_\alpha(r) = z_\alpha(\Lambda^{-1}_\alpha(\omega, r))$
defining the time-rescaling map $\Psi$ of Section 4. -/
@[expose]
def timeRescaleFlux (ω : PdmpTrajectory sys) (α : Fin M) (r : ℝ) : ℝ :=
  ω.flux α (invCumulIntensity sys ω α r)

/-- Definitional expansion of `timeRescaleFlux`. -/
theorem timeRescaleFlux_def (ω : PdmpTrajectory sys) (α : Fin M) (r : ℝ) :
    timeRescaleFlux sys ω α r = ω.flux α (invCumulIntensity sys ω α r) := rfl

/-- Monotonicity of `timeRescaleFlux sys ω α` on $[0, \Lambda_\alpha(\omega, T)]$. -/
theorem timeRescaleFlux_monotoneOn (ω : PdmpTrajectory sys) (α : Fin M) (T : ℝ≥0) :
    MonotoneOn (timeRescaleFlux sys ω α) (Set.Icc 0 (cumulIntensity sys ω α T)) := by
  intro r₁ hr₁ r₂ hr₂ hr12
  refine (ω.flux α).monotone' (Real.toNNReal_mono ?_)
  have hS₂_ne : { s : ℝ | 0 ≤ s ∧ r₂ ≤ cumulIntensity sys ω α (Real.toNNReal s) }.Nonempty :=
    ⟨(T : ℝ), NNReal.coe_nonneg T, by simpa [Real.toNNReal_coe] using hr₂.2⟩
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hS₂_ne fun s hs ↦ ?_
  exact ⟨hs.1, hr12.trans hs.2⟩

/-- Evaluation of `timeRescaleFlux` along $\Lambda_\alpha(\omega, t)$ recovers $z_\alpha(t)$
on the positive-intensity locus. -/
theorem timeRescaleFlux_cumulIntensity (ω : PdmpTrajectory sys) (α : Fin M) {T eps : ℝ}
    (heps : 0 < eps)
    (hrate : ∀ s : ℝ≥0, (s : ℝ) ≤ T → eps ≤ sys.rate α (ω.conc s) (ω.slow s))
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    timeRescaleFlux sys ω α (cumulIntensity sys ω α t) = ω.flux α t := by
  rw [timeRescaleFlux, invCumulIntensity_cumulIntensity sys ω α heps hrate ht]

/-- Positive-intensity trajectory locus $\mathcal{A}_\epsilon = \{ \omega \in \Upsilon \mid
\forall \alpha, \forall s \in [0, T], \epsilon \le \lambda_\alpha(x(s), u(s)) \}$ of
Eq. (125) (`Large-Deviations-Calcium-Channels-Final--3.tex:991`). -/
@[expose]
def positiveRateTrajectorySet (T eps : ℝ) : Set (PdmpTrajectory sys) :=
  { ω : PdmpTrajectory sys | ∀ (α : Fin M) (s : ℝ≥0),
      (s : ℝ) ≤ T → eps ≤ sys.rate α (ω.conc s) (ω.slow s) }

private lemma hasDerivWithinAt_cumulIntensity_toNNReal (ω : PdmpTrajectory sys) (α : Fin M)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun s : ℝ ↦ cumulIntensity sys ω α (Real.toNNReal s))
      (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r))) (Set.Ici r) r := by
  let rn : ℝ≥0 := ⟨r, hr⟩
  have hrn_eq : Real.toNNReal r = rn := Real.toNNReal_of_nonneg hr
  have hrc : ContinuousWithinAt
      (fun s : ℝ ↦ sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s)))
      (Set.Ioi r) r := by
    have hconc_rc : ContinuousWithinAt (fun s : ℝ ↦ ω.conc (Real.toNNReal s))
        (Set.Ici r) r := by
      have h1 : ContinuousWithinAt ω.conc (Set.Ici rn) (Real.toNNReal r) := by
        rw [hrn_eq]
        exact continuousWithinAt_Ioi_iff_Ici.mp (ω.conc.isRightContinuous rn)
      have h2 : ContinuousWithinAt Real.toNNReal (Set.Ici r) r :=
        continuous_real_toNNReal.continuousWithinAt
      have hmaps : Set.MapsTo Real.toNNReal (Set.Ici r) (Set.Ici rn) := fun s hs ↦ by
        rw [Set.mem_Ici, ← NNReal.coe_le_coe, Real.coe_toNNReal s (hr.trans hs)]
        exact hs
      exact h1.comp h2 hmaps
    have hslow_rc : ContinuousWithinAt (fun s : ℝ ↦ ω.slow (Real.toNNReal s))
        (Set.Ici r) r :=
      (ω.slow.continuous.comp continuous_real_toNNReal).continuousWithinAt
    have hprod := (continuous_rate_prod sys α).continuousAt.comp_continuousWithinAt
      (hconc_rc.prodMk hslow_rc)
    exact hprod.mono (Ioi_subset_Ici le_rfl)
  have hint := intervalIntegrable_rate_along sys ω α 0 r
  have hmeas : StronglyMeasurableAtFilter
      (fun s : ℝ ↦ sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s)))
      (𝓝[>] r) := by
    have hsm : StronglyMeasurable
        (fun s : ℝ ↦ sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s))) :=
      (continuous_rate_prod sys α).comp_stronglyMeasurable
        (((ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
          ω.conc.isRightContinuous).comp_measurable continuous_real_toNNReal.measurable).prodMk
          (ω.slow.continuous.stronglyMeasurable.comp_measurable
            continuous_real_toNNReal.measurable))
    exact hsm.stronglyMeasurableAtFilter
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici r) hint hmeas hrc
  refine hd.congr_of_eventuallyEq_of_mem ?_ (show r ∈ Set.Ici r from le_rfl)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 ≤ s := hr.trans hs
  simp [cumulIntensity, Real.coe_toNNReal s hs0]

private lemma hasDerivWithinAt_pi_of_coord' {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} {s : Set ℝ} {x : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun r ↦ f r i) (f' i) s x) :
    HasDerivWithinAt f f' s x := by
  have := Fintype.ofFinite ι
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hpi : HasFDerivWithinAt (fun r i ↦ f r i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) s x :=
    hasFDerivWithinAt_pi.mpr fun i ↦ (h i).hasFDerivWithinAt
  convert hpi using 1
  ext y
  simp

/-- **Gronwall stability for the time-rescaling map $\Psi$ (Lemma 4.3 proof,
Eq. (131))**: if two trajectories $\omega_1, \omega_2 \in \Upsilon$ have
time-rescaled fluxes $w_1, w_2$ with $w_{1,\alpha}$ $L_w$-Lipschitz on $[0, K T]$ and
$\sup_{\alpha, r \in [0, K T]} |w_{1,\alpha}(r) - w_{2,\alpha}(r)| \le \delta_w$, then both
$\|u_1(t) - u_2(t)\|$ and $\sum_\alpha |\Lambda_{1,\alpha}(t) - \Lambda_{2,\alpha}(t)|$ are
bounded by `gronwallBound` linearly in $\delta_w$. -/
theorem oneToOne_gronwall_bound (ω₁ ω₂ : PdmpTrajectory sys) {T Lw δw : ℝ}
    (hLw : 0 ≤ Lw) (hδw : 0 ≤ δw)
    {w₁ w₂ : Fin M → ℝ → ℝ}
    (hw₁_eq : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T → ω₁.flux α s = w₁ α (cumulIntensity sys ω₁ α s))
    (hw₂_eq : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T → ω₂.flux α s = w₂ α (cumulIntensity sys ω₂ α s))
    (hw₁_lip : ∀ α r₁ r₂, 0 ≤ r₁ → r₁ ≤ sys.rateBound * T → 0 ≤ r₂ → r₂ ≤ sys.rateBound * T →
      |w₁ α r₁ - w₁ α r₂| ≤ Lw * |r₁ - r₂|)
    (hw_dist : ∀ α r, 0 ≤ r → r ≤ sys.rateBound * T → |w₁ α r - w₂ α r| ≤ δw)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    let K_gron : ℝ := sys.lipschitzConst * (1 + (M : ℝ)) * (1 + stoichNormConst sys * Lw)
    let eps_gron : ℝ := sys.lipschitzConst * (1 + (M : ℝ)) * (stoichNormConst sys * δw)
    ‖(ω₁.slow t - ω₂.slow t, fun α ↦ cumulIntensity sys ω₁ α t - cumulIntensity sys ω₂ α t)‖ ≤
      gronwallBound 0 K_gron eps_gron (t : ℝ) := by
  intro K_gron eps_gron
  have hL : 0 ≤ sys.lipschitzConst := sys.lipschitzConst_nonneg
  have hCξ : 0 ≤ stoichNormConst sys := stoichNormConst_nonneg sys
  let W : ℝ → (Fin m → ℝ) × (Fin M → ℝ) := fun r ↦
    (ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r),
      fun α ↦ cumulIntensity sys ω₁ α (Real.toNNReal r) -
        cumulIntensity sys ω₂ α (Real.toNNReal r))
  let W' : ℝ → (Fin m → ℝ) × (Fin M → ℝ) := fun r ↦
    (sys.drift (ω₁.slow (Real.toNNReal r)) (ω₁.conc (Real.toNNReal r)) -
        sys.drift (ω₂.slow (Real.toNNReal r)) (ω₂.conc (Real.toNNReal r)),
      fun α ↦ sys.rate α (ω₁.conc (Real.toNNReal r)) (ω₁.slow (Real.toNNReal r)) -
        sys.rate α (ω₂.conc (Real.toNNReal r)) (ω₂.slow (Real.toNNReal r)))
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := by
    refine Continuous.continuousOn ?_
    refine ((ω₁.slow.continuous.comp continuous_real_toNNReal).sub
      (ω₂.slow.continuous.comp continuous_real_toNNReal)).prodMk ?_
    refine continuous_pi fun α ↦ ?_
    exact (continuous_cumulIntensity_toNNReal sys ω₁ α).sub
      (continuous_cumulIntensity_toNNReal sys ω₂ α)
  have hW_deriv : ∀ r ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt W (W' r) (Set.Ici r) r := by
    intro r hr
    let rn : ℝ≥0 := ⟨r, hr.1⟩
    have hrn_eq : Real.toNNReal r = rn := Real.toNNReal_of_nonneg hr.1
    have hu_sub : HasDerivWithinAt
        (fun s : ℝ ↦ ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s))
        (sys.drift (ω₁.slow (Real.toNNReal r)) (ω₁.conc (Real.toNNReal r)) -
          sys.drift (ω₂.slow (Real.toNNReal r)) (ω₂.conc (Real.toNNReal r)))
        (Set.Ici r) r := by
      refine hasDerivWithinAt_pi_of_coord' fun j ↦ ?_
      have h1 := pdmpTrajectory_hasDerivWithinAt_slow_coord sys ω₁ rn j
      have h2 := pdmpTrajectory_hasDerivWithinAt_slow_coord sys ω₂ rn j
      have hsub : HasDerivWithinAt
          (fun u : ℝ ↦ ω₁.slow (Real.toNNReal u) j - ω₂.slow (Real.toNNReal u) j)
          (sys.drift (ω₁.slow rn) (ω₁.conc rn) j - sys.drift (ω₂.slow rn) (ω₂.conc rn) j)
          (Set.Ici (rn : ℝ)) (rn : ℝ) := h1.sub h2
      have hr_coe : (rn : ℝ) = r := rfl
      rw [hr_coe] at hsub
      simpa [hrn_eq] using hsub
    have hcum_sub : HasDerivWithinAt
        (fun s : ℝ ↦ fun α : Fin M ↦ cumulIntensity sys ω₁ α (Real.toNNReal s) -
          cumulIntensity sys ω₂ α (Real.toNNReal s))
        (fun α : Fin M ↦ sys.rate α (ω₁.conc (Real.toNNReal r)) (ω₁.slow (Real.toNNReal r)) -
          sys.rate α (ω₂.conc (Real.toNNReal r)) (ω₂.slow (Real.toNNReal r)))
        (Set.Ici r) r := by
      refine hasDerivWithinAt_pi_of_coord' fun α ↦ ?_
      exact (hasDerivWithinAt_cumulIntensity_toNNReal sys ω₁ α hr.1).sub
        (hasDerivWithinAt_cumulIntensity_toNNReal sys ω₂ α hr.1)
    exact hu_sub.prodMk hcum_sub
  have hW0 : ‖W 0‖ ≤ 0 := by
    have h0 : W 0 = 0 := by
      ext j
      · simp only [W, Prod.fst_zero, Pi.sub_apply, Pi.zero_apply, Real.toNNReal_zero]
        have h1 := ω₁.slow_eq 0 j
        have h2 := ω₂.slow_eq 0 j
        simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h1 h2
        linarith
      · simp [W]
    simp [h0]
  have hW_bound : ∀ r ∈ Set.Ico (0 : ℝ) T, ‖W' r‖ ≤ K_gron * ‖W r‖ + eps_gron := by
    intro r hr
    let rn : ℝ≥0 := ⟨r, hr.1⟩
    have hrn_eq : Real.toNNReal r = rn := Real.toNNReal_of_nonneg hr.1
    have hrn_le : (rn : ℝ) ≤ T := hr.2.le
    have hflux_r : ∀ α, |ω₁.flux α rn - ω₂.flux α rn| ≤ Lw * ‖W r‖ + δw := by
      intro α
      rw [hw₁_eq α rn hrn_le, hw₂_eq α rn hrn_le]
      let l₁ := cumulIntensity sys ω₁ α rn
      let l₂ := cumulIntensity sys ω₂ α rn
      have hl₁_0 : 0 ≤ l₁ := cumulIntensity_nonneg sys ω₁ α rn
      have hl₂_0 : 0 ≤ l₂ := cumulIntensity_nonneg sys ω₂ α rn
      have hl₁_T : l₁ ≤ sys.rateBound * T :=
        (cumulIntensity_le sys ω₁ α rn).trans
          (mul_le_mul_of_nonneg_left hrn_le sys.rateBound_pos.le)
      have hl₂_T : l₂ ≤ sys.rateBound * T :=
        (cumulIntensity_le sys ω₂ α rn).trans
          (mul_le_mul_of_nonneg_left hrn_le sys.rateBound_pos.le)
      have hldiff : |l₁ - l₂| ≤ ‖W r‖ := by
        have hcomp : |(W r).2 α| ≤ ‖(W r).2‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (W r).2 α
        have hval : (W r).2 α = l₁ - l₂ := by simp [W, hrn_eq, l₁, l₂]
        rw [← hval]
        exact hcomp.trans (le_max_right _ _)
      calc |w₁ α l₁ - w₂ α l₂|
          ≤ |w₁ α l₁ - w₁ α l₂| + |w₁ α l₂ - w₂ α l₂| := abs_sub_le _ _ _
        _ ≤ Lw * |l₁ - l₂| + δw :=
            add_le_add (hw₁_lip α l₁ l₂ hl₁_0 hl₁_T hl₂_0 hl₂_T) (hw_dist α l₂ hl₂_0 hl₂_T)
        _ ≤ Lw * ‖W r‖ + δw :=
            add_le_add (mul_le_mul_of_nonneg_left hldiff hLw) le_rfl
    have hconc_r : ‖ω₁.conc (Real.toNNReal r) - ω₂.conc (Real.toNNReal r)‖ ≤
        stoichNormConst sys * (Lw * ‖W r‖ + δw) := by
      rw [hrn_eq]
      exact pdmpTrajectory_conc_pointwise_bound sys ω₁ ω₂ (by positivity) rn hflux_r
    have hu_r : ‖ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r)‖ ≤ ‖W r‖ :=
      le_max_left ‖(W r).1‖ ‖(W r).2‖
    have hsum_ux : ‖ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r)‖ +
        ‖ω₁.conc (Real.toNNReal r) - ω₂.conc (Real.toNNReal r)‖ ≤
        (1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw := by
      linarith [show stoichNormConst sys * (Lw * ‖W r‖ + δw) =
        stoichNormConst sys * Lw * ‖W r‖ + stoichNormConst sys * δw by ring]
    have h1 : ‖(W' r).1‖ ≤ sys.lipschitzConst *
        ((1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw) :=
      (sys.drift_lipschitz _ _ _ _).trans
        (mul_le_mul_of_nonneg_left hsum_ux hL)
    have h2 : ‖(W' r).2‖ ≤ (M : ℝ) * (sys.lipschitzConst *
        ((1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro α
      rw [Real.norm_eq_abs]
      have hα := (sys.rate_lipschitz α _ _ _ _).trans
        (mul_le_mul_of_nonneg_left hsum_ux hL)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Fin.pos α)
      calc |(W' r).2 α|
          ≤ 1 * (sys.lipschitzConst *
              ((1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw)) := by linarith
        _ ≤ (M : ℝ) * (sys.lipschitzConst *
              ((1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw)) :=
            mul_le_mul_of_nonneg_right hM1 (by positivity)
    rw [Prod.norm_def]
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hterm : 0 ≤ sys.lipschitzConst *
        ((1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw) := by positivity
    refine max_le ?_ ?_
    · calc ‖(W' r).1‖
          ≤ (1 + (M : ℝ)) * (sys.lipschitzConst *
              ((1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw)) := by
            nlinarith
        _ = K_gron * ‖W r‖ + eps_gron := by dsimp only [K_gron, eps_gron]; ring
    · calc ‖(W' r).2‖
          ≤ (1 + (M : ℝ)) * (sys.lipschitzConst *
              ((1 + stoichNormConst sys * Lw) * ‖W r‖ + stoichNormConst sys * δw)) := by
            nlinarith
        _ = K_gron * ‖W r‖ + eps_gron := by dsimp only [K_gron, eps_gron]; ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hW_cont hW_deriv hW0 hW_bound
    (t : ℝ) ⟨NNReal.coe_nonneg t, ht⟩
  simpa [W, Real.toNNReal_coe] using hgron

/-- **Lipschitz case of `One to One Lemma`**: if two trajectories
$\omega_1, \omega_2 \in \mathcal{A}_\epsilon$ ($\epsilon > 0$) on $[0, T]$ have identical
time-rescaled fluxes `timeRescaleFlux sys ω₁ = timeRescaleFlux sys ω₂` and `timeRescaleFlux sys ω₁`
is Lipschitz on $[0, K T]$, then $\omega_1$ and $\omega_2$ coincide on $[0, T]$. -/
theorem oneToOne_injective_of_lipschitz (ω₁ ω₂ : PdmpTrajectory sys) {T eps Lw : ℝ}
    (heps : 0 < eps) (hLw : 0 ≤ Lw)
    (hω₁ : ω₁ ∈ positiveRateTrajectorySet sys T eps)
    (hω₂ : ω₂ ∈ positiveRateTrajectorySet sys T eps)
    (hw_eq : ∀ α r, 0 ≤ r → r ≤ sys.rateBound * T →
      timeRescaleFlux sys ω₁ α r = timeRescaleFlux sys ω₂ α r)
    (hw₁_lip : ∀ α r₁ r₂, 0 ≤ r₁ → r₁ ≤ sys.rateBound * T → 0 ≤ r₂ → r₂ ≤ sys.rateBound * T →
      |timeRescaleFlux sys ω₁ α r₁ - timeRescaleFlux sys ω₁ α r₂| ≤ Lw * |r₁ - r₂|) :
    ∀ (t : ℝ≥0), (t : ℝ) ≤ T →
      (∀ α, ω₁.flux α t = ω₂.flux α t) ∧ ω₁.conc t = ω₂.conc t ∧ ω₁.slow t = ω₂.slow t := by
  have hw₁_rep : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T →
      ω₁.flux α s = timeRescaleFlux sys ω₁ α (cumulIntensity sys ω₁ α s) := fun α s hs ↦
    (timeRescaleFlux_cumulIntensity sys ω₁ α heps (hω₁ α) hs).symm
  have hw₂_rep : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T →
      ω₂.flux α s = timeRescaleFlux sys ω₂ α (cumulIntensity sys ω₂ α s) := fun α s hs ↦
    (timeRescaleFlux_cumulIntensity sys ω₂ α heps (hω₂ α) hs).symm
  intro t ht
  have hgron := oneToOne_gronwall_bound sys ω₁ ω₂ (T := T) (Lw := Lw) (δw := 0)
    hLw le_rfl hw₁_rep hw₂_rep hw₁_lip
    (fun α r hr0 hrT ↦ by simp [hw_eq α r hr0 hrT]) ht
  simp only [mul_zero, gronwallBound_ε0_δ0, norm_le_zero_iff] at hgron
  have hslow_eq : ω₁.slow t = ω₂.slow t := sub_eq_zero.mp (congrArg Prod.fst hgron)
  have hcum_eq : ∀ α, cumulIntensity sys ω₁ α t = cumulIntensity sys ω₂ α t := fun α ↦
    sub_eq_zero.mp (congrFun (congrArg Prod.snd hgron) α)
  have hflux_eq : ∀ α, ω₁.flux α t = ω₂.flux α t := fun α ↦ by
    rw [hw₁_rep α t ht, hw₂_rep α t ht, hcum_eq α]
    refine hw_eq α _ (cumulIntensity_nonneg sys ω₂ α t) ?_
    exact (cumulIntensity_le sys ω₂ α t).trans
      (mul_le_mul_of_nonneg_left ht sys.rateBound_pos.le)
  have hconc_eq : ω₁.conc t = ω₂.conc t := by
    ext i
    rw [ω₁.conc_eq t i, ω₂.conc_eq t i]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ by rw [hflux_eq α]
  exact ⟨hflux_eq, hconc_eq, hslow_eq⟩

private lemma exists_right_modulus_flux (ω : PdmpTrajectory sys) (t₀ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (α : Fin M) (s : ℝ≥0),
      t₀ ≤ s → (s : ℝ) < (t₀ : ℝ) + δ → |ω.flux α s - ω.flux α t₀| ≤ η := by
  by_cases hM : M = 0
  · subst hM
    exact ⟨1, zero_lt_one, fun α ↦ Fin.elim0 α⟩
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hα : ∀ α : Fin M, ∃ δ > 0, ∀ s : ℝ≥0,
        t₀ ≤ s → (s : ℝ) < (t₀ : ℝ) + δ → |ω.flux α s - ω.flux α t₀| ≤ η := by
      intro α
      have hrc : ContinuousWithinAt (ω.flux α).toSkorokhod (Set.Ici t₀) t₀ :=
        continuousWithinAt_Ioi_iff_Ici.mp ((ω.flux α).toSkorokhod.isRightContinuous t₀)
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrc η hη
      refine ⟨δ, hδ, fun s hts hs_lt ↦ (hball hts ?_).le⟩
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
      linarith
    choose δα hδα_pos hδα using hα
    let δ : ℝ := Finset.univ.inf' ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩ δα
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun α _ ↦ hδα_pos α
    refine ⟨δ, hδ_pos, fun α s hts hs_lt ↦ ?_⟩
    have hle : δ ≤ δα α := Finset.inf'_le δα (Finset.mem_univ α)
    exact hδα α s hts (by linarith)

private lemma intervalIntegrable_flux_shift (ω : PdmpTrajectory sys) (α : Fin M)
    (c a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ω.flux α (Real.toNNReal (s + c))) volume a b := by
  have hsm : StronglyMeasurable (fun s : ℝ ↦ ω.flux α (Real.toNNReal (s + c))) :=
    (ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
      (ω.flux α).toSkorokhod.isRightContinuous).comp_measurable
      (continuous_real_toNNReal.comp (continuous_add_const c)).measurable
  let B : ℝ := ω.flux α (Real.toNNReal (max a b + |c| + 1)) + 1
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ B)
    intervalIntegrable_const hsm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_)
  have hs_le : s ≤ max a b := (Set.mem_Icc.mp (Set.uIoc_subset_uIcc hs)).2
  have hnn : 0 ≤ ω.flux α (Real.toNNReal (s + c)) := by
    change 0 ≤ (ω.flux α).toSkorokhod (Real.toNNReal (s + c))
    simpa [(ω.flux α).map_zero'] using
      (ω.flux α).monotone' (OrderBot.bot_le (Real.toNNReal (s + c)))
  have hle : ω.flux α (Real.toNNReal (s + c)) ≤ ω.flux α (Real.toNNReal (max a b + |c| + 1)) :=
    (ω.flux α).monotone' (Real.toNNReal_mono (by linarith [le_abs_self c, neg_le_abs c]))
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  dsimp only [B]; linarith

private lemma intervalIntegrable_flux_sub_abs (ω₁ ω₂ : PdmpTrajectory sys) (α : Fin M)
    (a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)|)
      volume a b := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ ω₁.flux α (Real.toNNReal s)) volume a b := by
    simpa using intervalIntegrable_flux_shift sys ω₁ α 0 a b
  have h2 : IntervalIntegrable (fun s : ℝ ↦ ω₂.flux α (Real.toNNReal s)) volume a b := by
    simpa using intervalIntegrable_flux_shift sys ω₂ α 0 a b
  simpa [Real.norm_eq_abs] using (h1.sub h2).norm

private lemma intervalIntegrable_conc_sub_norm (ω₁ ω₂ : PdmpTrajectory sys) (a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖)
      volume a b := by
  have h1 : StronglyMeasurable (fun s : ℝ ↦ ω₁.conc (Real.toNNReal s)) :=
    (ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
      ω₁.conc.isRightContinuous).comp_measurable continuous_real_toNNReal.measurable
  have h2 : StronglyMeasurable (fun s : ℝ ↦ ω₂.conc (Real.toNNReal s)) :=
    (ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
      ω₂.conc.isRightContinuous).comp_measurable continuous_real_toNNReal.measurable
  have hsm : StronglyMeasurable
      (fun s : ℝ ↦ ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖) :=
    (h1.sub h2).norm
  let T_max : ℝ≥0 := Real.toNNReal (max a b + 1)
  let B : ℝ := stoichNormConst sys *
    (∑ α : Fin M, (ω₁.flux α T_max + ω₂.flux α T_max)) + 1
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ B)
    intervalIntegrable_const hsm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_)
  have hs_le : s ≤ max a b := (Set.mem_Icc.mp (Set.uIoc_subset_uIcc hs)).2
  have hs_T : Real.toNNReal s ≤ T_max := Real.toNNReal_mono (by linarith)
  have hflux_nn : ∀ (ω : PdmpTrajectory sys) (α : Fin M) (u : ℝ≥0), 0 ≤ ω.flux α u := by
    intro ω α u
    change 0 ≤ (ω.flux α).toSkorokhod u
    simpa [(ω.flux α).map_zero'] using (ω.flux α).monotone' (OrderBot.bot_le u)
  have hpt := pdmpTrajectory_conc_pointwise_bound sys ω₁ ω₂
    (δ := ∑ α : Fin M, (ω₁.flux α T_max + ω₂.flux α T_max))
    (Finset.sum_nonneg fun α _ ↦ add_nonneg (hflux_nn ω₁ α T_max) (hflux_nn ω₂ α T_max))
    (Real.toNNReal s) fun α ↦ by
      have h1_nn := hflux_nn ω₁ α (Real.toNNReal s)
      have h2_nn := hflux_nn ω₂ α (Real.toNNReal s)
      have h1_le : ω₁.flux α (Real.toNNReal s) ≤ ω₁.flux α T_max :=
        (ω₁.flux α).monotone' hs_T
      have h2_le : ω₂.flux α (Real.toNNReal s) ≤ ω₂.flux α T_max :=
        (ω₂.flux α).monotone' hs_T
      have habs : |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| ≤
          ω₁.flux α T_max + ω₂.flux α T_max := by
        rw [abs_le]; constructor <;> linarith
      exact habs.trans (Finset.single_le_sum (fun β _ ↦
        add_nonneg (hflux_nn ω₁ β T_max) (hflux_nn ω₂ β T_max)) (Finset.mem_univ α))
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  dsimp only [B]; linarith

/-- **`One to One Lemma` (Lemma 4.3, general càdlàg version)**: for any two
trajectories $\omega_1, \omega_2 \in \mathcal{A}_\epsilon$ ($\epsilon > 0$) on $[0, T]$ whose
time-rescaled fluxes `timeRescaleFlux sys ω₁` and `timeRescaleFlux sys ω₂` agree on $[0, K T]$,
$\omega_1$ and $\omega_2$ coincide on $[0, T]$ (with no Lipschitz assumption on the fluxes). -/
theorem oneToOne_injective_on_positiveRate (ω₁ ω₂ : PdmpTrajectory sys) {T eps : ℝ}
    (heps : 0 < eps)
    (hω₁ : ω₁ ∈ positiveRateTrajectorySet sys T eps)
    (hω₂ : ω₂ ∈ positiveRateTrajectorySet sys T eps)
    (hw_eq : ∀ α r, 0 ≤ r → r ≤ sys.rateBound * T →
      timeRescaleFlux sys ω₁ α r = timeRescaleFlux sys ω₂ α r) :
    ∀ (t : ℝ≥0), (t : ℝ) ≤ T →
      (∀ α, ω₁.flux α t = ω₂.flux α t) ∧ ω₁.conc t = ω₂.conc t ∧ ω₁.slow t = ω₂.slow t := by
  have hw₁_rep : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T →
      ω₁.flux α s = timeRescaleFlux sys ω₁ α (cumulIntensity sys ω₁ α s) := fun α s hs ↦
    (timeRescaleFlux_cumulIntensity sys ω₁ α heps (hω₁ α) hs).symm
  have hw₂_rep : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T →
      ω₂.flux α s = timeRescaleFlux sys ω₂ α (cumulIntensity sys ω₂ α s) := fun α s hs ↦
    (timeRescaleFlux_cumulIntensity sys ω₂ α heps (hω₂ α) hs).symm
  let Δ : ℝ → ℝ := fun r ↦
    ‖ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r)‖ +
      ∑ α : Fin M,
        |cumulIntensity sys ω₁ α (Real.toNNReal r) - cumulIntensity sys ω₂ α (Real.toNNReal r)|
  have hΔ_nn : ∀ r : ℝ, 0 ≤ Δ r := fun r ↦
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hΔ_cont : Continuous Δ := by
    have hsum_cont : Continuous (fun r : ℝ ↦
        ∑ α : Fin M,
          |cumulIntensity sys ω₁ α (Real.toNNReal r) -
            cumulIntensity sys ω₂ α (Real.toNNReal r)|) := by
      classical
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have heq : (fun r : ℝ ↦ ∑ α ∈ insert a s,
            |cumulIntensity sys ω₁ α (Real.toNNReal r) -
              cumulIntensity sys ω₂ α (Real.toNNReal r)|) =
            fun r : ℝ ↦
              |cumulIntensity sys ω₁ a (Real.toNNReal r) -
                cumulIntensity sys ω₂ a (Real.toNNReal r)| +
              ∑ α ∈ s,
                |cumulIntensity sys ω₁ α (Real.toNNReal r) -
                  cumulIntensity sys ω₂ α (Real.toNNReal r)| := by
          ext r; exact Finset.sum_insert ha
        rw [heq]
        exact (((continuous_cumulIntensity_toNNReal sys ω₁ a).sub
          (continuous_cumulIntensity_toNNReal sys ω₂ a)).abs).add ih
    exact ((ω₁.slow.continuous.comp continuous_real_toNNReal).sub
      (ω₂.slow.continuous.comp continuous_real_toNNReal)).norm.add hsum_cont
  have hΔ_zero : Δ 0 = 0 := by
    simp only [Δ, Real.toNNReal_zero, cumulIntensity_zero, sub_self, abs_zero,
      Finset.sum_const_zero, add_zero, norm_eq_zero]
    ext j
    simp only [Pi.sub_apply, Pi.zero_apply]
    have h1 := ω₁.slow_eq 0 j
    have h2 := ω₂.slow_eq 0 j
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h1 h2
    linarith
  have h_all : ∀ r : ℝ, 0 ≤ r → r ≤ T → Δ r = 0 := by
    by_contra! hex
    obtain ⟨s₀, hs₀_0, hs₀_T, hs₀_ne⟩ := hex
    have hs₀_pos : 0 < Δ s₀ := lt_of_le_of_ne (hΔ_nn s₀) hs₀_ne.symm
    let S : Set ℝ := { r : ℝ | 0 ≤ r ∧ r ≤ T ∧ 0 < Δ r }
    have hS_ne : S.Nonempty := ⟨s₀, hs₀_0, hs₀_T, hs₀_pos⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    let tStar : ℝ := sInf S
    have htStar_0 : 0 ≤ tStar := le_csInf hS_ne fun _ h ↦ h.1
    have htStar_le_s₀ : tStar ≤ s₀ := csInf_le hS_bdd ⟨hs₀_0, hs₀_T, hs₀_pos⟩
    have htStar_T : tStar ≤ T := htStar_le_s₀.trans hs₀_T
    have hΔ_before : ∀ r : ℝ, 0 ≤ r → r < tStar → Δ r = 0 := by
      intro r hr0 hr_lt
      by_contra hr_ne
      have hr_pos : 0 < Δ r := lt_of_le_of_ne (hΔ_nn r) (Ne.symm hr_ne)
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hr0, hr_lt.le.trans htStar_T, hr_pos⟩) hr_lt
    have hΔ_tStar : Δ tStar = 0 := by
      rcases eq_or_lt_of_le htStar_0 with ht0 | ht_pos
      · rw [← ht0, hΔ_zero]
      · let seq : ℕ → ℝ := fun n ↦ tStar * (1 - 1 / ((n : ℝ) + 2))
        have hseq_lim : Tendsto seq atTop (𝓝 tStar) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub hinv
          simpa [seq] using hsub.const_mul tStar
        have hΔ_seq : (fun n : ℕ ↦ Δ (seq n)) = fun _ ↦ 0 := by
          ext n
          have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
          have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one hn_pos]; linarith
          refine hΔ_before (seq n) (mul_nonneg htStar_0 (by linarith)) ?_
          dsimp only [seq]
          nlinarith
        have hlim := (hΔ_cont.tendsto tStar).comp hseq_lim
        rw [Function.comp_def, hΔ_seq] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
    have htStar_lt_s₀ : tStar < s₀ := by
      rcases eq_or_lt_of_le htStar_le_s₀ with heq | hlt
      · subst heq; linarith
      · exact hlt
    have htStar_lt_T : tStar < T := lt_of_lt_of_le htStar_lt_s₀ hs₀_T
    let tStar_nn : ℝ≥0 := ⟨tStar, htStar_0⟩
    have htStar_nn_coe : (tStar_nn : ℝ) = tStar := rfl
    have heq_Δ_tStar : Δ tStar = ‖ω₁.slow tStar_nn - ω₂.slow tStar_nn‖ +
        ∑ α : Fin M, |cumulIntensity sys ω₁ α tStar_nn - cumulIntensity sys ω₂ α tStar_nn| := by
      dsimp only [Δ]
      have hcoe : Real.toNNReal tStar = tStar_nn := by
        ext; exact Real.coe_toNNReal tStar htStar_0
      rw [hcoe]
    have hslow_tStar : ω₁.slow tStar_nn = ω₂.slow tStar_nn := by
      have h1 : ‖ω₁.slow tStar_nn - ω₂.slow tStar_nn‖ ≤ 0 := by
        linarith [hΔ_tStar, heq_Δ_tStar,
          Finset.sum_nonneg (s := Finset.univ) fun (α : Fin M) _ ↦
            abs_nonneg (cumulIntensity sys ω₁ α tStar_nn - cumulIntensity sys ω₂ α tStar_nn)]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    have hcum_tStar : ∀ α, cumulIntensity sys ω₁ α tStar_nn = cumulIntensity sys ω₂ α tStar_nn := by
      intro α
      have hsum0 : ∑ β : Fin M,
          |cumulIntensity sys ω₁ β tStar_nn - cumulIntensity sys ω₂ β tStar_nn| = 0 := by
        have hle : ∑ β : Fin M,
            |cumulIntensity sys ω₁ β tStar_nn - cumulIntensity sys ω₂ β tStar_nn| ≤ Δ tStar := by
          linarith [heq_Δ_tStar, norm_nonneg (ω₁.slow tStar_nn - ω₂.slow tStar_nn)]
        rw [hΔ_tStar] at hle
        exact le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have habs0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 α
        (Finset.mem_univ α)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    have hL : 0 ≤ sys.lipschitzConst := sys.lipschitzConst_nonneg
    have hCξ : 0 ≤ stoichNormConst sys := stoichNormConst_nonneg sys
    let K₀ : ℝ := (1 + (M : ℝ)) * sys.lipschitzConst * (1 + stoichNormConst sys)
    have hK₀ : 0 ≤ K₀ := by positivity
    let η : ℝ := eps / (12 * (K₀ + 1))
    have hη : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁, hmod₁⟩ := exists_right_modulus_flux sys ω₁ tStar_nn hη
    obtain ⟨δ₂, hδ₂, hΔ_small⟩ := Metric.tendsto_nhds_nhds.mp (hΔ_cont.tendsto tStar)
      (eps * min (δ₁ / 2) ((T - tStar) / 4)) (by positivity)
    let ρ : ℝ := min ((T - tStar) / 4) (min (δ₁ / 2) (min (δ₂ / 2) (1 / (4 * (K₀ + 1)))))
    have hρ_pos : 0 < ρ := by positivity
    have hρ_T : tStar + ρ ≤ T := by
      have : ρ ≤ (T - tStar) / 4 := min_le_left _ _
      linarith
    have hρ_δ₁ : ρ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_δ₂ : ρ < δ₂ := by
      have : ρ ≤ δ₂ / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith
    have hρ_K₀ : ρ * K₀ ≤ 1 / 4 := by
      have h1 : ρ ≤ 1 / (4 * (K₀ + 1)) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      calc ρ * K₀ ≤ (1 / (4 * (K₀ + 1))) * K₀ := mul_le_mul_of_nonneg_right h1 hK₀
        _ ≤ (1 / (4 * (K₀ + 1))) * (K₀ + 1) := by gcongr; linarith
        _ = 1 / 4 := by field_simp [show K₀ + 1 ≠ 0 by linarith]
    have hIcc_ne : (Set.Icc tStar (tStar + ρ)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
    obtain ⟨r_max, hr_max_mem, hr_max_prop⟩ :=
      IsCompact.exists_isMaxOn isCompact_Icc hIcc_ne hΔ_cont.continuousOn
    obtain ⟨hr_max_1, hr_max_2⟩ := Set.mem_Icc.mp hr_max_mem
    let M₁ : ℝ := Δ r_max
    have hM₁_le : ∀ r ∈ Set.Icc tStar (tStar + ρ), Δ r ≤ M₁ := fun r hr ↦ hr_max_prop hr
    have hM₁_pos : 0 < M₁ := by
      by_contra hM₁_np
      push Not at hM₁_np
      have hM₁_zero : M₁ = 0 := le_antisymm hM₁_np (hΔ_nn r_max)
      have hlb : tStar + ρ ≤ tStar := by
        refine le_csInf hS_ne fun r hr ↦ ?_
        by_contra hr_lt
        push Not at hr_lt
        have hr_ge : tStar ≤ r := csInf_le hS_bdd hr
        have hle := hM₁_le r ⟨hr_ge, hr_lt.le⟩
        linarith [hr.2.2]
      linarith
    have hM₁_small : M₁ < eps * min (δ₁ / 2) ((T - tStar) / 4) := by
      have hdist : dist r_max tStar < δ₂ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_max_1)]
        linarith
      have hsm := hΔ_small hdist
      rw [Real.dist_eq, hΔ_tStar, sub_zero, abs_of_nonneg (hΔ_nn r_max)] at hsm
      exact hsm
    let h : ℝ := M₁ / eps
    have hh_pos : 0 < h := div_pos hM₁_pos heps
    have hh_lt : h < min (δ₁ / 2) ((T - tStar) / 4) := (div_lt_iff₀ heps).mpr (by linarith)
    have hρh_δ₁ : ρ + h < δ₁ := by
      have : h < δ₁ / 2 := hh_lt.trans_le (min_le_left _ _)
      linarith
    have hρh_T : tStar + ρ + h ≤ T := by
      have h1 : ρ ≤ (T - tStar) / 4 := min_le_left _ _
      have h2 : h < (T - tStar) / 4 := hh_lt.trans_le (min_le_right _ _)
      linarith
    let T_nn : ℝ≥0 := Real.toNNReal T
    have hT0 : 0 ≤ T := htStar_0.trans htStar_T
    have hT_nn_coe : (T_nn : ℝ) = T := Real.coe_toNNReal T hT0
    have hflux_int : ∀ (α : Fin M) (r : ℝ), tStar ≤ r → r ≤ tStar + ρ →
        ∫ s in tStar..r, |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| ≤
          (3 * η / eps) * M₁ := by
      intro α r hr1 hr2
      have hw_mono := timeRescaleFlux_monotoneOn sys ω₁ α T_nn
      have hl_diff_of : ∀ s : ℝ, tStar ≤ s → s ≤ tStar + ρ →
          |cumulIntensity sys ω₁ α (Real.toNNReal s) -
            cumulIntensity sys ω₂ α (Real.toNNReal s)| ≤ M₁ := by
        intro s hs1 hs2
        let sn : ℝ≥0 := Real.toNNReal s
        have h1 : |cumulIntensity sys ω₁ α sn - cumulIntensity sys ω₂ α sn| ≤
            ∑ β : Fin M, |cumulIntensity sys ω₁ β sn - cumulIntensity sys ω₂ β sn| :=
          Finset.single_le_sum (f := fun β : Fin M ↦
            |cumulIntensity sys ω₁ β sn - cumulIntensity sys ω₂ β sn|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)
        have h2 : ∑ β : Fin M, |cumulIntensity sys ω₁ β sn - cumulIntensity sys ω₂ β sn| ≤ Δ s :=
          le_add_of_nonneg_left (norm_nonneg (ω₁.slow sn - ω₂.slow sn))
        exact (h1.trans h2).trans (hM₁_le s ⟨hs1, hs2⟩)
      have hl₂_mem_of : ∀ s : ℝ, tStar ≤ s → s ≤ tStar + ρ →
          cumulIntensity sys ω₂ α (Real.toNNReal s) ∈
            Set.Icc 0 (cumulIntensity sys ω₁ α T_nn) := by
        intro s hs1 hs2
        let sn : ℝ≥0 := Real.toNNReal s
        let sh : ℝ≥0 := Real.toNNReal (s + h)
        have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s (htStar_0.trans hs1)
        have hsh_coe : (sh : ℝ) = s + h := Real.coe_toNNReal (s + h) (by linarith)
        have hsh_le_T : (sh : ℝ) ≤ T := by linarith
        have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω₁ α (hω₁ α)
          (Real.toNNReal_mono (by linarith : s ≤ s + h)) hsh_le_T
        rw [hsn_coe, hsh_coe] at hstep
        have heps_h : eps * ((s + h) - s) = M₁ := by
          calc eps * ((s + h) - s) = eps * h := by ring
            _ = M₁ := mul_div_cancel₀ M₁ heps.ne'
        have hdiff := hl_diff_of s hs1 hs2
        have hle_T : cumulIntensity sys ω₁ α sh ≤ cumulIntensity sys ω₁ α T_nn :=
          cumulIntensity_mono sys ω₁ α (NNReal.coe_le_coe.mp (hsh_le_T.trans_eq hT_nn_coe.symm))
        exact ⟨cumulIntensity_nonneg sys ω₂ α sn, by linarith [(abs_le.mp hdiff).1]⟩
      have h_pt_plus : ∀ s : ℝ, tStar ≤ s → s ≤ tStar + ρ →
          ω₂.flux α (Real.toNNReal s) ≤ ω₁.flux α (Real.toNNReal (s + h)) ∧
          ω₁.flux α (Real.toNNReal s) ≤ ω₁.flux α (Real.toNNReal (s + h)) := by
        intro s hs1 hs2
        let sn : ℝ≥0 := Real.toNNReal s
        let sh : ℝ≥0 := Real.toNNReal (s + h)
        have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s (htStar_0.trans hs1)
        have hsh_coe : (sh : ℝ) = s + h := Real.coe_toNNReal (s + h) (by linarith)
        have hsn_le_sh : sn ≤ sh := Real.toNNReal_mono (by linarith)
        have hsh_le_T : (sh : ℝ) ≤ T := by linarith
        have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω₁ α (hω₁ α) hsn_le_sh hsh_le_T
        rw [hsn_coe, hsh_coe] at hstep
        have heps_h : eps * ((s + h) - s) = M₁ := by
          calc eps * ((s + h) - s) = eps * h := by ring
            _ = M₁ := mul_div_cancel₀ M₁ heps.ne'
        have hl₂_le : cumulIntensity sys ω₂ α sn ≤ cumulIntensity sys ω₁ α sh := by
          linarith [(abs_le.mp (hl_diff_of s hs1 hs2)).1]
        have hl₂_mem := hl₂_mem_of s hs1 hs2
        have hsh_mem : cumulIntensity sys ω₁ α sh ∈ Set.Icc 0 (cumulIntensity sys ω₁ α T_nn) :=
          ⟨cumulIntensity_nonneg sys ω₁ α sh,
            cumulIntensity_mono sys ω₁ α
              (NNReal.coe_le_coe.mp (hsh_le_T.trans_eq hT_nn_coe.symm))⟩
        have hw₂_le : ω₂.flux α sn ≤ ω₁.flux α sh := by
          rw [hw₂_rep α sn (by linarith), hw₁_rep α sh hsh_le_T]
          have heq_w : timeRescaleFlux sys ω₂ α (cumulIntensity sys ω₂ α sn) =
              timeRescaleFlux sys ω₁ α (cumulIntensity sys ω₂ α sn) := by
            refine (hw_eq α _ hl₂_mem.1 ?_).symm
            exact hl₂_mem.2.trans ((cumulIntensity_le sys ω₁ α T_nn).trans (by rw [hT_nn_coe]))
          rw [heq_w]
          exact hw_mono hl₂_mem hsh_mem hl₂_le
        exact ⟨hw₂_le, (ω₁.flux α).monotone' hsn_le_sh⟩
      have h_pt_minus : ∀ s : ℝ, tStar + h ≤ s → s ≤ tStar + ρ →
          ω₁.flux α (Real.toNNReal (s - h)) ≤ ω₂.flux α (Real.toNNReal s) ∧
          ω₁.flux α (Real.toNNReal (s - h)) ≤ ω₁.flux α (Real.toNNReal s) := by
        intro s hs1 hs2
        let sn : ℝ≥0 := Real.toNNReal s
        let smh : ℝ≥0 := Real.toNNReal (s - h)
        have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s (by linarith)
        have hsmh_coe : (smh : ℝ) = s - h := Real.coe_toNNReal (s - h) (by linarith)
        have hsmh_le_sn : smh ≤ sn := Real.toNNReal_mono (by linarith)
        have hsn_le_T : (sn : ℝ) ≤ T := by linarith
        have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω₁ α (hω₁ α) hsmh_le_sn hsn_le_T
        rw [hsn_coe, hsmh_coe] at hstep
        have heps_h : eps * (s - (s - h)) = M₁ := by
          calc eps * (s - (s - h)) = eps * h := by ring
            _ = M₁ := mul_div_cancel₀ M₁ heps.ne'
        have hsmh_le_l₂ : cumulIntensity sys ω₁ α smh ≤ cumulIntensity sys ω₂ α sn := by
          linarith [(abs_le.mp (hl_diff_of s (by linarith) hs2)).2]
        have hsmh_mem : cumulIntensity sys ω₁ α smh ∈ Set.Icc 0 (cumulIntensity sys ω₁ α T_nn) :=
          ⟨cumulIntensity_nonneg sys ω₁ α smh,
            (cumulIntensity_mono sys ω₁ α hsmh_le_sn).trans
              (cumulIntensity_mono sys ω₁ α
                (NNReal.coe_le_coe.mp (hsn_le_T.trans_eq hT_nn_coe.symm)))⟩
        have hl₂_mem := hl₂_mem_of s (by linarith) hs2
        have hsmh_le_T : (smh : ℝ) ≤ T := by linarith
        have hsmh_le_w₂ : ω₁.flux α smh ≤ ω₂.flux α sn := by
          rw [hw₁_rep α smh hsmh_le_T, hw₂_rep α sn hsn_le_T]
          have heq_w : timeRescaleFlux sys ω₂ α (cumulIntensity sys ω₂ α sn) =
              timeRescaleFlux sys ω₁ α (cumulIntensity sys ω₂ α sn) := by
            refine (hw_eq α _ hl₂_mem.1 ?_).symm
            exact hl₂_mem.2.trans ((cumulIntensity_le sys ω₁ α T_nn).trans (by rw [hT_nn_coe]))
          rw [heq_w]
          exact hw_mono hsmh_mem hl₂_mem hsmh_le_l₂
        exact ⟨hsmh_le_w₂, (ω₁.flux α).monotone' hsmh_le_sn⟩
      have h_pt_start : ∀ s : ℝ, tStar ≤ s → s ≤ tStar + ρ →
          ω₁.flux α tStar_nn ≤ ω₂.flux α (Real.toNNReal s) ∧
          ω₁.flux α tStar_nn ≤ ω₁.flux α (Real.toNNReal s) := by
        intro s hs1 hs2
        let sn : ℝ≥0 := Real.toNNReal s
        have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s (htStar_0.trans hs1)
        have ht_le_sn : tStar_nn ≤ sn :=
          NNReal.coe_le_coe.mp (by rw [htStar_nn_coe, hsn_coe]; exact hs1)
        have hl_t_le : cumulIntensity sys ω₁ α tStar_nn ≤ cumulIntensity sys ω₂ α sn := by
          rw [hcum_tStar α]
          exact cumulIntensity_mono sys ω₂ α ht_le_sn
        have ht_mem : cumulIntensity sys ω₁ α tStar_nn ∈ Set.Icc 0 (cumulIntensity sys ω₁ α T_nn) :=
          ⟨cumulIntensity_nonneg sys ω₁ α tStar_nn,
            cumulIntensity_mono sys ω₁ α
              (NNReal.coe_le_coe.mp (by rw [htStar_nn_coe, hT_nn_coe]; exact htStar_T))⟩
        have hl₂_mem := hl₂_mem_of s hs1 hs2
        have hw₁_le_w₂ : ω₁.flux α tStar_nn ≤ ω₂.flux α sn := by
          rw [hw₁_rep α tStar_nn htStar_T, hw₂_rep α sn (by linarith)]
          have heq_w : timeRescaleFlux sys ω₂ α (cumulIntensity sys ω₂ α sn) =
              timeRescaleFlux sys ω₁ α (cumulIntensity sys ω₂ α sn) := by
            refine (hw_eq α _ hl₂_mem.1 ?_).symm
            exact hl₂_mem.2.trans ((cumulIntensity_le sys ω₁ α T_nn).trans (by rw [hT_nn_coe]))
          rw [heq_w]
          exact hw_mono ht_mem hl₂_mem hl_t_le
        exact ⟨hw₁_le_w₂, (ω₁.flux α).monotone' ht_le_sn⟩
      have h_var_plus : ∀ s : ℝ, tStar ≤ s → s ≤ tStar + ρ →
          ω₁.flux α (Real.toNNReal (s + h)) - ω₁.flux α tStar_nn ≤ η := by
        intro s hs1 hs2
        let sh : ℝ≥0 := Real.toNNReal (s + h)
        have hsh_coe : (sh : ℝ) = s + h := Real.coe_toNNReal (s + h) (by linarith)
        have ht_le : tStar_nn ≤ sh := by
          rw [← NNReal.coe_le_coe, hsh_coe, htStar_nn_coe]; linarith
        have h1 := hmod₁ α sh ht_le (by rw [hsh_coe]; linarith)
        have hmono_t : ω₁.flux α tStar_nn ≤ ω₁.flux α sh := (ω₁.flux α).monotone' ht_le
        rw [abs_of_nonneg (sub_nonneg.mpr hmono_t)] at h1
        exact h1
      have hint_diff := intervalIntegrable_flux_sub_abs sys ω₁ ω₂ α tStar r
      have hint_shift : ∀ c : ℝ, IntervalIntegrable
          (fun s : ℝ ↦ ω₁.flux α (Real.toNNReal (s + c))) volume tStar r := fun c ↦
        intervalIntegrable_flux_shift sys ω₁ α c tStar r
      rcases le_total r (tStar + h) with hr_small | hr_large
      · have hle_const : ∫ s in tStar..r,
            |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| ≤
            ∫ _ in tStar..r, η := by
          refine intervalIntegral.integral_mono_on hr1 hint_diff intervalIntegrable_const
            fun s hs ↦ ?_
          obtain ⟨h2_up, h1_up⟩ := h_pt_plus s hs.1 (hs.2.trans hr2)
          obtain ⟨h2_lo, h1_lo⟩ := h_pt_start s hs.1 (hs.2.trans hr2)
          have hvar := h_var_plus s hs.1 (hs.2.trans hr2)
          rw [abs_le]; constructor <;> linarith
        have hcalc : ∫ _ in tStar..r, η = η * (r - tStar) := by simp [smul_eq_mul, mul_comm]
        rw [hcalc] at hle_const
        have hstep : η * (r - tStar) ≤ η * h := mul_le_mul_of_nonneg_left (by linarith) hη.le
        have hmul_eq : η * h = (η / eps) * M₁ := by dsimp only [h]; ring
        have h3 : (η / eps) * M₁ ≤ (3 * η / eps) * M₁ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) heps.le) hM₁_pos.le
        linarith
      · have hmid_mem : tStar + h ∈ Set.uIcc tStar r :=
          Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hr_large⟩)
        have hsub_l : Set.uIcc tStar (tStar + h) ⊆ Set.uIcc tStar r :=
          Set.uIcc_subset_uIcc Set.left_mem_uIcc hmid_mem
        have hsub_r : Set.uIcc (tStar + h) r ⊆ Set.uIcc tStar r :=
          Set.uIcc_subset_uIcc hmid_mem Set.right_mem_uIcc
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_diff.mono_set hsub_l) (hint_diff.mono_set hsub_r)]
        have hpart1 : ∫ s in tStar..(tStar + h),
            |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| ≤ η * h := by
          have hle_const : ∫ s in tStar..(tStar + h),
              |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| ≤
              ∫ _ in tStar..(tStar + h), η := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_diff.mono_set hsub_l) intervalIntegrable_const fun s hs ↦ ?_
            obtain ⟨h2_up, h1_up⟩ := h_pt_plus s hs.1 ((hs.2.trans hr_large).trans hr2)
            obtain ⟨h2_lo, h1_lo⟩ := h_pt_start s hs.1 ((hs.2.trans hr_large).trans hr2)
            have hvar := h_var_plus s hs.1 ((hs.2.trans hr_large).trans hr2)
            rw [abs_le]; constructor <;> linarith
          have hcalc : ∫ _ in tStar..(tStar + h), η = η * ((tStar + h) - tStar) := by
            simp [smul_eq_mul, mul_comm]
          rw [hcalc] at hle_const
          linarith [show η * ((tStar + h) - tStar) = η * h by ring]
        have hpart2 : ∫ s in (tStar + h)..r,
            |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| ≤ 2 * η * h := by
          have hshift_p := (hint_shift h).mono_set hsub_r
          have hshift_m := (hint_shift (-h)).mono_set hsub_r
          have hle_int : ∫ s in (tStar + h)..r,
              |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| ≤
              ∫ s in (tStar + h)..r,
                (ω₁.flux α (Real.toNNReal (s + h)) - ω₁.flux α (Real.toNNReal (s + -h))) := by
            refine intervalIntegral.integral_mono_on hr_large
              (hint_diff.mono_set hsub_r) (hshift_p.sub hshift_m) fun s hs ↦ ?_
            obtain ⟨h2_up, h1_up⟩ := h_pt_plus s (by linarith [hs.1]) (hs.2.trans hr2)
            obtain ⟨h2_lo, h1_lo⟩ := h_pt_minus s hs.1 (hs.2.trans hr2)
            rw [← sub_eq_add_neg, abs_le]; constructor <;> linarith
          rw [intervalIntegral.integral_sub hshift_p hshift_m,
            intervalIntegral.integral_comp_add_right (fun u ↦ ω₁.flux α (Real.toNNReal u)) h,
            intervalIntegral.integral_comp_add_right
              (fun u ↦ ω₁.flux α (Real.toNNReal u)) (-h)] at hle_int
          have hint_all : IntervalIntegrable (fun u ↦ ω₁.flux α (Real.toNNReal u))
              volume tStar (r + h) := by
            simpa using intervalIntegrable_flux_shift sys ω₁ α 0 tStar (r + h)
          have hmem_rmh : r - h ∈ Set.uIcc tStar (r + h) :=
            Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
          have hmem_t2h : tStar + h + h ∈ Set.uIcc tStar (r + h) :=
            Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
          have hsplit1 : ∫ u in (tStar + h + h)..(r + h), ω₁.flux α (Real.toNNReal u) =
              (∫ u in (tStar + h + h)..(r - h), ω₁.flux α (Real.toNNReal u)) +
              (∫ u in (r - h)..(r + h), ω₁.flux α (Real.toNNReal u)) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hint_all.mono_set (Set.uIcc_subset_uIcc hmem_t2h hmem_rmh))
              (hint_all.mono_set (Set.uIcc_subset_uIcc hmem_rmh Set.right_mem_uIcc))).symm
          have hsplit2 : ∫ u in (tStar + h + -h)..(r + -h), ω₁.flux α (Real.toNNReal u) =
              (∫ u in tStar..(tStar + h + h), ω₁.flux α (Real.toNNReal u)) +
              (∫ u in (tStar + h + h)..(r - h), ω₁.flux α (Real.toNNReal u)) := by
            have heq1 : tStar + h + -h = tStar := by ring
            have heq2 : r + -h = r - h := by ring
            rw [heq1, heq2]
            exact (intervalIntegral.integral_add_adjacent_intervals
              (hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_t2h))
              (hint_all.mono_set (Set.uIcc_subset_uIcc hmem_t2h hmem_rmh))).symm
          have htail1 : ∫ u in (r - h)..(r + h), ω₁.flux α (Real.toNNReal u) ≤
              ∫ _ in (r - h)..(r + h), (ω₁.flux α tStar_nn + η) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_all.mono_set (Set.uIcc_subset_uIcc hmem_rmh Set.right_mem_uIcc))
              intervalIntegrable_const fun u hu ↦ ?_
            rcases le_total u (tStar + h) with hu_le | hu_ge
            · have hvar := h_var_plus tStar le_rfl (by linarith)
              have hmono_u : ω₁.flux α (Real.toNNReal u) ≤ ω₁.flux α (Real.toNNReal (tStar + h)) :=
                (ω₁.flux α).monotone' (Real.toNNReal_mono hu_le)
              linarith
            · have hvar := h_var_plus (u - h) (by linarith) (by linarith [hu.2, hr2])
              have heq_u : u - h + h = u := by ring
              rw [heq_u] at hvar
              linarith
          have htail2 : ∫ _ in tStar..(tStar + h + h), ω₁.flux α tStar_nn ≤
              ∫ u in tStar..(tStar + h + h), ω₁.flux α (Real.toNNReal u) := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_t2h)) fun u hu ↦ ?_
            refine (ω₁.flux α).monotone' (NNReal.coe_le_coe.mp ?_)
            rw [Real.coe_toNNReal u (htStar_0.trans hu.1), htStar_nn_coe]
            exact hu.1
          have hconst1 : ∫ _ in (r - h)..(r + h), (ω₁.flux α tStar_nn + η) =
              (ω₁.flux α tStar_nn + η) * ((r + h) - (r - h)) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          have hconst2 : ∫ _ in tStar..(tStar + h + h), ω₁.flux α tStar_nn =
              ω₁.flux α tStar_nn * ((tStar + h + h) - tStar) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          have halg : (ω₁.flux α tStar_nn + η) * ((r + h) - (r - h)) -
              ω₁.flux α tStar_nn * ((tStar + h + h) - tStar) = 2 * η * h := by ring
          linarith
        have hsum_eq : η * h + 2 * η * h = (3 * η / eps) * M₁ := by dsimp only [h]; ring
        linarith
    have hcontr : ∀ r : ℝ, tStar ≤ r → r ≤ tStar + ρ → Δ r ≤ (1 / 2) * M₁ := by
      intro r hr1 hr2
      let rn : ℝ≥0 := Real.toNNReal r
      have hrn_coe : (rn : ℝ) = r := Real.coe_toNNReal r (htStar_0.trans hr1)
      have ht_le_rn : tStar_nn ≤ rn :=
        NNReal.coe_le_coe.mp (by rw [htStar_nn_coe, hrn_coe]; exact hr1)
      have hint_conc' := intervalIntegrable_conc_sub_norm sys ω₁ ω₂ tStar r
      have hint_conc : ∫ s in tStar..r,
          ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖ ≤
          stoichNormConst sys * (3 * η / eps) * M₁ := by
        have hint_term : ∀ α : Fin M, IntervalIntegrable
            (fun s : ℝ ↦ ‖sys.stoich α‖ *
              |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)|)
            volume tStar r := fun α ↦
          (intervalIntegrable_flux_sub_abs sys ω₁ ω₂ α tStar r).const_mul ‖sys.stoich α‖
        have hmono_int := intervalIntegral.integral_mono_on hr1 hint_conc'
          (IntervalIntegrable.sum Finset.univ fun α _ ↦ hint_term α) fun s _ ↦ by
          simp only [Finset.sum_apply]
          rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (norm_nonneg _) (abs_nonneg _))]
          intro i
          rw [Pi.sub_apply, Real.norm_eq_abs, ω₁.conc_eq (Real.toNNReal s) i,
            ω₂.conc_eq (Real.toNNReal s) i, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          calc |∑ α : Fin M, (ω₁.flux α (Real.toNNReal s) * sys.stoich α i -
                  ω₂.flux α (Real.toNNReal s) * sys.stoich α i)|
              ≤ ∑ α : Fin M, |ω₁.flux α (Real.toNNReal s) * sys.stoich α i -
                  ω₂.flux α (Real.toNNReal s) * sys.stoich α i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ α : Fin M, ‖sys.stoich α‖ *
                  |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| := by
                refine Finset.sum_le_sum fun α _ ↦ ?_
                have heq : ω₁.flux α (Real.toNNReal s) * sys.stoich α i -
                    ω₂.flux α (Real.toNNReal s) * sys.stoich α i =
                    sys.stoich α i *
                      (ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)) := by ring
                rw [heq, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys.stoich α) i)
                  (abs_nonneg _)
        have hint_sub : ∀ s : Finset (Fin M), IntervalIntegrable
            (fun u : ℝ ↦ ∑ α ∈ s,
              ‖sys.stoich α‖ * |ω₁.flux α (Real.toNNReal u) - ω₂.flux α (Real.toNNReal u)|)
            volume tStar r := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have heq : (fun u : ℝ ↦ ∑ α ∈ insert a s,
                ‖sys.stoich α‖ * |ω₁.flux α (Real.toNNReal u) - ω₂.flux α (Real.toNNReal u)|) =
                fun u : ℝ ↦
                  ‖sys.stoich a‖ * |ω₁.flux a (Real.toNNReal u) - ω₂.flux a (Real.toNNReal u)| +
                    ∑ α ∈ s, ‖sys.stoich α‖ *
                      |ω₁.flux α (Real.toNNReal u) - ω₂.flux α (Real.toNNReal u)| := by
              ext u; exact Finset.sum_insert ha
            rw [heq]
            exact (hint_term a).add ih
        have hsum_int : (∫ s in tStar..r, ∑ α : Fin M,
            ‖sys.stoich α‖ * |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)|) =
            ∑ α : Fin M, ∫ s in tStar..r,
              ‖sys.stoich α‖ * |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| := by
          induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have heq : (fun u : ℝ ↦ ∑ α ∈ insert a s,
                ‖sys.stoich α‖ * |ω₁.flux α (Real.toNNReal u) - ω₂.flux α (Real.toNNReal u)|) =
                fun u : ℝ ↦
                  ‖sys.stoich a‖ * |ω₁.flux a (Real.toNNReal u) - ω₂.flux a (Real.toNNReal u)| +
                    ∑ α ∈ s, ‖sys.stoich α‖ *
                      |ω₁.flux α (Real.toNNReal u) - ω₂.flux α (Real.toNNReal u)| := by
              ext u; exact Finset.sum_insert ha
            rw [heq, intervalIntegral.integral_add (hint_term a) (hint_sub s),
              Finset.sum_insert ha, ih]
        simp only [Finset.sum_apply] at hmono_int
        rw [hsum_int] at hmono_int
        calc ∫ s in tStar..r,
              ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖
            ≤ ∑ α : Fin M, ∫ s in tStar..r,
                ‖sys.stoich α‖ *
                  |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)| := hmono_int
          _ = ∑ α : Fin M, ‖sys.stoich α‖ *
                (∫ s in tStar..r,
                  |ω₁.flux α (Real.toNNReal s) - ω₂.flux α (Real.toNNReal s)|) := by
              refine Finset.sum_congr rfl fun α _ ↦
                intervalIntegral.integral_const_mul _ _
          _ ≤ ∑ α : Fin M, ‖sys.stoich α‖ * ((3 * η / eps) * M₁) :=
              Finset.sum_le_sum fun α _ ↦
                mul_le_mul_of_nonneg_left (hflux_int α r hr1 hr2) (norm_nonneg _)
          _ = stoichNormConst sys * (3 * η / eps) * M₁ := by
              rw [stoichNormConst_def, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ ↦ by ring
      have hint_slow : IntervalIntegrable
          (fun s : ℝ ↦ ‖ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s)‖)
          volume tStar r :=
        ((ω₁.slow.continuous.comp continuous_real_toNNReal).sub
          (ω₂.slow.continuous.comp continuous_real_toNNReal)).norm.intervalIntegrable tStar r
      have hlip_int : ∫ s in tStar..r,
          sys.lipschitzConst *
            (‖ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s)‖ +
              ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖) ≤
          sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hint_slow hint_conc']
        have hs_int : ∫ s in tStar..r,
            ‖ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s)‖ ≤ ρ * M₁ := by
          have hle_const : ∫ s in tStar..r,
              ‖ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s)‖ ≤
              ∫ _ in tStar..r, M₁ := by
            refine intervalIntegral.integral_mono_on hr1 hint_slow intervalIntegrable_const
              fun s hs ↦ ?_
            exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
              (hM₁_le s ⟨hs.1, hs.2.trans hr2⟩)
          have hcalc : ∫ _ in tStar..r, M₁ = M₁ * (r - tStar) := by
            simp [smul_eq_mul, mul_comm]
          rw [hcalc] at hle_const
          linarith [mul_le_mul_of_nonneg_left (show r - tStar ≤ ρ by linarith) hM₁_pos.le]
        exact mul_le_mul_of_nonneg_left (add_le_add hs_int hint_conc) hL
      have hslow_bound : ‖ω₁.slow rn - ω₂.slow rn‖ ≤
          sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        have h1 := ω₁.slow_eq rn j
        have h2 := ω₂.slow_eq rn j
        have ht1 := ω₁.slow_eq tStar_nn j
        have ht2 := ω₂.slow_eq tStar_nn j
        rw [hrn_coe] at h1 h2
        rw [htStar_nn_coe] at ht1 ht2
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_drift_comp sys ω₁.conc ω₁.slow j 0 tStar)
          (intervalIntegrable_drift_comp sys ω₁.conc ω₁.slow j tStar r)).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_drift_comp sys ω₂.conc ω₂.slow j 0 tStar)
          (intervalIntegrable_drift_comp sys ω₂.conc ω₂.slow j tStar r)).symm
        have hinit_j : ω₁.slow tStar_nn j = ω₂.slow tStar_nn j := congrFun hslow_tStar j
        rw [Pi.sub_apply, Real.norm_eq_abs, h1, h2, hsplit1, hsplit2]
        have heq_sub :
            (sys.initSlow j +
              ((∫ s in (0 : ℝ)..tStar,
                  sys.drift (ω₁.slow (Real.toNNReal s)) (ω₁.conc (Real.toNNReal s)) j) +
                (∫ s in tStar..r,
                  sys.drift (ω₁.slow (Real.toNNReal s)) (ω₁.conc (Real.toNNReal s)) j))) -
            (sys.initSlow j +
              ((∫ s in (0 : ℝ)..tStar,
                  sys.drift (ω₂.slow (Real.toNNReal s)) (ω₂.conc (Real.toNNReal s)) j) +
                (∫ s in tStar..r,
                  sys.drift (ω₂.slow (Real.toNNReal s)) (ω₂.conc (Real.toNNReal s)) j))) =
            ∫ s in tStar..r,
              (sys.drift (ω₁.slow (Real.toNNReal s)) (ω₁.conc (Real.toNNReal s)) j -
                sys.drift (ω₂.slow (Real.toNNReal s)) (ω₂.conc (Real.toNNReal s)) j) := by
          rw [intervalIntegral.integral_sub
            (intervalIntegrable_drift_comp sys ω₁.conc ω₁.slow j tStar r)
            (intervalIntegrable_drift_comp sys ω₂.conc ω₂.slow j tStar r)]
          linarith
        rw [heq_sub]
        have hmono_j : ∫ s in tStar..r,
            ‖sys.drift (ω₁.slow (Real.toNNReal s)) (ω₁.conc (Real.toNNReal s)) j -
              sys.drift (ω₂.slow (Real.toNNReal s)) (ω₂.conc (Real.toNNReal s)) j‖ ≤
            ∫ s in tStar..r,
              sys.lipschitzConst *
                (‖ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s)‖ +
                  ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖) :=
          intervalIntegral.integral_mono_on hr1
            ((intervalIntegrable_drift_comp sys ω₁.conc ω₁.slow j tStar r).sub
              (intervalIntegrable_drift_comp sys ω₂.conc ω₂.slow j tStar r)).norm
            ((hint_slow.add hint_conc').const_mul sys.lipschitzConst)
            fun s _ ↦ (norm_le_pi_norm
              (sys.drift (ω₁.slow (Real.toNNReal s)) (ω₁.conc (Real.toNNReal s)) -
                sys.drift (ω₂.slow (Real.toNNReal s)) (ω₂.conc (Real.toNNReal s))) j).trans
              (sys.drift_lipschitz _ _ _ _)
        have hmono_j' : ∫ s in tStar..r,
            |sys.drift (ω₁.slow (Real.toNNReal s)) (ω₁.conc (Real.toNNReal s)) j -
              sys.drift (ω₂.slow (Real.toNNReal s)) (ω₂.conc (Real.toNNReal s)) j| ≤
            ∫ s in tStar..r,
              sys.lipschitzConst *
                (‖ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s)‖ +
                  ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖) := by
          simpa [Real.norm_eq_abs] using hmono_j
        exact (intervalIntegral.abs_integral_le_integral_abs hr1).trans
          (hmono_j'.trans hlip_int)
      have hcum_bound : ∀ α : Fin M, |cumulIntensity sys ω₁ α rn - cumulIntensity sys ω₂ α rn| ≤
          sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁) := by
        intro α
        rw [cumulIntensity, cumulIntensity, hrn_coe]
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_rate_along sys ω₁ α 0 tStar)
          (intervalIntegrable_rate_along sys ω₁ α tStar r)).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_rate_along sys ω₂ α 0 tStar)
          (intervalIntegrable_rate_along sys ω₂ α tStar r)).symm
        have ht_eq : cumulIntensity sys ω₁ α tStar_nn = cumulIntensity sys ω₂ α tStar_nn :=
          hcum_tStar α
        rw [cumulIntensity, cumulIntensity, htStar_nn_coe] at ht_eq
        rw [hsplit1, hsplit2]
        have heq_sub :
            ((∫ s in (0 : ℝ)..tStar,
                sys.rate α (ω₁.conc (Real.toNNReal s)) (ω₁.slow (Real.toNNReal s))) +
              (∫ s in tStar..r,
                sys.rate α (ω₁.conc (Real.toNNReal s)) (ω₁.slow (Real.toNNReal s)))) -
            ((∫ s in (0 : ℝ)..tStar,
                sys.rate α (ω₂.conc (Real.toNNReal s)) (ω₂.slow (Real.toNNReal s))) +
              (∫ s in tStar..r,
                sys.rate α (ω₂.conc (Real.toNNReal s)) (ω₂.slow (Real.toNNReal s)))) =
            ∫ s in tStar..r,
              (sys.rate α (ω₁.conc (Real.toNNReal s)) (ω₁.slow (Real.toNNReal s)) -
                sys.rate α (ω₂.conc (Real.toNNReal s)) (ω₂.slow (Real.toNNReal s))) := by
          rw [intervalIntegral.integral_sub
            (intervalIntegrable_rate_along sys ω₁ α tStar r)
            (intervalIntegrable_rate_along sys ω₂ α tStar r)]
          linarith
        rw [heq_sub]
        have hmono_α : ∫ s in tStar..r,
            |sys.rate α (ω₁.conc (Real.toNNReal s)) (ω₁.slow (Real.toNNReal s)) -
              sys.rate α (ω₂.conc (Real.toNNReal s)) (ω₂.slow (Real.toNNReal s))| ≤
            ∫ s in tStar..r,
              sys.lipschitzConst *
                (‖ω₁.slow (Real.toNNReal s) - ω₂.slow (Real.toNNReal s)‖ +
                  ‖ω₁.conc (Real.toNNReal s) - ω₂.conc (Real.toNNReal s)‖) :=
          intervalIntegral.integral_mono_on hr1
            ((intervalIntegrable_rate_along sys ω₁ α tStar r).sub
              (intervalIntegrable_rate_along sys ω₂ α tStar r)).norm
            ((hint_slow.add hint_conc').const_mul sys.lipschitzConst)
            fun s _ ↦ sys.rate_lipschitz α _ _ _ _
        exact (intervalIntegral.abs_integral_le_integral_abs hr1).trans
          (hmono_α.trans hlip_int)
      have hΔ_r : Δ r ≤
          (1 + (M : ℝ)) *
            (sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁)) := by
        dsimp only [Δ, rn]
        have hsum_le : ∑ α : Fin M,
            |cumulIntensity sys ω₁ α rn - cumulIntensity sys ω₂ α rn| ≤
            (M : ℝ) *
              (sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁)) := by
          calc ∑ α : Fin M, |cumulIntensity sys ω₁ α rn - cumulIntensity sys ω₂ α rn|
              ≤ ∑ _ : Fin M,
                  (sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁)) :=
                Finset.sum_le_sum fun α _ ↦ hcum_bound α
            _ = (M : ℝ) *
                  (sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁)) := by
                simp
        linarith
      have h_alg : (1 + (M : ℝ)) *
            (sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁)) ≤
          ρ * K₀ * M₁ + K₀ * (3 * η / eps) * M₁ := by
        have h1 : (1 + (M : ℝ)) * sys.lipschitzConst * 1 ≤ K₀ := by
          dsimp only [K₀]; gcongr; linarith
        have h2 : (1 + (M : ℝ)) * sys.lipschitzConst * stoichNormConst sys ≤ K₀ := by
          dsimp only [K₀]; gcongr; linarith
        have heq_lhs : (1 + (M : ℝ)) *
            (sys.lipschitzConst * (ρ * M₁ + stoichNormConst sys * (3 * η / eps) * M₁)) =
            ((1 + (M : ℝ)) * sys.lipschitzConst * 1) * (ρ * M₁) +
              ((1 + (M : ℝ)) * sys.lipschitzConst * stoichNormConst sys) *
                ((3 * η / eps) * M₁) := by
          ring
        rw [heq_lhs]
        have ha := mul_le_mul_of_nonneg_right h1 (mul_nonneg hρ_pos.le hM₁_pos.le)
        have hrhs_nn : 0 ≤ (3 * η / eps) * M₁ :=
          mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hη.le) heps.le) hM₁_pos.le
        have hb := mul_le_mul_of_nonneg_right h2 hrhs_nn
        linarith [show K₀ * (ρ * M₁) = ρ * K₀ * M₁ by ring,
          show K₀ * ((3 * η / eps) * M₁) = K₀ * (3 * η / eps) * M₁ by ring]
      have hK₀_η : K₀ * (3 * η / eps) ≤ 1 / 4 := by
        have heq_η : K₀ * (3 * η / eps) = K₀ / (4 * (K₀ + 1)) := by
          dsimp only [η]
          field_simp [heps.ne', show K₀ + 1 ≠ 0 by linarith]
          ring
        rw [heq_η]
        calc K₀ / (4 * (K₀ + 1)) ≤ (K₀ + 1) / (4 * (K₀ + 1)) := by gcongr; linarith
          _ = 1 / 4 := by field_simp [show K₀ + 1 ≠ 0 by linarith]
      have h1 : ρ * K₀ * M₁ ≤ (1 / 4) * M₁ :=
        mul_le_mul_of_nonneg_right hρ_K₀ hM₁_pos.le
      have h2 : K₀ * (3 * η / eps) * M₁ ≤ (1 / 4) * M₁ :=
        mul_le_mul_of_nonneg_right hK₀_η hM₁_pos.le
      linarith
    have hself := hcontr r_max hr_max_1 hr_max_2
    linarith
  intro t ht
  have hΔt : Δ (t : ℝ) = 0 := h_all (t : ℝ) (NNReal.coe_nonneg t) ht
  simp only [Δ, Real.toNNReal_coe] at hΔt
  have hsum_nn : 0 ≤ ∑ α : Fin M, |cumulIntensity sys ω₁ α t - cumulIntensity sys ω₂ α t| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hslow_eq : ω₁.slow t = ω₂.slow t := by
    have h1 : ‖ω₁.slow t - ω₂.slow t‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  have hcum_eq : ∀ α, cumulIntensity sys ω₁ α t = cumulIntensity sys ω₂ α t := by
    intro α
    have hsum0 : ∑ β : Fin M,
        |cumulIntensity sys ω₁ β t - cumulIntensity sys ω₂ β t| = 0 := by
      linarith [norm_nonneg (ω₁.slow t - ω₂.slow t)]
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 α (Finset.mem_univ α)))
  have hflux_eq : ∀ α, ω₁.flux α t = ω₂.flux α t := fun α ↦ by
    rw [hw₁_rep α t ht, hw₂_rep α t ht, hcum_eq α]
    refine hw_eq α _ (cumulIntensity_nonneg sys ω₂ α t) ?_
    exact (cumulIntensity_le sys ω₂ α t).trans
      (mul_le_mul_of_nonneg_left ht sys.rateBound_pos.le)
  have hconc_eq : ω₁.conc t = ω₂.conc t := by
    ext i
    rw [ω₁.conc_eq t i, ω₂.conc_eq t i]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ by rw [hflux_eq α]
  exact ⟨hflux_eq, hconc_eq, hslow_eq⟩

/-- **Global injectivity of the time-rescaling map $\Psi$**: if two
trajectories $\omega_1, \omega_2 \in \Upsilon$ have uniformly positive intensities on every
compact horizon $[0, T]$ and identical time-rescaled fluxes
`timeRescaleFlux sys ω₁ = timeRescaleFlux sys ω₂` on $[0, \infty)$, then $\omega_1 = \omega_2$. -/
theorem oneToOne_injective_global (ω₁ ω₂ : PdmpTrajectory sys)
    (hpos : ∀ T : ℝ, 0 ≤ T → ∃ eps > 0,
      ω₁ ∈ positiveRateTrajectorySet sys T eps ∧ ω₂ ∈ positiveRateTrajectorySet sys T eps)
    (hw_eq : ∀ α r, 0 ≤ r → timeRescaleFlux sys ω₁ α r = timeRescaleFlux sys ω₂ α r) :
    ω₁ = ω₂ := by
  refine PdmpTrajectory.ext (funext fun α ↦ DFunLike.ext _ _ fun t ↦ ?_)
    (DFunLike.ext _ _ fun t ↦ ?_) (DFunLike.ext _ _ fun t ↦ ?_)
  · obtain ⟨eps, heps, hω₁, hω₂⟩ := hpos (t : ℝ) (NNReal.coe_nonneg t)
    exact (oneToOne_injective_on_positiveRate sys ω₁ ω₂ heps hω₁ hω₂
      (fun β r hr0 _ ↦ hw_eq β r hr0) t le_rfl).1 α
  · obtain ⟨eps, heps, hω₁, hω₂⟩ := hpos (t : ℝ) (NNReal.coe_nonneg t)
    exact (oneToOne_injective_on_positiveRate sys ω₁ ω₂ heps hω₁ hω₂
      (fun β r hr0 _ ↦ hw_eq β r hr0) t le_rfl).2.1
  · obtain ⟨eps, heps, hω₁, hω₂⟩ := hpos (t : ℝ) (NNReal.coe_nonneg t)
    exact (oneToOne_injective_on_positiveRate sys ω₁ ω₂ heps hω₁ hω₂
      (fun β r hr0 _ ↦ hw_eq β r hr0) t le_rfl).2.2

end TimeRescaling

end Papers.arxiv_2406_12493
