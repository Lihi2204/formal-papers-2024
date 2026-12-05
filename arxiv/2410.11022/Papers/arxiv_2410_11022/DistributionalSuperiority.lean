module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
public import TauCeti.Probability.Quantile.Map

/-!
# Distributional Action Gaps and Distributional Superiority

This module formalizes the distributional action gap theory (Section 3.1) and the distributional
superiority theory, `q`-rescaled superiority distributions, distortion risk measures, and
quantile temporal-difference algorithmic constructions (Section 4 and Appendix B.3) of Wiltzer,
Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in Continuous-Time
Distributional Reinforcement Learning*, arXiv:2410.11022v1, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.11022».distActionGap`, `Papers.«arxiv-2410.11022».scalarActionGap`,
  `Papers.«arxiv-2410.11022».tvMetric`, and
  `Papers.«arxiv-2410.11022».distActionGap_tvMetric_twoActionDiracFamily`: distributional and
  scalar action gaps and unsuitability of the total variation metric as `h \downarrow 0`.
* `Papers.«arxiv-2410.11022».couplings`, `Papers.«arxiv-2410.11022».wassersteinDist`,
  `Papers.«arxiv-2410.11022».IsWpOptimalCoupling`, `Papers.«arxiv-2410.11022».wpActionGap`, and
  `Papers.«arxiv-2410.11022».scalarActionGap_le_wpActionGap`: couplings `\Pi(\mu, \nu)`, the `W_p`
  distance, `W_p`-optimal couplings, and `\mathrm{Gap}_p(\zeta_h^\pi, t, x) \ge
  \mathrm{Gap}(Q_h^\pi, t, x)`.
* `Papers.«arxiv-2410.11022».diffMap`, `Papers.«arxiv-2410.11022».coupledDiffReps`,
  `Papers.«arxiv-2410.11022».indepCDR`, and `Papers.«arxiv-2410.11022».variance_indepCDR_self`:
  coupled difference representations `\Delta(\mu, \nu)`, their expectation identity, and the
  doubled variance `\mathrm{Var}(\iota) = 2\,\mathrm{Var}(\mu)` of the independent CDR.
* `Papers.«arxiv-2410.11022».isWpOptimalCoupling_self_iff_eq_diagonalCoupling`,
  `Papers.«arxiv-2410.11022».map_diffMap_eq_dirac_zero_iff_isWpOptimalCoupling`,
  `Papers.«arxiv-2410.11022».map_diffMap_eq_dirac_zero_iff_eq_diagonalCoupling`, and
  `Papers.«arxiv-2410.11022».diagonalCoupling_eq_quantileCoupling`: uniqueness of the
  `W_p`-optimal self-coupling and equivalence with `\mathrm{diff}_\# \kappa = \delta_0`.
* `Papers.«arxiv-2410.11022».unitUniform`, `Papers.«arxiv-2410.11022».superiorityDist`, and
  `Papers.«arxiv-2410.11022».rescaledSuperiorityDist`: the uniform distribution `\mathcal{U}(0, 1)`,
  the superiority distribution `\psi_h^\pi`, and the `q`-rescaled superiority distribution
  `\psi_{h, q}^\pi`.
* `Papers.«arxiv-2410.11022».distortionRisk`, `Papers.«arxiv-2410.11022».cvarDistortion`,
  `Papers.«arxiv-2410.11022».argmax_distortionRisk_rescaledSuperiorityDist`,
  `Papers.«arxiv-2410.11022».argmax_distortionRisk_unitUniform_rescaledSuperiorityDist`, and
  `Papers.«arxiv-2410.11022».cvar_half_argmax_rescaledSuperiorityDist_ne`: distortion risk
  measures, action ranking preservation, and the `\alpha = 1 / 2` CVaR counterexample when
  dispersive monotonicity fails.
* `Papers.«arxiv-2410.11022».dsupQuantileProxy`,
  `Papers.«arxiv-2410.11022».dsupQuantilePrediction`,
  `Papers.«arxiv-2410.11022».dsupQuantileTarget`,
  `Papers.«arxiv-2410.11022».advantageShiftedSuperiorityQuantile`,
  `Papers.«arxiv-2410.11022».advantageShiftedSuperiorityDist`, and
  `Papers.«arxiv-2410.11022».integral_advantageShiftedSuperiorityDist`: the DSUP(`q`) `m`-quantile
  proxy, prediction, bootstrap target, and advantage-shifted `q`-rescaled superiority distribution
  `\bar{\psi}_{h, q}^\pi` with mean `A_h^\pi(t, x, a)`.

## Source correspondence

* Definition 3.1 & TV unsuitability (`sections/distributional-action-gap.tex:2-17`):
  `distActionGap`, `scalarActionGap`, `tvMetric`, `distActionGap_tvMetric_twoActionDiracFamily`,
  `tendsto_tvActionGap_ne_scalarActionGap`
* Definitions 3.2–3.3 & Proposition 3.4 (`\label{def:coupling}`, `\label{def:wasserstein}`,
  `\distgapactiongap`, `sections/distributional-action-gap.tex:20-47`,
  `sections/appendix/proofs.tex:11-23`): `couplings`, `wassersteinDist`, `IsWpOptimalCoupling`,
  `wpActionGap`, `wassersteinEDist_eq_eLpNorm_quantile_sub_of_one_le`,
  `wassersteinDist_eq_toReal_eLpNorm_quantile_sub`, `wassersteinDist_dirac_dirac`,
  `wpActionGap_dirac_eq_scalarActionGap`, `abs_integral_sub_le_wassersteinDist`,
  `scalarActionGap_le_wpActionGap`
* Definition 4.1, Lemma B.4 & Example 4.2 (`\label{def:coupled-difference-representation}`,
  `\label{ex:consistency-counterexample}`, `sections/distributional-superiority.tex:8-44`,
  `sections/appendix/proofs.tex:269-285`): `diffMap`, `coupledDiffReps`,
  `integral_id_of_mem_coupledDiffReps`, `indepCDR`, `variance_indepCDR_self`
* Lemma B.5 & Theorem 4.3 (`\label{lem:unique-ot-identity}`, `\label{thm:unique superiority}`,
  `sections/distributional-superiority.tex:46-53`, `sections/appendix/proofs.tex:290-326`):
  `isWpOptimalCoupling_self_iff_eq_diagonalCoupling`,
  `map_diffMap_eq_dirac_zero_iff_isWpOptimalCoupling`,
  `map_diffMap_eq_dirac_zero_iff_eq_diagonalCoupling`, `diagonalCoupling_eq_quantileCoupling`
* Definition 4.4 & Section 4.1 (`\label{def:distsup}`, `\label{s:rescaled sup}`,
  `sections/distributional-superiority.tex:57-98`, `sections/appendix/proofs.tex:335-366`):
  `unitUniform`, `superiorityDist`, `rescaledSuperiorityDist`,
  `lintegral_enorm_rpow_superiorityDist_le`,
  `wassersteinDist_rescaledSuperiorityDist_of_monotoneOn`,
  `wpActionGap_rescaledSuperiorityDist_of_monotoneOn`,
  `wassersteinDist_rescaledSuperiorityDist_dirac_zero`,
  `wassersteinDist_rescaledSuperiorityDist_le_add`
* Definition 4.7 & Theorem 4.8 (`\label{def:srm}`, `\label{thm:rescaleddsuprank}`,
  `sections/distributional-superiority.tex:111-122`, `sections/appendix/proofs.tex:369-383`):
  `distortionRisk`, `cvarDistortion`, `distortionRisk_rescaledSuperiorityDist`,
  `argmax_distortionRisk_rescaledSuperiorityDist`,
  `argmax_distortionRisk_unitUniform_rescaledSuperiorityDist`,
  `cvar_half_argmax_rescaledSuperiorityDist_ne`
* Section 4.2 (`\label{s:algoconsids}`, `sections/distributional-superiority.tex:125-206`):
  `quantile_eq_add_mul_quantile_rescaledSuperiorityDist_ae`, `quantileLevel`, `mQuantileMeasure`,
  `dsupQuantileProxy`, `dsupQuantilePrediction`, `dsupQuantileTarget`,
  `advantageShiftedSuperiorityQuantile`, `advantageShiftedSuperiorityDist`,
  `integral_advantageShiftedSuperiorityDist`

## Formalization notes

In `arXiv:2410.11022v1`, Theorem 4.8 (`\label{thm:rescaleddsuprank}`,
`sections/distributional-superiority.tex:118-122`) and Equation `(4.2)`
(`\label{eqn:quantile of zeta in terms of eta and psi}`) rely in Appendix B.3
(`sections/appendix/proofs.tex:342, 376`) on substituting `F_{\psi_h^\pi(t, x, a)}^{-1}(\tau) =
F_{\zeta_h^\pi(t, x, a)}^{-1}(\tau) - F_{\eta^\pi(t, x)}^{-1}(\tau)`. Because `\psi_h^\pi(t, x, a)`
is the pushforward `(F_{\zeta_h^\pi(t, x, a)}^{-1} - F_{\eta^\pi(t, x)}^{-1})_\# \mathcal{U}(0, 1)`,
its quantile function is the monotone rearrangement of `F_{\zeta_h^\pi(t, x, a)}^{-1} -
F_{\eta^\pi(t, x)}^{-1}`, which agrees almost everywhere on `(0, 1)` with that difference when
`\tau \mapsto F_{\zeta_h^\pi(t, x, a)}^{-1}(\tau) - F_{\eta^\pi(t, x)}^{-1}(\tau)` is nondecreasing
on `(0, 1)` (dispersive ordering). While the statements of Theorems 4.5 and 4.6 hold
unconditionally via `wassersteinDist_rescaledSuperiorityDist_dirac_zero` and
`wassersteinDist_rescaledSuperiorityDist_le_add`, Theorem 4.8 requires dispersive monotonicity in
general: we prove the sharp statement under dispersive monotonicity, the unconditional risk-neutral
statement for `\beta = \mathcal{U}(0, 1)` (`\alpha = 1`), and a counterexample
(`cvar_half_argmax_rescaledSuperiorityDist_ne`, plus an elliptic MDP counterexample in
`ErrataExamples.lean`) for `\alpha = 1 / 2` CVaR where the greedy action set is reversed.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_11022

/-! ### Section 3.1: Distributional Action Gaps -/

/-- The `d`-action gap `\mathrm{Gap}_d(\mu, t, x) = \min_{a_1 \neq a_2} d(\mu(t, x, a_1),
\mu(t, x, a_2))` over distinct pairs of actions (and `0` when fewer than two actions exist). -/
noncomputable def distActionGap {T X A : Type*} [Fintype A]
    (d : Measure ℝ → Measure ℝ → ℝ) (μ : T → X → A → Measure ℝ) (t : T) (x : X) : ℝ :=
  if hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty then
    Finset.univ.offDiag.inf' hA (fun p ↦ d (μ t x p.1) (μ t x p.2))
  else 0

theorem distActionGap_def {T X A : Type*} [Fintype A]
    (d : Measure ℝ → Measure ℝ → ℝ) (μ : T → X → A → Measure ℝ) (t : T) (x : X) :
    distActionGap d μ t x =
      if hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty then
        Finset.univ.offDiag.inf' hA (fun p ↦ d (μ t x p.1) (μ t x p.2))
      else 0 := (rfl)

/-- The scalar action gap `\mathrm{Gap}(Q, t, x) = \min_{a_1 \neq a_2} |Q(t, x, a_1) -
Q(t, x, a_2)|` over distinct pairs of actions. -/
noncomputable def scalarActionGap {T X A : Type*} [Fintype A]
    (Q : T → X → A → ℝ) (t : T) (x : X) : ℝ :=
  if hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty then
    Finset.univ.offDiag.inf' hA (fun p ↦ |Q t x p.1 - Q t x p.2|)
  else 0

theorem scalarActionGap_def {T X A : Type*} [Fintype A]
    (Q : T → X → A → ℝ) (t : T) (x : X) :
    scalarActionGap Q t x =
      if hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty then
        Finset.univ.offDiag.inf' hA (fun p ↦ |Q t x p.1 - Q t x p.2|)
      else 0 := (rfl)

/-- The `d`-action gap is nonnegative whenever `d` is nonnegative on distinct action pairs. -/
theorem distActionGap_nonneg {T X A : Type*} [Fintype A]
    {d : Measure ℝ → Measure ℝ → ℝ} {μ : T → X → A → Measure ℝ} {t : T} {x : X}
    (hd : ∀ a₁ a₂ : A, a₁ ≠ a₂ → 0 ≤ d (μ t x a₁) (μ t x a₂)) :
    0 ≤ distActionGap d μ t x := by
  rw [distActionGap_def]
  split_ifs with hA
  · exact Finset.le_inf' hA _ fun p hp ↦ hd p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  · exact le_rfl

/-- The scalar action gap is always nonnegative. -/
theorem scalarActionGap_nonneg {T X A : Type*} [Fintype A]
    (Q : T → X → A → ℝ) (t : T) (x : X) :
    0 ≤ scalarActionGap Q t x := by
  rw [scalarActionGap_def]
  split_ifs with hA
  · exact Finset.le_inf' hA _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- For any two distinct actions `a₁ ≠ a₂`, `distActionGap d μ t x ≤ d (μ t x a₁) (μ t x a₂)`. -/
theorem distActionGap_le {T X A : Type*} [Fintype A]
    (d : Measure ℝ → Measure ℝ → ℝ) (μ : T → X → A → Measure ℝ) (t : T) (x : X)
    {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    distActionGap d μ t x ≤ d (μ t x a₁) (μ t x a₂) := by
  have hmem : (a₁, a₂) ∈ (Finset.univ.offDiag : Finset (A × A)) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  have hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty := ⟨(a₁, a₂), hmem⟩
  rw [distActionGap_def]
  split_ifs
  exact Finset.inf'_le (fun p : A × A ↦ d (μ t x p.1) (μ t x p.2)) hmem

/-- Pointwise comparison of distances transfers to `distActionGap`. -/
theorem distActionGap_mono {T X A : Type*} [Fintype A]
    {d₁ d₂ : Measure ℝ → Measure ℝ → ℝ} {μ₁ μ₂ : T → X → A → Measure ℝ} {t : T} {x : X}
    (h : ∀ a₁ a₂ : A, a₁ ≠ a₂ → d₁ (μ₁ t x a₁) (μ₁ t x a₂) ≤ d₂ (μ₂ t x a₁) (μ₂ t x a₂)) :
    distActionGap d₁ μ₁ t x ≤ distActionGap d₂ μ₂ t x := by
  rw [distActionGap_def, distActionGap_def]
  split_ifs with hA
  · exact Finset.le_inf' hA _ fun p hp ↦
      (Finset.inf'_le _ hp).trans (h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
  · exact le_rfl

/-- For `A = Fin 2`, `distActionGap` is the minimum of `d (μ t x 0) (μ t x 1)` and
`d (μ t x 1) (μ t x 0)`. -/
theorem distActionGap_fin_two_eq_min {T X : Type*}
    (d : Measure ℝ → Measure ℝ → ℝ) (μ : T → X → Fin 2 → Measure ℝ) (t : T) (x : X) :
    distActionGap d μ t x = min (d (μ t x 0) (μ t x 1)) (d (μ t x 1) (μ t x 0)) := by
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ (Finset.univ.offDiag : Finset (Fin 2 × Fin 2)) := by
    decide
  have hA : (Finset.univ.offDiag : Finset (Fin 2 × Fin 2)).Nonempty := ⟨(0, 1), h01⟩
  apply le_antisymm
  · exact le_min (distActionGap_le d μ t x (by decide)) (distActionGap_le d μ t x (by decide))
  · rw [distActionGap_def]
    split_ifs
    refine Finset.le_inf' hA _ fun p hp ↦ ?_
    fin_cases p <;> simp_all

/-- For `A = Fin 2` and symmetric `d`, `distActionGap d μ t x = d (μ t x 0) (μ t x 1)`. -/
theorem distActionGap_fin_two {T X : Type*}
    (d : Measure ℝ → Measure ℝ → ℝ) (μ : T → X → Fin 2 → Measure ℝ) (t : T) (x : X)
    (hsym : d (μ t x 1) (μ t x 0) = d (μ t x 0) (μ t x 1)) :
    distActionGap d μ t x = d (μ t x 0) (μ t x 1) := by
  rw [distActionGap_fin_two_eq_min, hsym, min_self]

/-- For `A = Fin 2`, `scalarActionGap Q t x = |Q t x 0 - Q t x 1|`. -/
theorem scalarActionGap_fin_two {T X : Type*}
    (Q : T → X → Fin 2 → ℝ) (t : T) (x : X) :
    scalarActionGap Q t x = |Q t x 0 - Q t x 1| := by
  have heq : scalarActionGap Q t x =
      distActionGap (fun μ₁ μ₂ ↦ |(∫ z, z ∂μ₁) - (∫ w, w ∂μ₂)|)
        (fun t' x' a ↦ Measure.dirac (Q t' x' a)) t x := by
    simp only [scalarActionGap_def, distActionGap_def, integral_dirac]
  rw [heq, distActionGap_fin_two] <;> simp [abs_sub_comm]

/-! ### Unsuitability of Total Variation Distance -/

/-- The total variation distance `\sup_{s \subseteq \mathbb{R}} |\mu(s) - \nu(s)|`. -/
noncomputable def tvMetric (μ ν : Measure ℝ) : ℝ :=
  ⨆ s : Set ℝ, |μ.real s - ν.real s|

theorem tvMetric_def (μ ν : Measure ℝ) :
    tvMetric μ ν = ⨆ s : Set ℝ, |μ.real s - ν.real s| := (rfl)

theorem tvMetric_comm (μ ν : Measure ℝ) : tvMetric μ ν = tvMetric ν μ := by
  simp only [tvMetric_def, abs_sub_comm]

private theorem abs_measureReal_sub_le_one (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set ℝ) :
    |μ.real s - ν.real s| ≤ 1 :=
  abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ) (s := s),
    measureReal_le_one (μ := ν) (s := s)],
    by linarith [measureReal_nonneg (μ := ν) (s := s),
      measureReal_le_one (μ := μ) (s := s)]⟩

/-- For any `h ≠ 0`, `tvMetric (Measure.dirac h) (Measure.dirac 0) = 1`. -/
theorem tvMetric_dirac_ne_zero {h : ℝ} (hh : h ≠ 0) :
    tvMetric (Measure.dirac h) (Measure.dirac 0) = 1 := by
  rw [tvMetric_def]
  apply le_antisymm
  · exact ciSup_le fun s ↦ abs_measureReal_sub_le_one (Measure.dirac h) (Measure.dirac 0) s
  · have hbdd : BddAbove (Set.range fun s : Set ℝ ↦
        |(Measure.dirac h).real s - (Measure.dirac 0).real s|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact abs_measureReal_sub_le_one (Measure.dirac h) (Measure.dirac 0) s
    have hval : |(Measure.dirac h).real {h} - (Measure.dirac 0).real {h}| = 1 := by
      simp [measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton h), hh.symm]
    exact hval ▸ le_ciSup hbdd ({h} : Set ℝ)

/-- Two-action deterministic return distribution family `\zeta_h(t, x, 0) = \delta_h`,
`\zeta_h(t, x, 1) = \delta_0`. -/
noncomputable def twoActionDiracFamily {T X : Type*} (h : ℝ) (_ : T) (_ : X) (a : Fin 2) :
    Measure ℝ :=
  if a = 0 then Measure.dirac h else Measure.dirac 0

/-- Expected return family `Q_h(t, x, a) = \int z\,\zeta_h(t, x, a)(\mathrm{d}z)`. -/
noncomputable def twoActionExpectedReturn {T X : Type*} (h : ℝ) (t : T) (x : X) (a : Fin 2) : ℝ :=
  ∫ z, z ∂(twoActionDiracFamily h t x a)

/-- For every `h > 0`, the total variation action gap of `twoActionDiracFamily h` is `1`,
whereas the expected-return scalar action gap is `h`. -/
theorem distActionGap_tvMetric_twoActionDiracFamily {T X : Type*} {h : ℝ} (hh : 0 < h)
    (t : T) (x : X) :
    distActionGap tvMetric (twoActionDiracFamily h) t x = 1 ∧
      scalarActionGap (twoActionExpectedReturn h) t x = h := by
  refine ⟨?_, ?_⟩
  · rw [distActionGap_fin_two tvMetric (twoActionDiracFamily h) t x (tvMetric_comm _ _)]
    exact tvMetric_dirac_ne_zero hh.ne'
  · rw [scalarActionGap_fin_two]
    simp [twoActionExpectedReturn, twoActionDiracFamily, abs_of_pos hh]

/-- As `h \downarrow 0`, the total variation action gap converges to `1` while the scalar
expected-return action gap converges to `0`. -/
theorem tendsto_tvActionGap_ne_scalarActionGap {T X : Type*} (t : T) (x : X) :
    Tendsto (fun h : ℝ ↦ distActionGap tvMetric (twoActionDiracFamily h) t x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦ scalarActionGap (twoActionExpectedReturn h) t x) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨tendsto_const_nhds.congr' ?_,
    (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (distActionGap_tvMetric_twoActionDiracFamily hh t x).1.symm
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (distActionGap_tvMetric_twoActionDiracFamily hh t x).2.symm

/-! ### Section 3.1: Couplings and Wasserstein Distance -/

/-- The set `\Pi(\mu, \nu)` of couplings of two real measures `\mu` and `\nu`. -/
def couplings (μ ν : Measure ℝ) : Set (Measure (ℝ × ℝ)) :=
  {κ | TauCeti.IsCoupling κ μ ν}

@[simp, grind =]
theorem mem_couplings_iff (κ : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) :
    κ ∈ couplings μ ν ↔ TauCeti.IsCoupling κ μ ν := Iff.rfl

theorem prod_mem_couplings (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.prod ν ∈ couplings μ ν :=
  TauCeti.isCoupling_prod μ ν

theorem couplings_nonempty (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (couplings μ ν).Nonempty :=
  ⟨μ.prod ν, prod_mem_couplings μ ν⟩

theorem diagonalCoupling_mem_couplings (μ : Measure ℝ) :
    μ.diagonalCoupling ∈ couplings μ μ :=
  μ.isCoupling_diagonalCoupling

theorem quantileCoupling_mem_couplings (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.quantileCoupling ν ∈ couplings μ ν :=
  μ.isCoupling_quantileCoupling ν

/-- The real-valued `p`-Wasserstein distance `W_p(\mu, \nu)` between two measures on
`\mathbb{R}`. -/
noncomputable def wassersteinDist (p : ℝ) (μ ν : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal

theorem wassersteinDist_def (p : ℝ) (μ ν : Measure ℝ) :
    wassersteinDist p μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal := (rfl)

/-- A coupling `\kappa` of `\mu` and `\nu` is `W_p`-optimal if its `L^p(\kappa)` ground-distance
seminorm attains `W_p(\mu, \nu)`. -/
def IsWpOptimalCoupling (p : ℝ) (κ : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) : Prop :=
  TauCeti.IsCoupling κ μ ν ∧
    eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) (ENNReal.ofReal p) κ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν

theorem isWpOptimalCoupling_def (p : ℝ) (κ : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) :
    IsWpOptimalCoupling p κ μ ν ↔
      TauCeti.IsCoupling κ μ ν ∧
        eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) (ENNReal.ofReal p) κ =
          TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := Iff.rfl

/-- The `W_p` distributional action gap `\mathrm{Gap}_p(\mu, t, x)` of a family `\mu`. -/
noncomputable def wpActionGap {T X A : Type*} [Fintype A]
    (p : ℝ) (μ : T → X → A → Measure ℝ) (t : T) (x : X) : ℝ :=
  distActionGap (wassersteinDist p) μ t x

theorem wpActionGap_def {T X A : Type*} [Fintype A]
    (p : ℝ) (μ : T → X → A → Measure ℝ) (t : T) (x : X) :
    wpActionGap p μ t x = distActionGap (wassersteinDist p) μ t x := (rfl)

@[simp]
theorem wassersteinDist_nonneg (p : ℝ) (μ ν : Measure ℝ) :
    0 ≤ wassersteinDist p μ ν :=
  ENNReal.toReal_nonneg

@[simp]
theorem wassersteinDist_self (p : ℝ) (μ : Measure ℝ) :
    wassersteinDist p μ μ = 0 := by
  simp [wassersteinDist_def]

theorem wassersteinDist_comm (p : ℝ) (μ ν : Measure ℝ) :
    wassersteinDist p μ ν = wassersteinDist p ν μ := by
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_comm measurable_edist, wassersteinDist_def]

theorem wpActionGap_nonneg {T X A : Type*} [Fintype A]
    (p : ℝ) (μ : T → X → A → Measure ℝ) (t : T) (x : X) :
    0 ≤ wpActionGap p μ t x :=
  distActionGap_nonneg fun _ _ _ ↦ wassersteinDist_nonneg p _ _

theorem wassersteinEDist_ne_top_of_hasFiniteMoment {p : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).mp hν

/-- Triangle inequality for `wassersteinDist p` on finite-`p`-moment probability measures
(`1 \le p`). -/
theorem wassersteinDist_triangle {p : ℝ} (hp : 1 ≤ p) {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    (hρ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ρ) :
    wassersteinDist p μ ρ ≤ wassersteinDist p μ ν + wassersteinDist p ν ρ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  have h1 := wassersteinEDist_ne_top_of_hasFiniteMoment hμ hν
  have h2 := wassersteinEDist_ne_top_of_hasFiniteMoment hν hρ
  rw [wassersteinDist_def, wassersteinDist_def, wassersteinDist_def, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist hp1 μ ν ρ)

/-- Monotonicity of `wassersteinDist p μ ν` in the exponent `p`. -/
theorem wassersteinDist_mono_exponent {p q : ℝ} (hpq : p ≤ q) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal q) ν) :
    wassersteinDist p μ ν ≤ wassersteinDist q μ ν :=
  ENNReal.toReal_mono (wassersteinEDist_ne_top_of_hasFiniteMoment hμ hν)
    (TauCeti.wassersteinEDist_mono_exponent (ENNReal.ofReal_le_ofReal hpq) μ ν)

/-- One-dimensional quantile representation of `wassersteinEDist` for `1 \le p`. -/
theorem wassersteinEDist_eq_eLpNorm_quantile_sub_of_one_le {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν =
      eLpNorm (fun τ ↦ μ.quantile τ - ν.quantile τ) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub
    (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp) μ ν

/-- One-dimensional quantile representation of `wassersteinDist p` for `1 \le p`. -/
theorem wassersteinDist_eq_toReal_eLpNorm_quantile_sub {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinDist p μ ν =
      (eLpNorm (fun τ ↦ μ.quantile τ - ν.quantile τ) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal := by
  rw [wassersteinDist_def, wassersteinEDist_eq_eLpNorm_quantile_sub_of_one_le hp]

/-- For every `1 \le p` and probability measures `\mu, \nu` on `\mathbb{R}`, the monotone quantile
coupling `\mu.\mathrm{quantileCoupling}\,\nu` is a `W_p`-optimal coupling. -/
theorem isWpOptimalCoupling_quantileCoupling {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsWpOptimalCoupling p (μ.quantileCoupling ν) μ ν :=
  ⟨μ.isCoupling_quantileCoupling ν,
    (TauCeti.eLpNorm_edist_quantileCoupling (ENNReal.ofReal p) μ ν).trans
      (wassersteinEDist_eq_eLpNorm_quantile_sub_of_one_le hp μ ν).symm⟩

/-- For any `0 < p`, `W_p(\delta_{q_1}, \delta_{q_2}) = |q_1 - q_2|`. -/
@[simp]
theorem wassersteinDist_dirac_dirac {p : ℝ} (hp : 0 < p) (q₁ q₂ : ℝ) :
    wassersteinDist p (Measure.dirac q₁) (Measure.dirac q₂) = |q₁ - q₂| := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa [ENNReal.ofReal_eq_zero] using hp
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist, Real.dist_eq,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- When return distributions are Dirac deltas `\zeta(t, x, a) = \delta_{Q(t, x, a)}`, the `W_p`
distributional action gap coincides with the scalar action gap of `Q`. -/
theorem wpActionGap_dirac_eq_scalarActionGap {T X A : Type*} [Fintype A]
    {p : ℝ} (hp : 0 < p) (Q : T → X → A → ℝ) (t : T) (x : X) :
    wpActionGap p (fun t' x' a ↦ Measure.dirac (Q t' x' a)) t x = scalarActionGap Q t x := by
  simp only [wpActionGap_def, distActionGap_def, scalarActionGap_def,
    wassersteinDist_dirac_dirac hp]

/-! ### Proposition 3.4: Lower Bound of `W_p` Action Gaps by Expected-Value Action Gaps -/

/-- For `1 \le p` and probability measures `\mu, \nu` on `\mathbb{R}` with finite `p`-th moments,
`|\int z\,\mu(\mathrm{d}z) - \int w\,\nu(\mathrm{d}w)| \le W_p(\mu, \nu)`. -/
theorem abs_integral_sub_le_wassersteinDist {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    |(∫ z, z ∂μ) - (∫ w, w ∂ν)| ≤ wassersteinDist p μ ν := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  have hqμ : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1) :=
    (μ.integrableOn_quantile_iff).mpr (hμ.memLp_id.integrable hp1)
  have hqν : IntegrableOn ν.quantile (Ioo (0 : ℝ) 1) :=
    (ν.integrableOn_quantile_iff).mpr (hν.memLp_id.integrable hp1)
  have hsub_int : Integrable (fun τ ↦ μ.quantile τ - ν.quantile τ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := hqμ.sub hqν
  have hmean : (∫ z, z ∂μ) - (∫ w, w ∂ν) =
      ∫ τ in Ioo (0 : ℝ) 1, (μ.quantile τ - ν.quantile τ) := by
    rw [← μ.setIntegral_quantile_eq_integral, ← ν.setIntegral_quantile_eq_integral,
      ← integral_sub hqμ hqν]
  have hW1 : ∫ τ in Ioo (0 : ℝ) 1, |μ.quantile τ - ν.quantile τ| = wassersteinDist 1 μ ν := by
    have heLp : eLpNorm (fun τ ↦ μ.quantile τ - ν.quantile τ) 1
        (volume.restrict (Ioo (0 : ℝ) 1)) =
        ENNReal.ofReal (∫ τ in Ioo (0 : ℝ) 1, ‖μ.quantile τ - ν.quantile τ‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int]
    rw [wassersteinDist_def, ENNReal.ofReal_one,
      TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub le_rfl μ ν, heLp,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rfl
  calc |(∫ z, z ∂μ) - (∫ w, w ∂ν)|
      = |∫ τ in Ioo (0 : ℝ) 1, (μ.quantile τ - ν.quantile τ)| := by rw [hmean]
    _ ≤ ∫ τ in Ioo (0 : ℝ) 1, |μ.quantile τ - ν.quantile τ| :=
        abs_integral_le_integral_abs
    _ = wassersteinDist 1 μ ν := hW1
    _ ≤ wassersteinDist p μ ν := wassersteinDist_mono_exponent hp hμ hν

theorem distActionGap_mean_le_wpActionGap {T X A : Type*} [Fintype A]
    {p : ℝ} (hp : 1 ≤ p) (ζ : T → X → A → Measure ℝ) (t : T) (x : X)
    [∀ a, IsProbabilityMeasure (ζ t x a)]
    (hmom : ∀ a, TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ζ t x a)) :
    distActionGap (fun μ₁ μ₂ ↦ |(∫ z, z ∂μ₁) - (∫ w, w ∂μ₂)|) ζ t x ≤ wpActionGap p ζ t x := by
  rw [wpActionGap_def]
  exact distActionGap_mono fun a₁ a₂ _ ↦ abs_integral_sub_le_wassersteinDist hp (hmom a₁) (hmom a₂)

/-- For any family `\zeta` of probability distributions on `\mathbb{R}` with finite `p`-th moments
(`1 \le p`), `\mathrm{Gap}(Q_h^\pi, t, x) \le \mathrm{Gap}_p(\zeta_h^\pi, t, x)`. -/
theorem scalarActionGap_le_wpActionGap {T X A : Type*} [Fintype A]
    {p : ℝ} (hp : 1 ≤ p) (ζ : T → X → A → Measure ℝ) (t : T) (x : X)
    [∀ a, IsProbabilityMeasure (ζ t x a)]
    (hmom : ∀ a, TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ζ t x a)) :
    scalarActionGap (fun t' x' a ↦ ∫ z, z ∂(ζ t' x' a)) t x ≤ wpActionGap p ζ t x := by
  have heq : scalarActionGap (fun t' x' a ↦ ∫ z, z ∂(ζ t' x' a)) t x =
      distActionGap (fun μ₁ μ₂ ↦ |(∫ z, z ∂μ₁) - (∫ w, w ∂μ₂)|) ζ t x := by
    simp only [scalarActionGap_def, distActionGap_def]
  rw [heq]
  exact distActionGap_mean_le_wpActionGap hp ζ t x hmom

/-! ### Section 4: Coupled Difference Representations, Example 4.2, and Uniqueness -/

/-- The coordinate difference map `\mathrm{diff}(z, w) = z - w`. -/
def diffMap (z : ℝ × ℝ) : ℝ := z.1 - z.2

@[simp, grind =]
theorem diffMap_apply (z : ℝ × ℝ) : diffMap z = z.1 - z.2 := (rfl)

@[fun_prop]
theorem measurable_diffMap : Measurable diffMap := measurable_fst.sub measurable_snd

@[fun_prop]
theorem continuous_diffMap : Continuous diffMap := continuous_fst.sub continuous_snd

/-- The set `\Delta(\mu, \nu)` of coupled difference representations (CDRs) of `\mu` and `\nu`. -/
def coupledDiffReps (μ ν : Measure ℝ) : Set (Measure ℝ) :=
  {ψ | ∃ κ ∈ couplings μ ν, ψ = κ.map diffMap}

@[simp, grind =]
theorem mem_coupledDiffReps_iff (ψ μ ν : Measure ℝ) :
    ψ ∈ coupledDiffReps μ ν ↔ ∃ κ ∈ couplings μ ν, ψ = κ.map diffMap := Iff.rfl

theorem isProbabilityMeasure_of_mem_coupledDiffReps {ψ μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hψ : ψ ∈ coupledDiffReps μ ν) :
    IsProbabilityMeasure ψ := by
  rcases hψ with ⟨κ, hκ, rfl⟩
  have : IsProbabilityMeasure κ := hκ.isProbabilityMeasure
  exact ⟨by rw [Measure.map_apply measurable_diffMap MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- If `\mu` and `\nu` have integrable identity, then every `\psi \in \Delta(\mu, \nu)` has
integrable identity. -/
theorem integrable_id_of_mem_coupledDiffReps {ψ μ ν : Measure ℝ}
    (hμ : Integrable id μ) (hν : Integrable id ν) (hψ : ψ ∈ coupledDiffReps μ ν) :
    Integrable id ψ := by
  rcases hψ with ⟨κ, hκ, rfl⟩
  rw [integrable_map_measure aestronglyMeasurable_id measurable_diffMap.aemeasurable]
  exact (hκ.integrable_comp_fst hμ).sub (hκ.integrable_comp_snd hν)

/-- The mean of every `\psi \in \Delta(\mu, \nu)` is
`(\int z\,\mu(\mathrm{d}z)) - (\int w\,\nu(\mathrm{d}w))`. -/
theorem integral_id_of_mem_coupledDiffReps {ψ μ ν : Measure ℝ}
    (hμ : Integrable id μ) (hν : Integrable id ν) (hψ : ψ ∈ coupledDiffReps μ ν) :
    ∫ r, r ∂ψ = (∫ z, z ∂μ) - (∫ w, w ∂ν) := by
  rcases hψ with ⟨κ, hκ, rfl⟩
  rw [integral_map (f := fun r ↦ r) measurable_diffMap.aemeasurable aestronglyMeasurable_id]
  have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1) κ := hκ.integrable_comp_fst hμ
  have h2 : Integrable (fun z : ℝ × ℝ ↦ z.2) κ := hκ.integrable_comp_snd hν
  change ∫ z, (z.1 - z.2) ∂κ = (∫ z, z ∂μ) - (∫ w, w ∂ν)
  rw [integral_sub h1 h2, hκ.integral_comp_fst (f := fun x ↦ x) aestronglyMeasurable_id,
    hκ.integral_comp_snd (f := fun x ↦ x) aestronglyMeasurable_id]

/-- Every coupled difference representation `\psi \in \Delta(\mu, \mu)` has mean `0`. -/
theorem integral_id_of_mem_coupledDiffReps_self {ψ μ : Measure ℝ}
    (hμ : Integrable id μ) (hψ : ψ ∈ coupledDiffReps μ μ) :
    ∫ r, r ∂ψ = 0 := by
  rw [integral_id_of_mem_coupledDiffReps hμ hμ hψ, sub_self]

/-- The independent coupled difference representation `\iota(\mu, \nu) =
\mathrm{diff}_\#(\mu \otimes \nu)`. -/
noncomputable def indepCDR (μ ν : Measure ℝ) : Measure ℝ := (μ.prod ν).map diffMap

theorem indepCDR_def (μ ν : Measure ℝ) : indepCDR μ ν = (μ.prod ν).map diffMap := (rfl)

theorem indepCDR_mem_coupledDiffReps (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    indepCDR μ ν ∈ coupledDiffReps μ ν :=
  ⟨μ.prod ν, prod_mem_couplings μ ν, rfl⟩

instance instIsProbabilityMeasureIndepCDR (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (indepCDR μ ν) :=
  isProbabilityMeasure_of_mem_coupledDiffReps (indepCDR_mem_coupledDiffReps μ ν)

/-- For square-integrable probability measures `\mu, \nu`,
`\mathrm{Var}(\mathrm{indepCDR}\,\mu\,\nu) = \mathrm{Var}(\mu) + \mathrm{Var}(\nu)`. -/
theorem variance_indepCDR (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Var[id; indepCDR μ ν] = Var[id; μ] + Var[id; ν] := by
  rw [indepCDR_def, variance_id_map measurable_diffMap.aemeasurable]
  have hneg : MemLp (fun y : ℝ ↦ -y) 2 ν := hν.neg
  have hdiff : (diffMap : ℝ × ℝ → ℝ) = fun p : ℝ × ℝ ↦ id p.1 + (-p.2) := by
    ext p
    simp [diffMap_apply, sub_eq_add_neg]
  rw [hdiff, variance_add_prod hμ hneg, variance_fun_neg]
  rfl

/-- When both marginals equal `\mu`, `\mathrm{Var}(\mathrm{indepCDR}\,\mu\,\mu) =
2\,\mathrm{Var}(\mu)`. -/
theorem variance_indepCDR_self (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    Var[id; indepCDR μ μ] = 2 * Var[id; μ] := by
  rw [variance_indepCDR μ μ hμ hμ, two_mul]

/-- `\mathrm{Var}(\mathrm{indepCDR}\,\mu\,\mu) = 0 \iff \mathrm{Var}(\mu) = 0`. -/
theorem variance_indepCDR_self_eq_zero_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    Var[id; indepCDR μ μ] = 0 ↔ Var[id; μ] = 0 := by
  rw [variance_indepCDR_self μ hμ, mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- A coupling `\kappa \in \Pi(\mu, \mu)` equals `\mu.\mathrm{diagonalCoupling}` if and only if
`\kappa` is concentrated on `\{z = w\}`. -/
theorem eq_diagonalCoupling_iff_ae_eq {μ : Measure ℝ} {κ : Measure (ℝ × ℝ)}
    (hκ : κ ∈ couplings μ μ) :
    κ = μ.diagonalCoupling ↔ ∀ᵐ z ∂κ, z.1 = z.2 := by
  have hdiag : μ.diagonalCoupling = TauCeti.graphPlan id κ.fst := by
    rw [hκ.fst_eq, TauCeti.graphPlan_def, ← μ.measurePreserving_diagonal.map_eq]
    rfl
  rw [hdiag, TauCeti.eq_graphPlan_iff aemeasurable_id]
  exact ⟨fun h ↦ h.mono fun _ hz ↦ hz.symm, fun h ↦ h.mono fun _ hz ↦ hz.symm⟩

/-- For any measure `\mu` on `\mathbb{R}` and `1 \le p`, `\kappa_\mu = (\mathrm{id},
\mathrm{id})_\# \mu` is the unique `W_p`-optimal coupling in `\Pi(\mu, \mu)`. -/
theorem isWpOptimalCoupling_self_iff_eq_diagonalCoupling {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure ℝ} {κ : Measure (ℝ × ℝ)} (hκ : κ ∈ couplings μ μ) :
    IsWpOptimalCoupling p κ μ μ ↔ κ = μ.diagonalCoupling := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using (zero_lt_one.trans_le hp)
  have hκ' : TauCeti.IsCoupling κ μ μ := hκ
  rw [isWpOptimalCoupling_def, and_iff_right hκ', TauCeti.wassersteinEDist_self,
    eLpNorm_eq_zero_iff hp0, eq_diagonalCoupling_iff_ae_eq hκ]
  exact ⟨fun h ↦ h.mono fun _ hz ↦ edist_eq_zero.mp hz,
    fun h ↦ h.mono fun _ hz ↦ edist_eq_zero.mpr hz⟩

@[simp]
theorem map_diffMap_diagonalCoupling (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.diagonalCoupling.map diffMap = Measure.dirac 0 := by
  have hdiag : Measurable fun x : ℝ ↦ (x, x) := measurable_id.prodMk measurable_id
  rw [← μ.measurePreserving_diagonal.map_eq, Measure.map_map measurable_diffMap hdiag]
  have hzero : diffMap ∘ (fun x : ℝ ↦ (x, x)) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x
    simp [diffMap_apply]
  rw [hzero, Measure.map_const, measure_univ, one_smul]

/-- For `\kappa \in \Pi(\mu, \mu)`, `\mathrm{diff}_\# \kappa = \delta_0 \iff
\kappa = \mu.\mathrm{diagonalCoupling}`. -/
theorem map_diffMap_eq_dirac_zero_iff_eq_diagonalCoupling {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {κ : Measure (ℝ × ℝ)} (hκ : κ ∈ couplings μ μ) :
    κ.map diffMap = Measure.dirac 0 ↔ κ = μ.diagonalCoupling := by
  refine ⟨fun hmap ↦ ?_, fun h ↦ h ▸ map_diffMap_diagonalCoupling μ⟩
  rw [eq_diagonalCoupling_iff_ae_eq hκ, ae_iff]
  have hpre : {z : ℝ × ℝ | ¬z.1 = z.2} = diffMap ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext z
    simp [diffMap_apply, sub_eq_zero]
  rw [hpre, ← Measure.map_apply measurable_diffMap (measurableSet_singleton 0).compl, hmap,
    Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
  simp

/-- For `\kappa \in \Pi(\mu, \mu)` and `1 \le p`, `\mathrm{diff}_\# \kappa = \delta_0` if and only
if `\kappa` is a `W_p`-optimal coupling. -/
theorem map_diffMap_eq_dirac_zero_iff_isWpOptimalCoupling {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : Measure (ℝ × ℝ)} (hκ : κ ∈ couplings μ μ) :
    κ.map diffMap = Measure.dirac 0 ↔ IsWpOptimalCoupling p κ μ μ :=
  (map_diffMap_eq_dirac_zero_iff_eq_diagonalCoupling hκ).trans
    (isWpOptimalCoupling_self_iff_eq_diagonalCoupling hp hκ).symm

/-- For any probability measure `\mu` on `\mathbb{R}`, `(\mathrm{id}, \mathrm{id})_\# \mu =
(F_\mu^{-1}, F_\mu^{-1})_\# \mathcal{U}(0, 1)`. -/
theorem diagonalCoupling_eq_quantileCoupling (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.diagonalCoupling = μ.quantileCoupling μ :=
  ((isWpOptimalCoupling_self_iff_eq_diagonalCoupling le_rfl
    (quantileCoupling_mem_couplings μ μ)).mp
    (isWpOptimalCoupling_quantileCoupling le_rfl μ μ)).symm

/-! ### Section 4 & 4.1: Distributional Superiority and `q`-Rescaled Superiority -/

/-- The uniform probability distribution `\mathcal{U}(0, 1)` on `(0, 1)`. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

theorem unitUniform_def : unitUniform = volume.restrict (Set.Ioo (0 : ℝ) 1) := (rfl)

instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform := by
  rw [unitUniform_def]
  exact ⟨by simp⟩

/-- The superiority distribution
`\psi_h^\pi = (F_\zeta^{-1} - F_\eta^{-1})_\# \mathcal{U}(0, 1)`. -/
noncomputable def superiorityDist (ζ η : Measure ℝ) : Measure ℝ :=
  unitUniform.map (fun τ ↦ ζ.quantile τ - η.quantile τ)

theorem superiorityDist_def (ζ η : Measure ℝ) :
    superiorityDist ζ η = unitUniform.map (fun τ ↦ ζ.quantile τ - η.quantile τ) := (rfl)

instance instIsProbabilityMeasureSuperiorityDist (ζ η : Measure ℝ) :
    IsProbabilityMeasure (superiorityDist ζ η) := by
  rw [superiorityDist_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The `q`-rescaled superiority distribution
`\psi_{h, q}^\pi = (h^{-q}\mathrm{id})_\# \psi_h^\pi`. -/
noncomputable def rescaledSuperiorityDist (h q : ℝ) (ζ η : Measure ℝ) : Measure ℝ :=
  (superiorityDist ζ η).map (fun r ↦ h ^ (-q) * r)

theorem rescaledSuperiorityDist_def (h q : ℝ) (ζ η : Measure ℝ) :
    rescaledSuperiorityDist h q ζ η = (superiorityDist ζ η).map (fun r ↦ h ^ (-q) * r) := (rfl)

instance instIsProbabilityMeasureRescaledSuperiorityDist (h q : ℝ) (ζ η : Measure ℝ) :
    IsProbabilityMeasure (rescaledSuperiorityDist h q ζ η) := by
  rw [rescaledSuperiorityDist_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem superiorityDist_eq_map_quantileCoupling (ζ η : Measure ℝ) :
    superiorityDist ζ η = (ζ.quantileCoupling η).map diffMap := by
  rw [superiorityDist_def, unitUniform_def, Measure.quantileCoupling_def,
    Measure.map_map measurable_diffMap (by fun_prop)]
  rfl

/-- `\mathrm{superiorityDist}\,\zeta\,\eta` is a coupled difference representation of `\zeta` and
`\eta`. -/
theorem superiorityDist_mem_coupledDiffReps (ζ η : Measure ℝ)
    [IsProbabilityMeasure ζ] [IsProbabilityMeasure η] :
    superiorityDist ζ η ∈ coupledDiffReps ζ η :=
  ⟨ζ.quantileCoupling η, quantileCoupling_mem_couplings ζ η,
    superiorityDist_eq_map_quantileCoupling ζ η⟩

/-- `\mathrm{superiorityDist}\,\eta\,\eta = \delta_0`: the superiority of any distribution against
itself is deterministic zero. -/
@[simp]
theorem superiorityDist_self (η : Measure ℝ) :
    superiorityDist η η = Measure.dirac 0 := by
  simp only [superiorityDist_def, sub_self, Measure.map_const, measure_univ, one_smul]

@[simp]
theorem rescaledSuperiorityDist_self (h q : ℝ) (η : Measure ℝ) :
    rescaledSuperiorityDist h q η η = Measure.dirac 0 := by
  rw [rescaledSuperiorityDist_def, superiorityDist_self,
    Measure.map_dirac' (measurable_const_mul _), mul_zero]

theorem integral_superiorityDist {ζ η : Measure ℝ}
    [IsProbabilityMeasure ζ] [IsProbabilityMeasure η]
    (hζ : Integrable id ζ) (hη : Integrable id η) :
    ∫ r, r ∂(superiorityDist ζ η) = (∫ z, z ∂ζ) - (∫ w, w ∂η) :=
  integral_id_of_mem_coupledDiffReps hζ hη (superiorityDist_mem_coupledDiffReps ζ η)

theorem integral_rescaledSuperiorityDist (h q : ℝ) {ζ η : Measure ℝ}
    [IsProbabilityMeasure ζ] [IsProbabilityMeasure η]
    (hζ : Integrable id ζ) (hη : Integrable id η) :
    ∫ r, r ∂(rescaledSuperiorityDist h q ζ η) = h ^ (-q) * ((∫ z, z ∂ζ) - (∫ w, w ∂η)) := by
  rw [rescaledSuperiorityDist_def,
    integral_map (f := fun r ↦ r) (measurable_const_mul _).aemeasurable aestronglyMeasurable_id]
  change ∫ r, h ^ (-q) * r ∂(superiorityDist ζ η) = _
  rw [integral_const_mul, integral_superiorityDist hζ hη]

/-- The `p`-th moment (`1 \le p`) of `\mathrm{superiorityDist}\,\zeta\,\eta` equals
`W_p(\zeta, \eta)^p`. -/
theorem lintegral_enorm_rpow_superiorityDist_eq {p : ℝ} (hp : 1 ≤ p)
    (ζ η : Measure ℝ) [IsProbabilityMeasure ζ] [IsProbabilityMeasure η] :
    ∫⁻ r, ‖r‖ₑ ^ p ∂(superiorityDist ζ η) =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) ζ η ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have haes : AEStronglyMeasurable (fun τ ↦ ζ.quantile τ - η.quantile τ)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (ζ.measurable_quantile.sub η.measurable_quantile).aestronglyMeasurable
  have h1 : TauCeti.wassersteinEDist (ENNReal.ofReal p) ζ η ^ p =
      ∫⁻ τ, ‖ζ.quantile τ - η.quantile τ‖ₑ ^ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [wassersteinEDist_eq_eLpNorm_quantile_sub_of_one_le hp ζ η,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top haes,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one]
  rw [h1, superiorityDist_def, unitUniform_def, lintegral_map (by fun_prop) (by fun_prop)]

/-- The superiority distribution minimizes the central absolute `p`-th moment (`1 \le p`) over all
coupled difference representations `\psi \in \Delta(\zeta, \eta)`. -/
theorem lintegral_enorm_rpow_superiorityDist_le {p : ℝ} (hp : 1 ≤ p)
    {ζ η ψ : Measure ℝ} [IsProbabilityMeasure ζ]
    (hψ : ψ ∈ coupledDiffReps ζ η) :
    ∫⁻ r, ‖r‖ₑ ^ p ∂(superiorityDist ζ η) ≤ ∫⁻ r, ‖r‖ₑ ^ p ∂ψ := by
  rcases hψ with ⟨κ, hκ, rfl⟩
  rw [superiorityDist_eq_map_quantileCoupling,
    lintegral_map (by fun_prop) measurable_diffMap,
    lintegral_map (by fun_prop) measurable_diffMap]
  have hcongr : ∀ m : Measure (ℝ × ℝ),
      ∫⁻ z, ‖diffMap z‖ₑ ^ p ∂m = ∫⁻ z, edist z.1 z.2 ^ p ∂m :=
    fun m ↦ lintegral_congr fun z ↦ by rw [diffMap_apply, eDist_eq_eNorm_sub]
  rw [hcongr, hcongr]
  exact TauCeti.lintegral_edist_rpow_quantileCoupling_le hκ hp

/-- For `0 < h` and `\tau \in (0, 1)`,
`F_{\psi_{h, q}}^{-1}(\tau) = h^{-q} F_{\psi_h}^{-1}(\tau)`. -/
theorem quantile_rescaledSuperiorityDist {h : ℝ} (hh : 0 < h) (q : ℝ) (ζ η : Measure ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (rescaledSuperiorityDist h q ζ η).quantile τ =
      h ^ (-q) * (superiorityDist ζ η).quantile τ :=
  Measure.quantile_map_const_mul (Real.rpow_nonneg hh.le (-q)) hτ0 hτ1

/-- Under dispersive monotonicity on `(0, 1)`, `F_{\psi_h}^{-1} = F_\zeta^{-1} - F_\eta^{-1}`
almost everywhere on `(0, 1)`. -/
theorem quantile_superiorityDist_ae_of_monotoneOn {ζ η : Measure ℝ}
    (hmono : MonotoneOn (fun τ ↦ ζ.quantile τ - η.quantile τ) (Set.Ioo 0 1)) :
    (superiorityDist ζ η).quantile =ᵐ[unitUniform] fun τ ↦ ζ.quantile τ - η.quantile τ :=
  Measure.quantile_map_volume_Ioo_ae hmono

/-- Under dispersive monotonicity and `0 < h`,
`F_{\psi_{h, q}}^{-1} = h^{-q}(F_\zeta^{-1} - F_\eta^{-1})` almost everywhere on `(0, 1)`. -/
theorem quantile_rescaledSuperiorityDist_ae_of_monotoneOn {h : ℝ} (hh : 0 < h) (q : ℝ)
    {ζ η : Measure ℝ}
    (hmono : MonotoneOn (fun τ ↦ ζ.quantile τ - η.quantile τ) (Set.Ioo 0 1)) :
    (rescaledSuperiorityDist h q ζ η).quantile =ᵐ[unitUniform]
      fun τ ↦ h ^ (-q) * (ζ.quantile τ - η.quantile τ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    quantile_superiorityDist_ae_of_monotoneOn hmono] with τ hτ hsup
  rw [quantile_rescaledSuperiorityDist hh q ζ η hτ.1 hτ.2, hsup]

@[simp]
theorem quantile_dirac (c : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (Measure.dirac c).quantile τ = c := by
  have hae : ∀ᵐ x ∂(Measure.dirac c), x ∈ ({c} : Set ℝ) := by
    rw [ae_iff]
    simp
  exact mem_singleton_iff.mp (ordConnected_singleton.quantile_mem hae hτ0 hτ1)

theorem monotoneOn_quantile_sub_dirac (ζ : Measure ℝ) (c : ℝ) :
    MonotoneOn (fun τ ↦ ζ.quantile τ - (Measure.dirac c).quantile τ) (Set.Ioo 0 1) := by
  intro s hs t ht hst
  dsimp only
  rw [quantile_dirac c hs.1 hs.2, quantile_dirac c ht.1 ht.2]
  exact sub_le_sub_right (ζ.monotoneOn_quantile hs ht hst) c

/-- Under dispersive monotonicity of `\zeta_1, \zeta_2` with respect to `\eta`, for `1 \le p` and
`0 < h`,
`W_p(\psi_{h, q}(\zeta_1, \eta), \psi_{h, q}(\zeta_2, \eta)) = h^{-q} W_p(\zeta_1, \zeta_2)`
in `\mathbb{R}_{\ge 0}^\infty`. -/
theorem wassersteinEDist_rescaledSuperiorityDist_of_monotoneOn {p h : ℝ} (hp : 1 ≤ p)
    (hh : 0 < h) (q : ℝ) {ζ₁ ζ₂ η : Measure ℝ}
    [IsProbabilityMeasure ζ₁] [IsProbabilityMeasure ζ₂]
    (hmono₁ : MonotoneOn (fun τ ↦ ζ₁.quantile τ - η.quantile τ) (Set.Ioo 0 1))
    (hmono₂ : MonotoneOn (fun τ ↦ ζ₂.quantile τ - η.quantile τ) (Set.Ioo 0 1)) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (rescaledSuperiorityDist h q ζ₁ η) (rescaledSuperiorityDist h q ζ₂ η) =
      ENNReal.ofReal (h ^ (-q)) * TauCeti.wassersteinEDist (ENNReal.ofReal p) ζ₁ ζ₂ := by
  rw [wassersteinEDist_eq_eLpNorm_quantile_sub_of_one_le hp,
    wassersteinEDist_eq_eLpNorm_quantile_sub_of_one_le hp]
  have hcongr : (fun τ ↦ (rescaledSuperiorityDist h q ζ₁ η).quantile τ -
        (rescaledSuperiorityDist h q ζ₂ η).quantile τ) =ᵐ[unitUniform]
      (h ^ (-q)) • (fun τ ↦ ζ₁.quantile τ - ζ₂.quantile τ) := by
    filter_upwards [quantile_rescaledSuperiorityDist_ae_of_monotoneOn hh q hmono₁,
      quantile_rescaledSuperiorityDist_ae_of_monotoneOn hh q hmono₂] with τ h₁ h₂
    change _ = h ^ (-q) * (ζ₁.quantile τ - ζ₂.quantile τ)
    rw [h₁, h₂]
    ring
  rw [← unitUniform_def, eLpNorm_congr_ae hcongr,
    eLpNorm_const_smul (h ^ (-q)) (fun τ ↦ ζ₁.quantile τ - ζ₂.quantile τ),
    Real.eNorm_eq_ofReal (Real.rpow_nonneg hh.le (-q))]

/-- Under dispersive monotonicity of `\zeta_1, \zeta_2` with respect to `\eta`, for `1 \le p` and
`0 < h`,
`W_p(\psi_{h, q}(\zeta_1, \eta), \psi_{h, q}(\zeta_2, \eta)) = h^{-q} W_p(\zeta_1, \zeta_2)`. -/
theorem wassersteinDist_rescaledSuperiorityDist_of_monotoneOn {p h : ℝ} (hp : 1 ≤ p)
    (hh : 0 < h) (q : ℝ) {ζ₁ ζ₂ η : Measure ℝ}
    [IsProbabilityMeasure ζ₁] [IsProbabilityMeasure ζ₂]
    (hmono₁ : MonotoneOn (fun τ ↦ ζ₁.quantile τ - η.quantile τ) (Set.Ioo 0 1))
    (hmono₂ : MonotoneOn (fun τ ↦ ζ₂.quantile τ - η.quantile τ) (Set.Ioo 0 1)) :
    wassersteinDist p (rescaledSuperiorityDist h q ζ₁ η) (rescaledSuperiorityDist h q ζ₂ η) =
      h ^ (-q) * wassersteinDist p ζ₁ ζ₂ := by
  rw [wassersteinDist_def, wassersteinEDist_rescaledSuperiorityDist_of_monotoneOn hp hh q
    hmono₁ hmono₂, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hh.le (-q)),
    wassersteinDist_def]

/-- Under dispersive monotonicity of every action distribution `\zeta(t, x, a)` with respect to
`\eta(t, x)`,
`\mathrm{Gap}_p(\psi_{h, q}^\pi, t, x) = h^{-q}\,\mathrm{Gap}_p(\zeta_h^\pi, t, x)`. -/
theorem wpActionGap_rescaledSuperiorityDist_of_monotoneOn {T X A : Type*}
    [Fintype A] {p h : ℝ} (hp : 1 ≤ p) (hh : 0 < h) (q : ℝ)
    (ζ : T → X → A → Measure ℝ) (η : T → X → Measure ℝ) (t : T) (x : X)
    [∀ a, IsProbabilityMeasure (ζ t x a)]
    (hmono : ∀ a, MonotoneOn (fun τ ↦ (ζ t x a).quantile τ - (η t x).quantile τ) (Set.Ioo 0 1)) :
    wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q (ζ t' x' a) (η t' x')) t x =
      h ^ (-q) * wpActionGap p ζ t x := by
  simp only [wpActionGap_def, distActionGap_def]
  split_ifs with hA
  · have hcongr : (fun p0 : A × A ↦
        wassersteinDist p (rescaledSuperiorityDist h q (ζ t x p0.1) (η t x))
          (rescaledSuperiorityDist h q (ζ t x p0.2) (η t x))) =
        fun p0 : A × A ↦ h ^ (-q) * wassersteinDist p (ζ t x p0.1) (ζ t x p0.2) := by
      ext p0
      exact wassersteinDist_rescaledSuperiorityDist_of_monotoneOn hp hh q
        (hmono p0.1) (hmono p0.2)
    rw [hcongr]
    apply le_antisymm
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_mem_eq_inf' hA
        (fun p0 : A × A ↦ wassersteinDist p (ζ t x p0.1) (ζ t x p0.2))
      rw [hmin]
      exact Finset.inf'_le
        (fun p0 : A × A ↦ h ^ (-q) * wassersteinDist p (ζ t x p0.1) (ζ t x p0.2)) hp₀
    · refine Finset.le_inf' hA _ fun p0 hp0 ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hp0) (Real.rpow_nonneg hh.le (-q))
  · rw [mul_zero]

/-- Unconditionally, for `1 \le p`, `0 < h`, and probability measures `\zeta, \eta`,
`W_p(\psi_{h, q}(\zeta, \eta), \delta_0) = h^{-q} W_p(\zeta, \eta)` in
`\mathbb{R}_{\ge 0}^\infty`. -/
theorem wassersteinEDist_rescaledSuperiorityDist_dirac_zero {p h : ℝ} (hp : 1 ≤ p) (hh : 0 < h)
    (q : ℝ) (ζ η : Measure ℝ) [IsProbabilityMeasure ζ] [IsProbabilityMeasure η] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (rescaledSuperiorityDist h q ζ η) (Measure.dirac 0) =
      ENNReal.ofReal (h ^ (-q)) * TauCeti.wassersteinEDist (ENNReal.ofReal p) ζ η := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
    rescaledSuperiorityDist_def, superiorityDist_def, unitUniform_def,
    eLpNorm_map_measure (by fun_prop) (by fun_prop),
    eLpNorm_map_measure (by fun_prop) (by fun_prop),
    TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub hp1 ζ η,
    ← Real.eNorm_eq_ofReal (Real.rpow_nonneg hh.le (-q)),
    ← eLpNorm_const_smul (h ^ (-q)) (fun τ ↦ ζ.quantile τ - η.quantile τ)]
  refine eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop) (.of_forall fun τ ↦ ?_)
  simp [Function.comp_apply, eDist_eq_eNorm_sub]

/-- Unconditionally, for `1 \le p`, `0 < h`, and probability measures `\zeta, \eta`,
`W_p(\psi_{h, q}(\zeta, \eta), \delta_0) = h^{-q} W_p(\zeta, \eta)`. -/
theorem wassersteinDist_rescaledSuperiorityDist_dirac_zero {p h : ℝ} (hp : 1 ≤ p) (hh : 0 < h)
    (q : ℝ) (ζ η : Measure ℝ) [IsProbabilityMeasure ζ] [IsProbabilityMeasure η] :
    wassersteinDist p (rescaledSuperiorityDist h q ζ η) (Measure.dirac 0) =
      h ^ (-q) * wassersteinDist p ζ η := by
  rw [wassersteinDist_def, wassersteinEDist_rescaledSuperiorityDist_dirac_zero hp hh q ζ η,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hh.le (-q)), wassersteinDist_def]

/-- Unconditionally, for `1 \le p`, `0 < h`, and finite-`p`-moment probability measures
`\zeta_1, \zeta_2, \eta`, `W_p(\psi_{h, q}(\zeta_1, \eta), \psi_{h, q}(\zeta_2, \eta)) \le
h^{-q}(W_p(\zeta_1, \eta) + W_p(\zeta_2, \eta))`. -/
theorem wassersteinDist_rescaledSuperiorityDist_le_add {p h : ℝ} (hp : 1 ≤ p) (hh : 0 < h)
    (q : ℝ) {ζ₁ ζ₂ η : Measure ℝ}
    [IsProbabilityMeasure ζ₁] [IsProbabilityMeasure ζ₂] [IsProbabilityMeasure η]
    (hζ₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ζ₁)
    (hζ₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ζ₂)
    (hη : TauCeti.HasFiniteMoment (ENNReal.ofReal p) η) :
    wassersteinDist p (rescaledSuperiorityDist h q ζ₁ η) (rescaledSuperiorityDist h q ζ₂ η) ≤
      h ^ (-q) * (wassersteinDist p ζ₁ η + wassersteinDist p ζ₂ η) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  have h1 : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (rescaledSuperiorityDist h q ζ₁ η) (Measure.dirac 0) ≠ ⊤ := by
    rw [wassersteinEDist_rescaledSuperiorityDist_dirac_zero hp hh q ζ₁ η]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_ne_top_of_hasFiniteMoment hζ₁ hη)
  have h2 : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (Measure.dirac 0) (rescaledSuperiorityDist h q ζ₂ η) ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist,
      wassersteinEDist_rescaledSuperiorityDist_dirac_zero hp hh q ζ₂ η]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_ne_top_of_hasFiniteMoment hζ₂ hη)
  calc wassersteinDist p (rescaledSuperiorityDist h q ζ₁ η) (rescaledSuperiorityDist h q ζ₂ η)
      ≤ wassersteinDist p (rescaledSuperiorityDist h q ζ₁ η) (Measure.dirac 0) +
          wassersteinDist p (Measure.dirac 0) (rescaledSuperiorityDist h q ζ₂ η) := by
        rw [wassersteinDist_def, wassersteinDist_def, wassersteinDist_def,
          ← ENNReal.toReal_add h1 h2]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
          (TauCeti.wassersteinEDist_triangle measurable_edist hp1 _ (Measure.dirac 0) _)
    _ = h ^ (-q) * (wassersteinDist p ζ₁ η + wassersteinDist p ζ₂ η) := by
        rw [wassersteinDist_comm p (Measure.dirac 0) (rescaledSuperiorityDist h q ζ₂ η),
          wassersteinDist_rescaledSuperiorityDist_dirac_zero hp hh q ζ₁ η,
          wassersteinDist_rescaledSuperiorityDist_dirac_zero hp hh q ζ₂ η, mul_add]

/-! ### Section 4.1: Distortion Risk Measures and Action Ranking -/

/-- The distortion risk measure `\rho_\beta(\mu) = \int F_\mu^{-1}(\tau)\,\beta(\mathrm{d}\tau)`. -/
noncomputable def distortionRisk (β : Measure ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ τ, μ.quantile τ ∂β

theorem distortionRisk_def (β : Measure ℝ) (μ : Measure ℝ) :
    distortionRisk β μ = ∫ τ, μ.quantile τ ∂β := (rfl)

/-- The `\alpha`-CVaR distortion probability measure `\beta_\alpha = \mathcal{U}(0, \alpha)`. -/
noncomputable def cvarDistortion (α : ℝ) : Measure ℝ :=
  (ENNReal.ofReal α⁻¹) • volume.restrict (Set.Ioo (0 : ℝ) α)

theorem cvarDistortion_def (α : ℝ) :
    cvarDistortion α = (ENNReal.ofReal α⁻¹) • volume.restrict (Set.Ioo (0 : ℝ) α) := (rfl)

theorem isProbabilityMeasure_cvarDistortion {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (cvarDistortion α) := by
  constructor
  rw [cvarDistortion_def, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one]

@[simp]
theorem cvarDistortion_one : cvarDistortion 1 = unitUniform := by
  simp [cvarDistortion_def, unitUniform_def]

theorem distortionRisk_unitUniform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    distortionRisk unitUniform μ = ∫ x, x ∂μ :=
  μ.setIntegral_quantile_eq_integral

/-- Under dispersive monotonicity (`F_{\psi_h^\pi(a)}^{-1} = F_{\zeta(a)}^{-1} - F_\eta^{-1}`
`\beta`-almost everywhere on `(0, 1)`), `\rho_\beta(\psi_{h, q}^\pi(a)) =
h^{-q}(\rho_\beta(\zeta(a)) - \rho_\beta(\eta))`. -/
theorem distortionRisk_rescaledSuperiorityDist {h : ℝ} (hh : 0 < h) (q : ℝ)
    {β ζ η : Measure ℝ} (hβ : ∀ᵐ τ ∂β, τ ∈ Set.Ioo (0 : ℝ) 1)
    (hsup : (superiorityDist ζ η).quantile =ᵐ[β] fun τ ↦ ζ.quantile τ - η.quantile τ)
    (hζ : Integrable ζ.quantile β) (hη : Integrable η.quantile β) :
    distortionRisk β (rescaledSuperiorityDist h q ζ η) =
      h ^ (-q) * (distortionRisk β ζ - distortionRisk β η) := by
  rw [distortionRisk_def, distortionRisk_def, distortionRisk_def]
  have hcongr : (rescaledSuperiorityDist h q ζ η).quantile =ᵐ[β]
      fun τ ↦ h ^ (-q) * (ζ.quantile τ - η.quantile τ) := by
    filter_upwards [hβ, hsup] with τ hτ hτsup
    rw [quantile_rescaledSuperiorityDist hh q ζ η hτ.1 hτ.2, hτsup]
  rw [integral_congr_ae hcongr, integral_const_mul, integral_sub hζ hη]

theorem quantile_superiorityDist_ae_of_absolutelyContinuous {β ζ η : Measure ℝ}
    (hβ : β ≪ unitUniform)
    (hmono : MonotoneOn (fun τ ↦ ζ.quantile τ - η.quantile τ) (Set.Ioo 0 1)) :
    (superiorityDist ζ η).quantile =ᵐ[β] fun τ ↦ ζ.quantile τ - η.quantile τ :=
  hβ.ae_le (quantile_superiorityDist_ae_of_monotoneOn hmono)

/-- Under dispersive monotonicity for each action `a \in A`, the set of `\rho_\beta`-greedy actions
for the `q`-rescaled superiority distribution equals the set of `\rho_\beta`-greedy actions for
`\zeta`. -/
theorem argmax_distortionRisk_rescaledSuperiorityDist {A : Type*} {h : ℝ} (hh : 0 < h) (q : ℝ)
    {β : Measure ℝ} {ζ : A → Measure ℝ} {η : Measure ℝ}
    (hβ : ∀ᵐ τ ∂β, τ ∈ Set.Ioo (0 : ℝ) 1)
    (hsup : ∀ a, (superiorityDist (ζ a) η).quantile =ᵐ[β] fun τ ↦ (ζ a).quantile τ - η.quantile τ)
    (hζ : ∀ a, Integrable (ζ a).quantile β) (hη : Integrable η.quantile β) :
    {a : A | ∀ b : A,
      distortionRisk β (rescaledSuperiorityDist h q (ζ b) η) ≤
        distortionRisk β (rescaledSuperiorityDist h q (ζ a) η)} =
      {a : A | ∀ b : A, distortionRisk β (ζ b) ≤ distortionRisk β (ζ a)} := by
  have hpos : 0 < h ^ (-q) := Real.rpow_pos_of_pos hh (-q)
  ext a
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun b ↦ ?_
  rw [distortionRisk_rescaledSuperiorityDist hh q hβ (hsup b) (hζ b) hη,
    distortionRisk_rescaledSuperiorityDist hh q hβ (hsup a) (hζ a) hη,
    mul_le_mul_iff_right₀ hpos, sub_le_sub_iff_right]

/-- In the risk-neutral case `\beta = \mathcal{U}(0, 1)` (`\alpha = 1`),
`\rho_{\mathcal{U}(0, 1)}(\psi_{h, q}^\pi(a)) = h^{-q}(\rho_{\mathcal{U}(0, 1)}(\zeta(a)) -
\rho_{\mathcal{U}(0, 1)}(\eta))` holds unconditionally for all integrable probability measures. -/
theorem distortionRisk_unitUniform_rescaledSuperiorityDist (h q : ℝ)
    {ζ η : Measure ℝ} [IsProbabilityMeasure ζ] [IsProbabilityMeasure η]
    (hζ : Integrable id ζ) (hη : Integrable id η) :
    distortionRisk unitUniform (rescaledSuperiorityDist h q ζ η) =
      h ^ (-q) * (distortionRisk unitUniform ζ - distortionRisk unitUniform η) := by
  rw [distortionRisk_unitUniform, distortionRisk_unitUniform, distortionRisk_unitUniform,
    integral_rescaledSuperiorityDist h q hζ hη]

/-- In the risk-neutral case `\beta = \mathcal{U}(0, 1)` (`\alpha = 1`), the set of greedy actions
for the `q`-rescaled superiority distribution equals the set of greedy actions for `\zeta`
unconditionally for all integrable probability measures `\zeta(a)` and `\eta`. -/
theorem argmax_distortionRisk_unitUniform_rescaledSuperiorityDist {A : Type*} {h : ℝ} (hh : 0 < h)
    (q : ℝ) {ζ : A → Measure ℝ} {η : Measure ℝ}
    [∀ a, IsProbabilityMeasure (ζ a)] [IsProbabilityMeasure η]
    (hζ : ∀ a, Integrable id (ζ a)) (hη : Integrable id η) :
    {a : A | ∀ b : A,
      distortionRisk unitUniform (rescaledSuperiorityDist h q (ζ b) η) ≤
        distortionRisk unitUniform (rescaledSuperiorityDist h q (ζ a) η)} =
      {a : A | ∀ b : A, distortionRisk unitUniform (ζ b) ≤ distortionRisk unitUniform (ζ a)} := by
  have hpos : 0 < h ^ (-q) := Real.rpow_pos_of_pos hh (-q)
  ext a
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun b ↦ ?_
  rw [distortionRisk_unitUniform_rescaledSuperiorityDist h q (hζ b) hη,
    distortionRisk_unitUniform_rescaledSuperiorityDist h q (hζ a) hη,
    mul_le_mul_iff_right₀ hpos, sub_le_sub_iff_right]

/-! ### Concrete `\alpha = 1 / 2` CVaR Counterexample When Dispersive Monotonicity Fails -/

/-- The reflection `\tau \mapsto 1 - \tau` preserves `\mathcal{U}(0, 1)`. -/
theorem map_one_sub_unitUniform :
    unitUniform.map (fun τ : ℝ ↦ 1 - τ) = unitUniform := by
  have hmeas : Measurable (fun τ : ℝ ↦ 1 - τ) := measurable_const.sub measurable_id
  have hpre_Ioo : (fun τ : ℝ ↦ 1 - τ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext τ
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  ext s hs
  rw [unitUniform_def, Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs),
    Measure.restrict_apply hs]
  have hinter : (fun τ : ℝ ↦ 1 - τ) ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 =
      (fun τ : ℝ ↦ 1 - τ) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) := by
    rw [preimage_inter, hpre_Ioo]
  rw [hinter, ← Measure.map_apply hmeas (hs.inter measurableSet_Ioo),
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).map_eq]

theorem quantile_unitUniform_ae :
    unitUniform.quantile =ᵐ[unitUniform] (id : ℝ → ℝ) := by
  have h := Measure.quantile_map_volume_Ioo_ae (f := id) (monotone_id.monotoneOn (Set.Ioo 0 1))
  rwa [← unitUniform_def, Measure.map_id] at h

theorem superiorityDist_dirac_unitUniform (c : ℝ) :
    superiorityDist (Measure.dirac c) unitUniform =
      unitUniform.map (fun τ ↦ (c - 1) + τ) := by
  rw [superiorityDist_def]
  have hcongr : (fun τ ↦ (Measure.dirac c).quantile τ - unitUniform.quantile τ) =ᵐ[unitUniform]
      fun τ ↦ c - τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, quantile_unitUniform_ae] with τ hτ hu
    rw [quantile_dirac c hτ.1 hτ.2, hu, id_eq]
  rw [Measure.map_congr hcongr]
  conv_lhs => rw [← map_one_sub_unitUniform]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext τ
  dsimp
  ring

theorem quantile_superiorityDist_dirac_unitUniform_ae (c : ℝ) :
    (superiorityDist (Measure.dirac c) unitUniform).quantile =ᵐ[unitUniform]
      fun τ ↦ (c - 1) + τ := by
  rw [superiorityDist_dirac_unitUniform c]
  exact Measure.quantile_map_volume_Ioo_ae (fun _ _ _ _ h ↦ by linarith)

theorem cvarDistortion_absolutelyContinuous_unitUniform {α : ℝ} (hα1 : α ≤ 1) :
    cvarDistortion α ≪ unitUniform := by
  rw [cvarDistortion_def, unitUniform_def]
  exact (Measure.restrict_mono (Ioo_subset_Ioo_right hα1) le_rfl).absolutelyContinuous.smul_left _

theorem distortionRisk_cvar_half_dirac (c : ℝ) :
    distortionRisk (cvarDistortion (1 / 2)) (Measure.dirac c) = c := by
  have : IsProbabilityMeasure (cvarDistortion (1 / 2)) :=
    isProbabilityMeasure_cvarDistortion (by norm_num)
  rw [distortionRisk_def]
  have hae : (Measure.dirac c).quantile =ᵐ[cvarDistortion (1 / 2)] fun _ ↦ c := by
    refine (cvarDistortion_absolutelyContinuous_unitUniform (by norm_num)).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact quantile_dirac c hτ.1 hτ.2
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem distortionRisk_cvar_half_unitUniform :
    distortionRisk (cvarDistortion (1 / 2)) unitUniform = 1 / 4 := by
  rw [distortionRisk_def]
  have hae : unitUniform.quantile =ᵐ[cvarDistortion (1 / 2)] (id : ℝ → ℝ) :=
    (cvarDistortion_absolutelyContinuous_unitUniform (by norm_num)).ae_le quantile_unitUniform_ae
  rw [integral_congr_ae hae, cvarDistortion_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simp [id_eq]
  norm_num

theorem distortionRisk_cvar_half_rescaledSuperiorityDist_dirac_unitUniform (q c : ℝ) :
    distortionRisk (cvarDistortion (1 / 2))
      (rescaledSuperiorityDist 1 q (Measure.dirac c) unitUniform) = (c - 1) + 1 / 4 := by
  have h1 : rescaledSuperiorityDist 1 q (Measure.dirac c) unitUniform =
      superiorityDist (Measure.dirac c) unitUniform := by
    simp [rescaledSuperiorityDist_def]
  rw [h1, distortionRisk_def]
  have hae : (superiorityDist (Measure.dirac c) unitUniform).quantile =ᵐ[cvarDistortion (1 / 2)]
      fun τ ↦ (c - 1) + τ :=
    (cvarDistortion_absolutelyContinuous_unitUniform (by norm_num)).ae_le
      (quantile_superiorityDist_dirac_unitUniform_ae c)
  rw [integral_congr_ae hae, cvarDistortion_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- Two-action counterexample family for `\alpha = 1 / 2` CVaR: action `0` has distribution
`\delta_{1/3}` and action `1` has distribution `\mathcal{U}(0, 1)`. -/
noncomputable def cvarCounterexampleFamily (a : Fin 2) : Measure ℝ :=
  if a = 0 then Measure.dirac (1 / 3) else unitUniform

instance instIsProbabilityMeasureCvarCounterexampleFamily (a : Fin 2) :
    IsProbabilityMeasure (cvarCounterexampleFamily a) := by
  unfold cvarCounterexampleFamily
  split_ifs <;> infer_instance

/-- Under `\beta = \mathcal{U}(0, 1/2)` (`\alpha = 1/2` CVaR), `h = 1 > 0`, and any `q : ℝ`,
the family `cvarCounterexampleFamily` with baseline `\eta = \mathcal{U}(0, 1)` has
`\rho_\beta(\zeta(0)) = 1/3 > 1/4 = \rho_\beta(\zeta(1))` whereas
`\rho_\beta(\psi_{1, q}(0)) = -5/12 < 0 = \rho_\beta(\psi_{1, q}(1))`, reversing the greedy action
ranking when dispersive monotonicity is violated. -/
theorem cvar_half_argmax_rescaledSuperiorityDist_ne (q : ℝ) :
    distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily 1) <
        distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily 0) ∧
      distortionRisk (cvarDistortion (1 / 2))
          (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily 0) unitUniform) <
        distortionRisk (cvarDistortion (1 / 2))
          (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily 1) unitUniform) ∧
      {a : Fin 2 | ∀ b : Fin 2,
        distortionRisk (cvarDistortion (1 / 2))
            (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily b) unitUniform) ≤
          distortionRisk (cvarDistortion (1 / 2))
            (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily a) unitUniform)} ≠
      {a : Fin 2 | ∀ b : Fin 2,
        distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily b) ≤
          distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily a)} := by
  have hζ0 : distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily 0) = 1 / 3 :=
    distortionRisk_cvar_half_dirac (1 / 3)
  have hζ1 : distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily 1) = 1 / 4 :=
    distortionRisk_cvar_half_unitUniform
  have hψ0 : distortionRisk (cvarDistortion (1 / 2))
      (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily 0) unitUniform) = -5 / 12 := by
    change distortionRisk (cvarDistortion (1 / 2))
      (rescaledSuperiorityDist 1 q (Measure.dirac (1 / 3)) unitUniform) = -5 / 12
    rw [distortionRisk_cvar_half_rescaledSuperiorityDist_dirac_unitUniform]
    norm_num
  have hψ1 : distortionRisk (cvarDistortion (1 / 2))
      (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily 1) unitUniform) = 0 := by
    change distortionRisk (cvarDistortion (1 / 2))
      (rescaledSuperiorityDist 1 q unitUniform unitUniform) = 0
    rw [rescaledSuperiorityDist_self, distortionRisk_cvar_half_dirac]
  have hlt_ζ : distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily 1) <
      distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily 0) := by linarith
  have hlt_ψ : distortionRisk (cvarDistortion (1 / 2))
      (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily 0) unitUniform) <
      distortionRisk (cvarDistortion (1 / 2))
        (rescaledSuperiorityDist 1 q (cvarCounterexampleFamily 1) unitUniform) := by linarith
  refine ⟨hlt_ζ, hlt_ψ, fun heq ↦ ?_⟩
  have h0 : (0 : Fin 2) ∈ {a : Fin 2 | ∀ b : Fin 2,
      distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily b) ≤
        distortionRisk (cvarDistortion (1 / 2)) (cvarCounterexampleFamily a)} := by
    intro b
    fin_cases b
    · exact le_rfl
    · exact hlt_ζ.le
  rw [← heq] at h0
  exact (not_le_of_gt hlt_ψ) (h0 1)

/-! ### Section 4.2: Algorithmic Quantile TD-Learning and Advantage-Shifted Superiority -/

/-- Under dispersive monotonicity and `0 < h`, the quantile decomposition
`F_\zeta^{-1} = F_\eta^{-1} + h^q F_{\psi_{h, q}}^{-1}` holds almost everywhere on `(0, 1)`. -/
theorem quantile_eq_add_mul_quantile_rescaledSuperiorityDist_ae {h : ℝ} (hh : 0 < h) (q : ℝ)
    {ζ η : Measure ℝ}
    (hmono : MonotoneOn (fun τ ↦ ζ.quantile τ - η.quantile τ) (Set.Ioo 0 1)) :
    ζ.quantile =ᵐ[unitUniform]
      fun τ ↦ η.quantile τ + h ^ q * (rescaledSuperiorityDist h q ζ η).quantile τ := by
  have hcancel : h ^ q * h ^ (-q) = 1 := by
    rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
  filter_upwards [quantile_rescaledSuperiorityDist_ae_of_monotoneOn hh q hmono] with τ hτ
  rw [hτ, ← mul_assoc, hcancel, one_mul, add_sub_cancel]

/-- The `i`-th midpoint quantile level `\tau_i = (i + 1/2) / m \in (0, 1)`
(`i \in \mathrm{Fin}\,m`). -/
noncomputable def quantileLevel (m : ℕ) (i : Fin m) : ℝ :=
  ((i : ℝ) + 1 / 2) / (m : ℝ)

theorem quantileLevel_def (m : ℕ) (i : Fin m) :
    quantileLevel m i = ((i : ℝ) + 1 / 2) / (m : ℝ) := (rfl)

theorem quantileLevel_mem_Ioo {m : ℕ} (i : Fin m) :
    quantileLevel m i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  rw [quantileLevel_def, mem_Ioo, div_lt_iff₀ hm_pos]
  exact ⟨div_pos (by linarith) hm_pos, by linarith⟩

/-- The empirical measure `\frac{1}{m} \sum_{i=1}^m \delta_{v_i}` of an `m`-quantile vector. -/
noncomputable def mQuantileMeasure {m : ℕ} (v : Fin m → ℝ) : Measure ℝ :=
  (m : ℝ≥0∞)⁻¹ • ∑ i : Fin m, Measure.dirac (v i)

theorem mQuantileMeasure_def {m : ℕ} (v : Fin m → ℝ) :
    mQuantileMeasure v = (m : ℝ≥0∞)⁻¹ • ∑ i : Fin m, Measure.dirac (v i) := (rfl)

/-- The parameterized `m`-quantile superiority proxy `\phi(t, x, a) - \phi(t, x, a^\star(t, x))`. -/
def dsupQuantileProxy {T X A : Type*} {m : ℕ}
    (ϕ : T → X → A → (Fin m → ℝ)) (aStar : T → X → A) (t : T) (x : X) (a : A) : Fin m → ℝ :=
  ϕ t x a - ϕ t x (aStar t x)

theorem dsupQuantileProxy_def {T X A : Type*} {m : ℕ}
    (ϕ : T → X → A → (Fin m → ℝ)) (aStar : T → X → A) (t : T) (x : X) (a : A) :
    dsupQuantileProxy ϕ aStar t x a = ϕ t x a - ϕ t x (aStar t x) := (rfl)

@[simp]
theorem dsupQuantileProxy_self {T X A : Type*} {m : ℕ}
    (ϕ : T → X → A → (Fin m → ℝ)) (aStar : T → X → A) (t : T) (x : X) :
    dsupQuantileProxy ϕ aStar t x (aStar t x) = 0 := by
  rw [dsupQuantileProxy_def, sub_self]

/-- The DSUP(`q`) `m`-quantile prediction
`\theta(t, x) + h^q (\phi(t, x, a) - \phi(t, x, a^\star(t, x)))`. -/
noncomputable def dsupQuantilePrediction {T X A : Type*} {m : ℕ} (h q : ℝ)
    (θ : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ)) (aStar : T → X → A)
    (t : T) (x : X) (a : A) : Fin m → ℝ :=
  θ t x + (h ^ q) • dsupQuantileProxy ϕ aStar t x a

theorem dsupQuantilePrediction_def {T X A : Type*} {m : ℕ} (h q : ℝ)
    (θ : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ)) (aStar : T → X → A)
    (t : T) (x : X) (a : A) :
    dsupQuantilePrediction h q θ ϕ aStar t x a =
      θ t x + (h ^ q) • dsupQuantileProxy ϕ aStar t x a := (rfl)

@[simp]
theorem dsupQuantilePrediction_self {T X A : Type*} {m : ℕ} (h q : ℝ)
    (θ : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ)) (aStar : T → X → A)
    (t : T) (x : X) :
    dsupQuantilePrediction h q θ ϕ aStar t x (aStar t x) = θ t x := by
  simp [dsupQuantilePrediction_def]

/-- The DSUP(`q`) `m`-quantile bootstrap target `h\,r(t, x) + \gamma^h\,\theta(t + h, x')`. -/
noncomputable def dsupQuantileTarget {T X : Type*} {m : ℕ} (h γ : ℝ)
    (r : T → X → ℝ) (θ : T → X → (Fin m → ℝ)) (tNext : T) (t : T) (x xNext : X) : Fin m → ℝ :=
  fun i ↦ h * r t x + (γ ^ h) * θ tNext xNext i

theorem dsupQuantileTarget_def {T X : Type*} {m : ℕ} (h γ : ℝ)
    (r : T → X → ℝ) (θ : T → X → (Fin m → ℝ)) (tNext : T) (t : T) (x xNext : X) (i : Fin m) :
    dsupQuantileTarget h γ r θ tNext t x xNext i = h * r t x + (γ ^ h) * θ tNext xNext i := (rfl)

/-- The quantile function `F_{\bar{\psi}_{h, q}^\pi}^{-1}(\tau) =
F_{\psi_{h, q}^\pi}^{-1}(\tau) + (1 - h^{1-q})\,A_h^\pi` of the advantage-shifted `q`-rescaled
superiority distribution. -/
noncomputable def advantageShiftedSuperiorityQuantile (h q adv : ℝ) (ζ η : Measure ℝ) (τ : ℝ) :
    ℝ :=
  (rescaledSuperiorityDist h q ζ η).quantile τ + (1 - h ^ (1 - q)) * adv

theorem advantageShiftedSuperiorityQuantile_def (h q adv : ℝ) (ζ η : Measure ℝ) (τ : ℝ) :
    advantageShiftedSuperiorityQuantile h q adv ζ η τ =
      (rescaledSuperiorityDist h q ζ η).quantile τ + (1 - h ^ (1 - q)) * adv := (rfl)

/-- The advantage-shifted `q`-rescaled superiority distribution `\bar{\psi}_{h, q}^\pi`. -/
noncomputable def advantageShiftedSuperiorityDist (h q adv : ℝ) (ζ η : Measure ℝ) : Measure ℝ :=
  unitUniform.map (advantageShiftedSuperiorityQuantile h q adv ζ η)

theorem advantageShiftedSuperiorityDist_def (h q adv : ℝ) (ζ η : Measure ℝ) :
    advantageShiftedSuperiorityDist h q adv ζ η =
      unitUniform.map (advantageShiftedSuperiorityQuantile h q adv ζ η) := (rfl)

instance instIsProbabilityMeasureAdvantageShiftedSuperiorityDist (h q adv : ℝ) (ζ η : Measure ℝ) :
    IsProbabilityMeasure (advantageShiftedSuperiorityDist h q adv ζ η) := by
  rw [advantageShiftedSuperiorityDist_def]
  have hmeas : Measurable (advantageShiftedSuperiorityQuantile h q adv ζ η) :=
    (Measure.measurable_quantile _).add measurable_const
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem advantageShiftedSuperiorityDist_eq_map_add (h q adv : ℝ) (ζ η : Measure ℝ) :
    advantageShiftedSuperiorityDist h q adv ζ η =
      (rescaledSuperiorityDist h q ζ η).map (fun r ↦ r + (1 - h ^ (1 - q)) * adv) := by
  have hmap := (rescaledSuperiorityDist h q ζ η).map_quantile_volume_Ioo
  rw [← unitUniform_def] at hmap
  rw [advantageShiftedSuperiorityDist_def, ← hmap,
    Measure.map_map (measurable_add_const _) (by fun_prop)]
  rfl

@[simp]
theorem quantile_advantageShiftedSuperiorityDist (h q adv : ℝ) (ζ η : Measure ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (advantageShiftedSuperiorityDist h q adv ζ η).quantile τ =
      advantageShiftedSuperiorityQuantile h q adv ζ η τ := by
  rw [advantageShiftedSuperiorityDist_eq_map_add]
  exact Measure.quantile_map_of_monotone (fun _ _ hxy ↦ by linarith)
    (continuous_add_const _) hτ0 hτ1

theorem integral_advantageShiftedSuperiorityDist_general (h q adv : ℝ) {ζ η : Measure ℝ}
    [IsProbabilityMeasure ζ] [IsProbabilityMeasure η]
    (hζ : Integrable id ζ) (hη : Integrable id η) :
    ∫ r, r ∂(advantageShiftedSuperiorityDist h q adv ζ η) =
      h ^ (-q) * ((∫ z, z ∂ζ) - (∫ w, w ∂η)) + (1 - h ^ (1 - q)) * adv := by
  rw [advantageShiftedSuperiorityDist_eq_map_add,
    integral_map (f := fun r ↦ r) (measurable_add_const _).aemeasurable aestronglyMeasurable_id]
  have hint : Integrable (fun r : ℝ ↦ r) (rescaledSuperiorityDist h q ζ η) := by
    change Integrable id (rescaledSuperiorityDist h q ζ η)
    rw [rescaledSuperiorityDist_def,
      integrable_map_measure aestronglyMeasurable_id (measurable_const_mul _).aemeasurable]
    exact (integrable_id_of_mem_coupledDiffReps hζ hη
      (superiorityDist_mem_coupledDiffReps ζ η)).const_mul (h ^ (-q))
  change ∫ r, (r + (1 - h ^ (1 - q)) * adv) ∂(rescaledSuperiorityDist h q ζ η) = _
  rw [integral_add hint (integrable_const _), integral_rescaledSuperiorityDist h q hζ hη,
    integral_const, probReal_univ, one_smul]

/-- When `\mathrm{adv} = ((\int z\,\zeta(\mathrm{d}z)) - (\int w\,\eta(\mathrm{d}w))) / h` is the
rescaled advantage `A_h^\pi(t, x, a) = (Q_h^\pi(t, x, a) - V^\pi(t, x)) / h` and `0 < h`, the mean
of the advantage-shifted `q`-rescaled superiority distribution `\bar{\psi}_{h, q}^\pi` equals
`A_h^\pi(t, x, a)` for every exponent `q : \mathbb{R}`. -/
theorem integral_advantageShiftedSuperiorityDist {h : ℝ} (hh : 0 < h) (q : ℝ) {ζ η : Measure ℝ}
    [IsProbabilityMeasure ζ] [IsProbabilityMeasure η]
    (hζ : Integrable id ζ) (hη : Integrable id η) :
    let adv := ((∫ z, z ∂ζ) - (∫ w, w ∂η)) / h
    ∫ r, r ∂(advantageShiftedSuperiorityDist h q adv ζ η) = adv := by
  intro adv
  rw [integral_advantageShiftedSuperiorityDist_general h q adv hζ hη]
  have hdiff : (∫ z, z ∂ζ) - (∫ w, w ∂η) = h * adv := (mul_div_cancel₀ _ hh.ne').symm
  have hpow : h ^ (-q) * h = h ^ (1 - q) := by
    calc h ^ (-q) * h = h ^ (-q) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = h ^ (-q + 1) := (Real.rpow_add hh (-q) 1).symm
      _ = h ^ (1 - q) := by ring_nf
  rw [hdiff, ← mul_assoc, hpow]
  ring

end Papers.arxiv_2410_11022
