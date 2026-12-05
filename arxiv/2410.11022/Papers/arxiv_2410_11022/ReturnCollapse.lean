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

public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.ItoSDEMomentBounds
public import Papers.arxiv_2410_11022.ItoSDEPerturbation
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.ReturnMoments
public import Papers.arxiv_2410_11022.Setting
public import Papers.arxiv_2410_11022.WitnessActionGap

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Return Distribution Collapse, Eqs. `(B.1)–(B.4)`, and Theorem 3.5

This module formalizes the random-variable characterization of Wasserstein distance and the
continuous-time return-distribution collapse theory from Section 3.1 and Appendix B.1 of Wiltzer,
Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in Continuous-Time
Distributional Reinforcement Learning* (`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Eq. `(B.1)` (`eq:Wp=pthmoment`)**: lower bound, quantile attainment, and exact `sInf`
   characterization `W_p(\mu, \nu)^p = \inf_{(X, Y)} \mathbf{E}[|X - Y|^p]`.
2. **Eq. `(B.4)` (`eq:L2inequality`)**: weighted Hölder/Fubini `L^p(P)` return-difference bounds
   for both finite horizon (`γ ∈ (0, 1]`) and infinite horizon (`γ ∈ (0, 1)`).
3. **Eqs. `(B.2)–(B.3)` and Theorem 3.5 (`thm:vanishingwassersteingap`)**: convergence in measure on
   compact balls with Heine–Cantor uniform continuity and dominated convergence yielding
   `W_p(\zeta_h^\pi(t, x, a), \eta^\pi(t, x)) \to 0` and `\mathrm{Gap}_p(\zeta_h^\pi, t, x) \to 0`
   as `h \downarrow 0` under bounded state-continuous `r` and `f`.
4. **Connected Proposition 3.4 corollaries (`distgapactiongap`)**:
   `scalarActionGap Q_h^π t x ≤ wpActionGap p ζ_h^π t x` for bounded finite-horizon and
   infinite-horizon continuous-time MDPs.

## Main declarations

* `Papers.«arxiv-2410.11022».wassersteinDist_rpow_le_integral_of_map`,
  `Papers.«arxiv-2410.11022».wassersteinDist_rpow_eq_sInf_randVar`.
* `Papers.«arxiv-2410.11022».integral_rpow_trajectoryReturn_sub_le`,
  `Papers.«arxiv-2410.11022».integral_rpow_infHorizonReturn_sub_le`.
* `Papers.«arxiv-2410.11022».tendsto_integral_terminalReward_sub_rpow_zero`,
  `Papers.«arxiv-2410.11022».tendsto_setIntegral_reward_sub_rpow_zero`,
  `Papers.«arxiv-2410.11022».tendsto_setIntegral_reward_Ioi_sub_rpow_zero`,
  `Papers.«arxiv-2410.11022».tendsto_wassersteinDist_actionReturnDist_zero`,
  `Papers.«arxiv-2410.11022».tendsto_wpActionGap_zero`,
  `Papers.«arxiv-2410.11022».tendsto_wassersteinDist_infActionReturnDist_zero`,
  `Papers.«arxiv-2410.11022».tendsto_wpActionGap_inf_zero`.
* `Papers.«arxiv-2410.11022».scalarActionGap_le_wpActionGap_of_bounded`,
  `Papers.«arxiv-2410.11022».scalarActionGap_le_wpActionGap_inf_of_bounded`.

## Source correspondence

* `sections/distributional-action-gap.tex`: Proposition 3.4
  (`\label{distgapactiongap}`, lines 45–47) and Theorem 3.5 (`\label{thm:vanishingwassersteingap}`,
  lines 51–54).
* `sections/appendix/proofs.tex`: Eq. `(B.1)`
  (`\label{eq:Wp=pthmoment}`, lines 6–9) and Eqs. `(B.2)–(B.4)` (`\label{eq:termrewDCT}`,
  `\label{eq:intrewDCT}`, `\label{eq:L2inequality}`, lines 120–179).

## Formalization notes

* In `sections/distributional-action-gap.tex`
  (`\label{thm:vanishingwassersteingap}`) and `proofs.tex` (lines 125–135), Theorem 3.5 requires
  state-continuity of `r` and `f` in addition to boundedness (disproved without continuity in
  `ErrataExamples.not_vanishing_wpActionGap_without_continuity`), and along `h \downarrow 0`
  the `L^p` convergence `E[‖X_mod h s - X_pi s‖^p] → 0` yields convergence in measure rather than
  uncountable `P`-a.e. convergence. We prove Eqs. `(B.2)–(B.3)` cleanly via convergence in measure
  on compact balls and Heine–Cantor uniform continuity.
* In `proofs.tex:141`, `C_{T,t,\gamma} := (\gamma^{T-t} - 1)/\log \gamma` divides by `0` at
  `\gamma = 1`; `ReturnMoments.discountMass T t γ = ∫ s in t..T, γ ^ (s - t)` covers all `γ > 0`
  uniformly (`T - t` at `γ = 1` and `(γ^{T-t} - 1)/log γ` for `γ ≠ 1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_11022

/-! ### 1. Eq. `(B.1)`: `W_p` Random-Variable Infimum Identity -/

section WassersteinRandVarInf

/-- **Eq. `(B.1)` upper bound (in `ℝ≥0∞`)**: for any `(X, Y)` on `(Ω, P)` with marginals `μ, ν`
and `0 < p`, `wassersteinEDist (ofReal p) μ ν ^ p ≤ ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ p ∂P`. -/
theorem wassersteinEDist_rpow_le_lintegral_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ ν : Measure ℝ} {p : ℝ} (hp : 0 < p) {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hμ : P.map X = μ) (hν : P.map Y = ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤ ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ p ∂P := by
  let κ : Measure (ℝ × ℝ) := P.map fun ω ↦ (X ω, Y ω)
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hκ : TauCeti.IsCoupling κ μ ν := by
    refine ⟨?_, ?_⟩
    · change (P.map fun ω ↦ (X ω, Y ω)).map Prod.fst = μ
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY]
      exact hμ
    · change (P.map fun ω ↦ (X ω, Y ω)).map Prod.snd = ν
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY]
      exact hν
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (p := ENNReal.ofReal p)
    measurable_edist hp0 ENNReal.ofReal_ne_top hκ
  rw [ENNReal.toReal_ofReal hp.le] at hle
  refine hle.trans_eq ?_
  dsimp only [κ]
  rw [lintegral_map' (measurable_edist.pow_const p).aemeasurable hXY]
  exact lintegral_congr fun ω ↦ by rw [eDist_eq_eNorm_sub]

/-- **Eq. `(B.1)` upper bound (real)**: for any integrable `|X - Y|^p` coupling on `(Ω, P)` with
marginals `μ, ν` and `0 < p`, `W_p(μ, ν)^p ≤ ∫ ω, |X ω - Y ω| ^ p ∂P`. -/
theorem wassersteinDist_rpow_le_integral_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ ν : Measure ℝ} {p : ℝ} (hp : 0 < p) {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hμ : P.map X = μ) (hν : P.map Y = ν)
    (hint : Integrable (fun ω ↦ |X ω - Y ω| ^ p) P) :
    wassersteinDist p μ ν ^ p ≤ ∫ ω, |X ω - Y ω| ^ p ∂P := by
  have hnn : 0 ≤ ∫ ω, |X ω - Y ω| ^ p ∂P := integral_nonneg fun _ ↦ by positivity
  refine (ENNReal.ofReal_le_ofReal_iff hnn).mp ?_
  have hrpow : ENNReal.ofReal (wassersteinDist p μ ν ^ p) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
    rw [wassersteinDist_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le
  refine hrpow.trans ((wassersteinEDist_rpow_le_lintegral_of_map hp hX hY hμ hν).trans_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
  exact lintegral_congr fun ω ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.eNorm_eq_ofReal_abs]

/-- **Eq. `(B.1)` attainment (`ℝ≥0∞`)**: on `(ℝ, unitUniform)`, `(μ.quantile, ν.quantile)` attains
`W_p(μ, ν)^p` for every `1 ≤ p` and probability measures `μ, ν`. -/
theorem exists_randVar_lintegral_eq_wassersteinEDist_rpow {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧
      unitUniform.map X = μ ∧ unitUniform.map Y = ν ∧
      ∫⁻ τ, ‖X τ - Y τ‖ₑ ^ p ∂unitUniform =
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  refine ⟨μ.quantile, ν.quantile, μ.measurable_quantile, ν.measurable_quantile,
    by rw [unitUniform_def, μ.map_quantile_volume_Ioo],
    by rw [unitUniform_def, ν.map_quantile_volume_Ioo], ?_⟩
  have h := lintegral_enorm_rpow_superiorityDist_eq hp μ ν
  rwa [superiorityDist_def, lintegral_map (by fun_prop) (by fun_prop)] at h

/-- **Eq. `(B.1)` attainment (real)**: on `(ℝ, unitUniform)`, `(μ.quantile, ν.quantile)` has
integrable `|X - Y|^p` and attains `W_p(μ, ν)^p` when `μ, ν` have finite `p`-th moments. -/
theorem exists_randVar_integral_eq_wassersteinDist_rpow {p : ℝ} (hp : 1 ≤ p)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧
      unitUniform.map X = μ ∧ unitUniform.map Y = ν ∧
      Integrable (fun τ ↦ |X τ - Y τ| ^ p) unitUniform ∧
      ∫ τ, |X τ - Y τ| ^ p ∂unitUniform = wassersteinDist p μ ν ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨X, Y, hXm, hYm, hXmap, hYmap, hl⟩ :=
    exists_randVar_lintegral_eq_wassersteinEDist_rpow hp μ ν
  have hne : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hμ hν
  have hl_lt : ∫⁻ τ, ‖X τ - Y τ‖ₑ ^ p ∂unitUniform < ⊤ := by
    rw [hl]; exact ENNReal.rpow_lt_top_of_nonneg hp0.le hne
  have hint : Integrable (fun τ ↦ |X τ - Y τ| ^ p) unitUniform := by
    refine ⟨((continuous_abs.measurable.comp (hXm.sub hYm)).pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_mono fun τ ↦ ?_).trans_lt hl_lt
    rw [Real.eNorm_eq_ofReal (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.eNorm_eq_ofReal_abs]
  refine ⟨X, Y, hXm, hYm, hXmap, hYmap, hint, ?_⟩
  rw [wassersteinDist_def, ENNReal.toReal_rpow, ← hl]
  have hint_eq : ENNReal.ofReal (∫ τ, |X τ - Y τ| ^ p ∂unitUniform) =
      ∫⁻ τ, ‖X τ - Y τ‖ₑ ^ p ∂unitUniform := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun τ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.eNorm_eq_ofReal_abs]
  rw [← hint_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

universe u in
/-- **Eq. `(B.1)` (`eq:Wp=pthmoment`)**: exact `sInf` characterization of `W_p(μ, ν)^p` over
couplings `(X, Y)` realized on probability spaces `(Ω : Type u, P)`. -/
theorem wassersteinDist_rpow_eq_sInf_randVar {p : ℝ} (hp : 1 ≤ p)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    wassersteinDist p μ ν ^ p =
      sInf {c : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (X Y : Ω → ℝ),
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = μ ∧ P.map Y = ν ∧
        Integrable (fun ω ↦ |X ω - Y ω| ^ p) P ∧ c = ∫ ω, |X ω - Y ω| ^ p ∂P} := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let S : Set ℝ := {c : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X Y : Ω → ℝ),
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = μ ∧ P.map Y = ν ∧
    Integrable (fun ω ↦ |X ω - Y ω| ^ p) P ∧ c = ∫ ω, |X ω - Y ω| ^ p ∂P}
  obtain ⟨X₀, Y₀, hX₀m, hY₀m, hX₀map, hY₀map, h₀int, h₀eq⟩ :=
    exists_randVar_integral_eq_wassersteinDist_rpow hp hμ hν
  let e : ℝ ≃ᵐ ULift.{u} ℝ := MeasurableEquiv.ulift.symm
  let P₀ : Measure (ULift.{u} ℝ) := unitUniform.map e
  have hP₀ : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  let X' : ULift.{u} ℝ → ℝ := X₀ ∘ ULift.down
  let Y' : ULift.{u} ℝ → ℝ := Y₀ ∘ ULift.down
  have hX'm0 : Measurable X' := hX₀m.comp measurable_down
  have hY'm0 : Measurable Y' := hY₀m.comp measurable_down
  have hX'm : AEMeasurable X' P₀ := hX'm0.aemeasurable
  have hY'm : AEMeasurable Y' P₀ := hY'm0.aemeasurable
  have hXcomp : X' ∘ e = X₀ := rfl
  have hYcomp : Y' ∘ e = Y₀ := rfl
  have hX'map : P₀.map X' = μ := by
    dsimp only [P₀]
    rw [Measure.map_map hX'm0 e.measurable, hXcomp]
    exact hX₀map
  have hY'map : P₀.map Y' = ν := by
    dsimp only [P₀]
    rw [Measure.map_map hY'm0 e.measurable, hYcomp]
    exact hY₀map
  have h'int : Integrable (fun ω ↦ |X' ω - Y' ω| ^ p) P₀ := by
    refine (integrable_map_measure (f := ⇑e) (g := fun ω ↦ |X' ω - Y' ω| ^ p)
      ((continuous_abs.measurable.comp (hX'm0.sub hY'm0)).pow_const p).aestronglyMeasurable
      e.measurable.aemeasurable).mpr ?_
    change Integrable (fun τ ↦ |X₀ τ - Y₀ τ| ^ p) unitUniform
    exact h₀int
  have h'eq : ∫ ω, |X' ω - Y' ω| ^ p ∂P₀ = wassersteinDist p μ ν ^ p := by
    rw [integral_map (f := fun ω ↦ |X' ω - Y' ω| ^ p) e.measurable.aemeasurable
      ((continuous_abs.measurable.comp (hX'm0.sub hY'm0)).pow_const p).aestronglyMeasurable]
    change (∫ τ, |X₀ τ - Y₀ τ| ^ p ∂unitUniform) = wassersteinDist p μ ν ^ p
    exact h₀eq
  have hmem : wassersteinDist p μ ν ^ p ∈ S :=
    ⟨ULift.{u} ℝ, inferInstance, P₀, hP₀, X', Y', hX'm, hY'm, hX'map, hY'map, h'int, h'eq.symm⟩
  have hlb : ∀ c ∈ S, wassersteinDist p μ ν ^ p ≤ c := by
    rintro c ⟨Ω, _, P, _, X, Y, hXm, hYm, hXmap, hYmap, hint, rfl⟩
    exact wassersteinDist_rpow_le_integral_of_map hp0 hXm hYm hXmap hYmap hint
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨wassersteinDist p μ ν ^ p, hlb⟩ hmem)

end WassersteinRandVarInf

/-! ### 2. Eq. `(B.4)`: Weighted Hölder/Fubini Return-Difference Bounds -/

section ReturnDifferenceBounds

private lemma integrable_abs_sub_rpow_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω - g ω| ^ p) P := by
  have hsub : MemLp (fun ω ↦ f ω - g ω) (ENNReal.ofReal p) P := hf.sub hg
  refine ⟨((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
    (continuous_abs.comp_aestronglyMeasurable hsub.aestronglyMeasurable)), ?_⟩
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hsub.aestronglyMeasurable).mp
    hsub.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at hlt
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hlt
  rw [Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.eNorm_eq_ofReal_abs]

private lemma integrable_rpow_sub_Ioi {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Integrable (fun s : ℝ ↦ γ ^ (s - t)) (volume.restrict (Set.Ioi t)) := by
  have heq : (fun s : ℝ ↦ γ ^ (s - t)) =
      fun s : ℝ ↦ γ ^ (-t) * Real.exp (Real.log γ * s) := by
    ext s
    rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hγ0, ← Real.exp_add]
    congr 1; ring_nf
  rw [heq]
  exact (integrableOn_exp_mul_Ioi (Real.log_neg hγ0 hγ1) t).const_mul _

private lemma integral_rpow_sub_Ioi_eq {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∫ s in Set.Ioi t, γ ^ (s - t) = 1 / (-Real.log γ) := by
  have heq : (fun s : ℝ ↦ γ ^ (s - t)) =
      fun s : ℝ ↦ γ ^ (-t) * Real.exp (Real.log γ * s) := by
    ext s
    rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hγ0, ← Real.exp_add]
    congr 1; ring_nf
  rw [heq, integral_const_mul, integral_exp_mul_Ioi (Real.log_neg hγ0 hγ1) t,
    ← Real.rpow_def_of_pos hγ0,
    show γ ^ (-t) * (-γ ^ t / Real.log γ) = (γ ^ (-t) * γ ^ t) / (-Real.log γ) by ring,
    ← Real.rpow_add hγ0, neg_add_cancel, Real.rpow_zero, one_div]

/-- **Eq. `(B.4)` (`eq:L2inequality`, finite horizon)**: `L^p(P)` return-difference bound in terms
of the time-integrated `L^p` running-reward difference (normalized by `discountMass M.horizon t γ`)
and the terminal-reward `L^p` difference, valid uniformly for all `γ ∈ (0, 1]` and `p ≥ 1`. -/
theorem integral_rpow_trajectoryReturn_sub_le
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {t : ℝ} (htT : t ≤ M.horizon) {p : ℝ} (hp : 1 ≤ p)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₁ X₂ : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX₁ : IsStrongItoSDESolution hB t x₁ b₁ σ₁ X₁)
    (hX₂ : IsStrongItoSDESolution hB t x₂ b₂ σ₂ X₂)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hr₁ : ∀ ω, IntervalIntegrable (fun s ↦ M.discount ^ (s - t) * M.reward s (X₁ s ω))
      volume t M.horizon)
    (hr₂ : ∀ ω, IntervalIntegrable (fun s ↦ M.discount ^ (s - t) * M.reward s (X₂ s ω))
      volume t M.horizon)
    (hret_int : Integrable (fun ω ↦
      |trajectoryReturn M X₁ t ω - trajectoryReturn M X₂ t ω| ^ p) P)
    (hf_int : Integrable (fun ω ↦
      |M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)| ^ p) P)
    (hprod_int : Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
      M.discount ^ (s - t) *
        |M.reward s (X₁ (max t s) ω) - M.reward s (X₂ (max t s) ω)| ^ p)
      ((volume.restrict (Set.Ioc t M.horizon)).prod P)) :
    ∫ ω, |trajectoryReturn M X₁ t ω - trajectoryReturn M X₂ t ω| ^ p ∂P ≤
      (2 : ℝ) ^ (p - 1) * discountMass M.horizon t M.discount ^ (p - 1) *
        (∫ s in Set.Ioc t M.horizon, M.discount ^ (s - t) *
          ∫ ω, |M.reward s (X₁ s ω) - M.reward s (X₂ s ω)| ^ p ∂P) +
      (2 : ℝ) ^ (p - 1) * (M.discount ^ (M.horizon - t)) ^ p *
        ∫ ω, |M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)| ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγ0 : 0 < M.discount := (isFiniteHorizonMDP_iff.mp hM).2.1
  let ν : Measure ℝ := volume.restrict (Set.Ioc t M.horizon)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let w : ℝ → ℝ := fun s ↦ M.discount ^ (s - t)
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ Real.rpow_nonneg hγ0.le _
  have hw_cont : Continuous w :=
    continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ0.ne'
  have hw_int : Integrable w ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mp
      (hw_cont.intervalIntegrable t M.horizon)
  have hdm : ∫ s, w s ∂ν = discountMass M.horizon t M.discount := by
    rw [discountMass_def, intervalIntegral.integral_of_le htT]
  let Gdiff : Ω → ℝ := fun ω ↦ |trajectoryReturn M X₁ t ω - trajectoryReturn M X₂ t ω| ^ p
  let Irew : Ω → ℝ := fun ω ↦ ∫ s, w s *
    |M.reward s (X₁ (max t s) ω) - M.reward s (X₂ (max t s) ω)| ^ p ∂ν
  let Fterm : Ω → ℝ := fun ω ↦
    |M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)| ^ p
  have hIrew_int : Integrable Irew P := hprod_int.integral_prod_right
  have hω_ae : ∀ᵐ ω ∂P, Integrable (fun s ↦
      w s * |M.reward s (X₁ (max t s) ω) - M.reward s (X₂ (max t s) ω)| ^ p) ν :=
    hprod_int.prod_left_ae
  have hpt : ∀ᵐ ω ∂P, Gdiff ω ≤
      ((2 : ℝ) ^ (p - 1) * discountMass M.horizon t M.discount ^ (p - 1)) * Irew ω +
      ((2 : ℝ) ^ (p - 1) * (M.discount ^ (M.horizon - t)) ^ p) * Fterm ω := by
    filter_upwards [hω_ae] with ω hω
    let gω : ℝ → ℝ := fun s ↦ M.reward s (X₁ (max t s) ω) - M.reward s (X₂ (max t s) ω)
    have hX₁_m : Measurable (fun s ↦ X₁ (max t s) ω) :=
      ((hX₁.continuousOn ω).comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left _ _).measurable
    have hX₂_m : Measurable (fun s ↦ X₂ (max t s) ω) :=
      ((hX₂.continuousOn ω).comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left _ _).measurable
    have hgω_m : Measurable gω :=
      (hr_meas.comp (measurable_id.prodMk hX₁_m)).sub
        (hr_meas.comp (measurable_id.prodMk hX₂_m))
    have hsub_eq : trajectoryReturn M X₁ t ω - trajectoryReturn M X₂ t ω =
        (∫ s in t..M.horizon, w s * (M.reward s (X₁ s ω) - M.reward s (X₂ s ω))) +
        M.discount ^ (M.horizon - t) *
          (M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)) := by
      rw [trajectoryReturn_def, trajectoryReturn_def]
      have hsub :
          ((∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X₁ s ω)) +
            M.discount ^ (M.horizon - t) * M.terminalReward (X₁ M.horizon ω)) -
          ((∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X₂ s ω)) +
            M.discount ^ (M.horizon - t) * M.terminalReward (X₂ M.horizon ω)) =
          ((∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X₁ s ω)) -
            (∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X₂ s ω))) +
          M.discount ^ (M.horizon - t) *
            (M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)) := by ring
      rw [hsub, ← intervalIntegral.integral_sub (hr₁ ω) (hr₂ ω)]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [w]; ring
    have hI1_le : |∫ s in t..M.horizon, w s * (M.reward s (X₁ s ω) - M.reward s (X₂ s ω))| ≤
        ∫ s, w s * |gω s| ∂ν := by
      refine (intervalIntegral.abs_integral_le_integral_abs htT).trans ?_
      rw [intervalIntegral.integral_of_le htT]
      refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).le
      dsimp only [gω]
      rw [abs_mul, abs_of_nonneg (hw_nn s), max_eq_right hs.1.le]
    have habs_le : |trajectoryReturn M X₁ t ω - trajectoryReturn M X₂ t ω| ≤
        (∫ s, w s * |gω s| ∂ν) + M.discount ^ (M.horizon - t) *
          |M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)| := by
      rw [hsub_eq]
      refine (abs_add_le _ _).trans (add_le_add hI1_le ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _)]
    have hA_nn : 0 ≤ ∫ s, w s * |gω s| ∂ν :=
      integral_nonneg fun s ↦ mul_nonneg (hw_nn s) (abs_nonneg _)
    have hB_nn : 0 ≤ M.discount ^ (M.horizon - t) *
        |M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)| :=
      mul_nonneg (Real.rpow_nonneg hγ0.le _) (abs_nonneg _)
    have hrpow_sum : Gdiff ω ≤ (2 : ℝ) ^ (p - 1) *
        ((∫ s, w s * |gω s| ∂ν) ^ p +
          (M.discount ^ (M.horizon - t) *
            |M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)|) ^ p) :=
      (Real.rpow_le_rpow (abs_nonneg _) habs_le hp0.le).trans
        (real_add_rpow_le hA_nn hB_nn hp)
    have hhol := integral_mul_abs_rpow_le hp hw_nn hw_int hgω_m.aestronglyMeasurable hω
    rw [hdm] at hhol
    have hterm_eq : (M.discount ^ (M.horizon - t) *
          |M.terminalReward (X₁ M.horizon ω) - M.terminalReward (X₂ M.horizon ω)|) ^ p =
        (M.discount ^ (M.horizon - t)) ^ p * Fterm ω := by
      rw [Real.mul_rpow (Real.rpow_nonneg hγ0.le _) (abs_nonneg _)]
    calc Gdiff ω
        ≤ (2 : ℝ) ^ (p - 1) * ((∫ s, w s * |gω s| ∂ν) ^ p +
            (M.discount ^ (M.horizon - t)) ^ p * Fterm ω) := by
          simpa only [hterm_eq] using hrpow_sum
      _ ≤ (2 : ℝ) ^ (p - 1) * (discountMass M.horizon t M.discount ^ (p - 1) * Irew ω +
            (M.discount ^ (M.horizon - t)) ^ p * Fterm ω) := by
          gcongr
      _ = ((2 : ℝ) ^ (p - 1) * discountMass M.horizon t M.discount ^ (p - 1)) * Irew ω +
            ((2 : ℝ) ^ (p - 1) * (M.discount ^ (M.horizon - t)) ^ p) * Fterm ω := by ring
  have hRHS_int : Integrable (fun ω ↦
      ((2 : ℝ) ^ (p - 1) * discountMass M.horizon t M.discount ^ (p - 1)) * Irew ω +
      ((2 : ℝ) ^ (p - 1) * (M.discount ^ (M.horizon - t)) ^ p) * Fterm ω) P :=
    (hIrew_int.const_mul _).add (hf_int.const_mul _)
  refine (integral_mono_ae hret_int hRHS_int hpt).trans_eq ?_
  rw [integral_add (hIrew_int.const_mul _) (hf_int.const_mul _),
    integral_const_mul, integral_const_mul]
  have hswap : (∫ ω, Irew ω ∂P) = ∫ s in Set.Ioc t M.horizon, M.discount ^ (s - t) *
      ∫ ω, |M.reward s (X₁ s ω) - M.reward s (X₂ s ω)| ^ p ∂P := by
    dsimp only [Irew, w]
    rw [← integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    rw [max_eq_right hs.1.le]
  rw [hswap]

/-- **Eq. `(B.4)` (infinite horizon)**: `L^p(P)` return-difference bound on `(t, ∞)` when
`0 < γ < 1` and `p ≥ 1`. -/
theorem integral_rpow_infHorizonReturn_sub_le
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℝ} (hp : 1 ≤ p)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₁ X₂ : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX₁ : IsStrongItoSDESolution hB t x₁ b₁ σ₁ X₁)
    (hX₂ : IsStrongItoSDESolution hB t x₂ b₂ σ₂ X₂)
    (hr_meas : Measurable (Function.uncurry r))
    (hr₁ : ∀ ω, IntegrableOn (fun s ↦ γ ^ (s - t) * r s (X₁ s ω)) (Set.Ioi t) volume)
    (hr₂ : ∀ ω, IntegrableOn (fun s ↦ γ ^ (s - t) * r s (X₂ s ω)) (Set.Ioi t) volume)
    (hret_int : Integrable (fun ω ↦
      |infHorizonReturn r γ X₁ t ω - infHorizonReturn r γ X₂ t ω| ^ p) P)
    (hprod_int : Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
      γ ^ (s - t) * |r s (X₁ (max t s) ω) - r s (X₂ (max t s) ω)| ^ p)
      ((volume.restrict (Set.Ioi t)).prod P)) :
    ∫ ω, |infHorizonReturn r γ X₁ t ω - infHorizonReturn r γ X₂ t ω| ^ p ∂P ≤
      (1 / (-Real.log γ)) ^ (p - 1) *
        ∫ s in Set.Ioi t, γ ^ (s - t) *
          ∫ ω, |r s (X₁ s ω) - r s (X₂ s ω)| ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let ν : Measure ℝ := volume.restrict (Set.Ioi t)
  let w : ℝ → ℝ := fun s ↦ γ ^ (s - t)
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ Real.rpow_nonneg hγ0.le _
  have hw_int : Integrable w ν := integrable_rpow_sub_Ioi hγ0 hγ1
  have hdm : ∫ s, w s ∂ν = 1 / (-Real.log γ) := integral_rpow_sub_Ioi_eq hγ0 hγ1
  let Gdiff : Ω → ℝ := fun ω ↦ |infHorizonReturn r γ X₁ t ω - infHorizonReturn r γ X₂ t ω| ^ p
  let Irew : Ω → ℝ := fun ω ↦ ∫ s, w s *
    |r s (X₁ (max t s) ω) - r s (X₂ (max t s) ω)| ^ p ∂ν
  have hIrew_int : Integrable Irew P := hprod_int.integral_prod_right
  have hω_ae : ∀ᵐ ω ∂P, Integrable (fun s ↦
      w s * |r s (X₁ (max t s) ω) - r s (X₂ (max t s) ω)| ^ p) ν :=
    hprod_int.prod_left_ae
  have hpt : ∀ᵐ ω ∂P, Gdiff ω ≤ (1 / (-Real.log γ)) ^ (p - 1) * Irew ω := by
    filter_upwards [hω_ae] with ω hω
    let gω : ℝ → ℝ := fun s ↦ r s (X₁ (max t s) ω) - r s (X₂ (max t s) ω)
    have hX₁_m : Measurable (fun s ↦ X₁ (max t s) ω) :=
      ((hX₁.continuousOn ω).comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left _ _).measurable
    have hX₂_m : Measurable (fun s ↦ X₂ (max t s) ω) :=
      ((hX₂.continuousOn ω).comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left _ _).measurable
    have hgω_m : Measurable gω :=
      (hr_meas.comp (measurable_id.prodMk hX₁_m)).sub
        (hr_meas.comp (measurable_id.prodMk hX₂_m))
    have hsub_eq : infHorizonReturn r γ X₁ t ω - infHorizonReturn r γ X₂ t ω =
        ∫ s in Set.Ioi t, w s * (r s (X₁ s ω) - r s (X₂ s ω)) := by
      rw [infHorizonReturn_apply, infHorizonReturn_apply, ← integral_sub (hr₁ ω) (hr₂ ω)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [w]; ring
    have habs_le : |infHorizonReturn r γ X₁ t ω - infHorizonReturn r γ X₂ t ω| ≤
        ∫ s, w s * |gω s| ∂ν := by
      rw [hsub_eq]
      refine abs_integral_le_integral_abs.trans ?_
      refine (setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_).le
      dsimp only [gω]
      rw [abs_mul, abs_of_nonneg (hw_nn s), max_eq_right hs.le]
    have hrpow := Real.rpow_le_rpow (abs_nonneg _) habs_le hp0.le
    have hhol := integral_mul_abs_rpow_le hp hw_nn hw_int hgω_m.aestronglyMeasurable hω
    rw [hdm] at hhol
    exact hrpow.trans hhol
  refine (integral_mono_ae hret_int (hIrew_int.const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul]
  dsimp only [Irew, w]
  rw [← integral_integral_swap hprod_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  rw [max_eq_right hs.le]

end ReturnDifferenceBounds

/-! ### 3. Eqs. `(B.2)–(B.3)` and Theorem 3.5 (`thm:vanishingwassersteingap`) -/

section BoundedRewardCollapse

private lemma tendsto_integral_continuous_sub_rpow_zero
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {Y₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ h ∈ Set.Ioc (0 : ℝ) 1, Measurable (Y h)) (hY₀ : Measurable Y₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) {M_g : ℝ}
    (hg_bdd : ∀ y, |g y| ≤ M_g) {p : ℝ} (hp : 1 ≤ p)
    (hInt : ∀ h ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω ↦ ‖Y h ω - Y₀ ω‖ ^ p) P)
    (hL : Tendsto (fun h ↦ ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h ↦ ∫ ω, |g (Y h ω) - g (Y₀ ω)| ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hMg : 0 ≤ M_g := (abs_nonneg _).trans (hg_bdd 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : ℕ → Set Ω := fun R ↦ {ω | (R : ℝ) ≤ ‖Y₀ ω‖}
  have hS_m : ∀ R : ℕ, MeasurableSet (S R) := fun R ↦ measurableSet_le measurable_const hY₀.norm
  have hS_anti : Antitone S := fun R₁ R₂ hR ω hω ↦
    ((Nat.cast_le (α := ℝ)).mpr hR).trans hω
  have hS_empty : ⋂ R : ℕ, S R = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, S, mem_ofPred_eq, not_le]
    exact exists_nat_gt ‖Y₀ ω‖
  have hP_t : Tendsto (fun R : ℕ ↦ P (S R)) atTop (𝓝 0) := by
    have h0 := tendsto_measure_iInter_atTop
      (fun R ↦ (hS_m R).nullMeasurableSet) hS_anti ⟨0, measure_ne_top P _⟩
    simpa only [hS_empty, Function.comp_def, measure_empty] using h0
  have hPr_t : Tendsto (fun R : ℕ ↦ P.real (S R) * ((2 * M_g) ^ p + 1)) atTop (𝓝 0) := by
    have h0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP_t).mul_const
      ((2 * M_g) ^ p + 1)
    simpa [measureReal_def, Function.comp_def] using h0
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_nhds.mp hPr_t (ε / 3) (by positivity)).exists
  have hE1_lt : P.real (S R₀) * (2 * M_g) ^ p < ε / 3 := by
    have hnn : 0 ≤ P.real (S R₀) * ((2 * M_g) ^ p + 1) := by positivity
    have hdist : P.real (S R₀) * ((2 * M_g) ^ p + 1) < ε / 3 := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hR₀
    nlinarith [measureReal_nonneg (μ := P) (s := S R₀)]
  have huc : UniformContinuousOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      ((R₀ : ℝ) + 1)) :=
    (isCompact_closedBall 0 ((R₀ : ℝ) + 1)).uniformContinuousOn_of_continuous hg_cont.continuousOn
  have hεp_pos : 0 < (ε / 3) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc ((ε / 3) ^ (1 / p)) hεp_pos
  let η : ℝ := min δ₁ 1
  have hη_pos : 0 < η := lt_min hδ₁_pos zero_lt_one
  have hηp_pos : 0 < η ^ p := Real.rpow_pos_of_pos hη_pos p
  have hE2_t : Tendsto (fun h ↦ ((2 * M_g) ^ p / η ^ p) * ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hL.const_mul ((2 * M_g) ^ p / η ^ p)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    Metric.tendsto_nhds.mp hE2_t (ε / 3) (by positivity)] with h hh hE2_lt
  have hY_m : Measurable (Y h) := hY h hh
  let E₁ : Set Ω := S R₀
  let E₂ : Set Ω := {ω | η ≤ ‖Y h ω - Y₀ ω‖}
  have hE1_meas : MeasurableSet E₁ := hS_m R₀
  have hE2_meas : MeasurableSet E₂ := measurableSet_le measurable_const (hY_m.sub hY₀).norm
  have hmark : P.real E₂ ≤ (∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P) / η ^ p := by
    have hsub : E₂ ⊆ {ω | η ^ p ≤ ‖Y h ω - Y₀ ω‖ ^ p} := fun ω hω ↦
      Real.rpow_le_rpow hη_pos.le hω hp0.le
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ by positivity)
      (hInt h hh) (η ^ p)
    have hle : η ^ p * P.real E₂ ≤ ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hηp_pos.le).trans hmk
    exact (le_div_iff₀' hηp_pos).mpr hle
  have hE2_bound : (2 * M_g) ^ p * P.real E₂ < ε / 3 := by
    have hpos_int : 0 ≤ ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P := integral_nonneg fun _ ↦ by positivity
    have h1 : (2 * M_g) ^ p * P.real E₂ ≤ ((2 * M_g) ^ p / η ^ p) *
        ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P := by
      calc (2 * M_g) ^ p * P.real E₂
          ≤ (2 * M_g) ^ p * ((∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P) / η ^ p) :=
            mul_le_mul_of_nonneg_left hmark (by positivity)
        _ = ((2 * M_g) ^ p / η ^ p) * ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P := by ring
    have h2 : ((2 * M_g) ^ p / η ^ p) * ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P < ε / 3 := by
      have hnn : 0 ≤ ((2 * M_g) ^ p / η ^ p) * ∫ ω, ‖Y h ω - Y₀ ω‖ ^ p ∂P :=
        mul_nonneg (div_nonneg (by positivity) hηp_pos.le) hpos_int
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hE2_lt
    exact h1.trans_lt h2
  let boundFn : Ω → ℝ := fun ω ↦
    (2 * M_g) ^ p * E₁.indicator (fun _ ↦ (1 : ℝ)) ω +
    (2 * M_g) ^ p * E₂.indicator (fun _ ↦ (1 : ℝ)) ω + ε / 3
  have hbound_int : Integrable boundFn P :=
    ((((integrable_const (1 : ℝ)).indicator hE1_meas).const_mul _).add
      (((integrable_const (1 : ℝ)).indicator hE2_meas).const_mul _)).add
      (integrable_const (ε / 3))
  have hg_int : Integrable (fun ω ↦ |g (Y h ω) - g (Y₀ ω)| ^ p) P := by
    refine Integrable.of_bound
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        ((hg_cont.measurable.comp hY_m).sub
          (hg_cont.measurable.comp hY₀)).norm.aestronglyMeasurable)
      ((2 * M_g) ^ p) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hdiff : |g (Y h ω) - g (Y₀ ω)| ≤ 2 * M_g := by
      have := (abs_sub (g (Y h ω)) (g (Y₀ ω))).trans (add_le_add (hg_bdd _) (hg_bdd _))
      linarith
    exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
  have hpt_le : ∀ ω, |g (Y h ω) - g (Y₀ ω)| ^ p ≤ boundFn ω := fun ω ↦ by
    have hglobal : |g (Y h ω) - g (Y₀ ω)| ^ p ≤ (2 * M_g) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (by
        have := (abs_sub (g (Y h ω)) (g (Y₀ ω))).trans (add_le_add (hg_bdd _) (hg_bdd _))
        linarith) hp0.le
    by_cases h1 : ω ∈ E₁
    · have h1i : E₁.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := Set.indicator_of_mem h1 _
      have h2nn : 0 ≤ (2 * M_g) ^ p * E₂.indicator (fun _ ↦ (1 : ℝ)) ω :=
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      dsimp only [boundFn]
      rw [h1i, mul_one]
      linarith
    · by_cases h2 : ω ∈ E₂
      · have h2i : E₂.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := Set.indicator_of_mem h2 _
        have h1nn : 0 ≤ (2 * M_g) ^ p * E₁.indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        dsimp only [boundFn]
        rw [h2i, mul_one]
        linarith
      · have hY0_lt : ‖Y₀ ω‖ < (R₀ : ℝ) := by simpa [E₁, S] using h1
        have hdiff_lt : ‖Y h ω - Y₀ ω‖ < η := by simpa [E₂] using h2
        have hY0_ball : Y₀ ω ∈ Metric.closedBall 0 ((R₀ : ℝ) + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith
        have hY_ball : Y h ω ∈ Metric.closedBall 0 ((R₀ : ℝ) + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖Y h ω‖ ≤ ‖Y₀ ω‖ + ‖Y h ω - Y₀ ω‖ := by
            calc ‖Y h ω‖ = ‖Y₀ ω + (Y h ω - Y₀ ω)‖ := by rw [add_sub_cancel]
              _ ≤ ‖Y₀ ω‖ + ‖Y h ω - Y₀ ω‖ := norm_add_le _ _
          have hη1 : η ≤ 1 := min_le_right _ _
          linarith
        have hdist_lt : dist (Y h ω) (Y₀ ω) < δ₁ := by
          rw [dist_eq_norm]
          exact hdiff_lt.trans_le (min_le_left _ _)
        have hgc : |g (Y h ω) - g (Y₀ ω)| < (ε / 3) ^ (1 / p) := by
          simpa [Real.dist_eq] using hδ₁ (Y h ω) hY_ball (Y₀ ω) hY0_ball hdist_lt
        have hpow_le : |g (Y h ω) - g (Y₀ ω)| ^ p ≤ ε / 3 := by
          have h1 := Real.rpow_le_rpow (abs_nonneg _) hgc.le hp0.le
          have h2 : ((ε / 3) ^ (1 / p)) ^ p = ε / 3 := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
          linarith
        have h1nn : 0 ≤ (2 * M_g) ^ p * E₁.indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        have h2nn : 0 ≤ (2 * M_g) ^ p * E₂.indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        dsimp only [boundFn]
        linarith
  have hint_bound : ∫ ω, boundFn ω ∂P < ε := by
    have h1_int : Integrable (fun ω ↦ (2 * M_g) ^ p * E₁.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hE1_meas).const_mul _
    have h2_int : Integrable (fun ω ↦ (2 * M_g) ^ p * E₂.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hE2_meas).const_mul _
    have hI1 : ∫ ω, (2 * M_g) ^ p * E₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        (2 * M_g) ^ p * P.real E₁ := by
      rw [integral_const_mul, integral_indicator hE1_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hI2 : ∫ ω, (2 * M_g) ^ p * E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        (2 * M_g) ^ p * P.real E₂ := by
      rw [integral_const_mul, integral_indicator hE2_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hI3 : ∫ _, ε / 3 ∂P = ε / 3 := by simp
    dsimp only [boundFn]
    rw [integral_add
        (f := fun ω ↦ (2 * M_g) ^ p * E₁.indicator (fun _ ↦ (1 : ℝ)) ω +
          (2 * M_g) ^ p * E₂.indicator (fun _ ↦ (1 : ℝ)) ω)
        (g := fun _ ↦ ε / 3) (h1_int.add h2_int) (integrable_const (ε / 3)),
      integral_add (f := fun ω ↦ (2 * M_g) ^ p * E₁.indicator (fun _ ↦ (1 : ℝ)) ω)
        (g := fun ω ↦ (2 * M_g) ^ p * E₂.indicator (fun _ ↦ (1 : ℝ)) ω) h1_int h2_int,
      hI1, hI2, hI3]
    rw [mul_comm] at hE1_lt
    linarith
  have hmono := (integral_mono hg_int hbound_int hpt_le).trans_lt hint_bound
  have hnn : 0 ≤ ∫ ω, |g (Y h ω) - g (Y₀ ω)| ^ p ∂P := integral_nonneg fun _ ↦ by positivity
  simpa [Real.dist_eq, abs_of_nonneg hnn] using hmono

/-- **Eq. `(B.2)` (`eq:termrewDCT`)**: under bounded continuous terminal reward `f`,
`E[|f(X_mod h T) - f(X_pi T)|^p] → 0` as `h ↓ 0` for all `p ≥ 1` and `t ≤ T`. -/
theorem tendsto_integral_terminalReward_sub_rpow_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t T M_f : ℝ} (htT : t ≤ T) {x : EuclideanSpace ℝ (Fin n)} {a : A}
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ y, |f y| ≤ M_f)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ ∫ ω, |f (X_mod h T ω) - f (X_pi T ω)| ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine tendsto_integral_continuous_sub_rpow_zero
    (fun h hh ↦ (hX_mod h hh).measurable_of_ge htT) (hX_pi.measurable_of_ge htT)
    hf_cont hf_bdd hp (fun h hh ↦ ?_)
    (tendsto_integral_norm_persistentMod_sub_policy_rpow_zero hB hc hreg hπ havg X_mod hX_mod
      hX_pi hp htT)
  have hm := memLp_persistentMod_sub_policy hB hc hreg hπ (hX_mod h hh) hX_pi htT (p := p)
  have hnorm : (fun ω ↦ ‖X_mod h T ω - X_pi T ω‖ ^ p) =
      fun ω ↦ |‖X_mod h T ω - X_pi T ω‖ - 0| ^ p := by ext ω; simp
  rw [hnorm]
  exact integrable_abs_sub_rpow_of_memLp hp0 hm.norm (memLp_const 0)

/-- **Eq. `(B.3)` (`eq:intrewDCT`, finite horizon)**: under bounded running reward `r` that is
state-continuous at each `s`, `∫ s in Ioc t T, γ^(s-t) * E[|r s (X_mod h s) - r s (X_pi s)|^p] → 0`
as `h ↓ 0`. -/
theorem tendsto_setIntegral_reward_sub_rpow_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t T γ M_r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} {a : A}
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_cont : ∀ s, Continuous (r s)) (hr_bdd : ∀ s y, |r s y| ≤ M_r)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ ∫ s in Set.Ioc t T,
        γ ^ (s - t) * ∫ ω, |r s (X_mod h s ω) - r s (X_pi s ω)| ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hMr : 0 ≤ M_r := (abs_nonneg _).trans (hr_bdd 0 0)
  let ν : Measure ℝ := volume.restrict (Set.Ioc t T)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have heq_f : ∀ h, ∫ s in Set.Ioc t T,
      γ ^ (s - t) * ∫ ω, |r s (X_mod h s ω) - r s (X_pi s ω)| ^ p ∂P =
      ∫ s, γ ^ (s - t) * ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P
        ∂ν := fun h ↦ by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [max_eq_right hs.1.le]
  simp_rw [heq_f]
  refine (tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (F := fun h s ↦ γ ^ (s - t) *
      ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P)
    (f := fun _ : ℝ ↦ (0 : ℝ))
    (fun _ ↦ (2 * M_r) ^ p) ?_ ?_ (integrable_const ((2 * M_r) ^ p) : Integrable _ ν) ?_).trans
      (by simp)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    have hX₁_m : Measurable (fun q : ℝ × Ω ↦ X_mod h (max t q.1) q.2) :=
      (hX_mod h hh).measurable_uncurry_max
    have hX₂_m : Measurable (fun q : ℝ × Ω ↦ X_pi (max t q.1) q.2) :=
      hX_pi.measurable_uncurry_max
    have hr₁_m : Measurable (fun q : ℝ × Ω ↦ r q.1 (X_mod h (max t q.1) q.2)) :=
      hr_meas.comp (measurable_fst.prodMk hX₁_m)
    have hr₂_m : Measurable (fun q : ℝ × Ω ↦ r q.1 (X_pi (max t q.1) q.2)) :=
      hr_meas.comp (measurable_fst.prodMk hX₂_m)
    have hint_sm : StronglyMeasurable fun s ↦ ∫ ω,
        |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P :=
      (((continuous_abs.measurable.comp (hr₁_m.sub hr₂_m)).pow_const
        p).stronglyMeasurable).integral_prod_right
    have hw_m : StronglyMeasurable fun s : ℝ ↦ γ ^ (s - t) :=
      (continuous_const.rpow (continuous_id.sub continuous_const)
        fun _ ↦ Or.inl hγ0.ne').stronglyMeasurable
    exact (hw_m.mul hint_sm).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnn : 0 ≤ γ ^ (s - t) *
        ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P :=
      mul_nonneg (Real.rpow_nonneg hγ0.le _) (integral_nonneg fun _ ↦ by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hws : γ ^ (s - t) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (sub_nonneg.mpr hs.1.le)
    have hint_le : ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P ≤
        (2 * M_r) ^ p := by
      have hm_int : Integrable (fun ω ↦
          |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p) P := by
        refine Integrable.of_bound ?_ ((2 * M_r) ^ p) (.of_forall fun ω ↦ ?_)
        · exact ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
            (((hr_cont s).measurable.comp ((hX_mod h hh).measurable_of_ge (le_max_left t s))).sub
              ((hr_cont s).measurable.comp (hX_pi.measurable_of_ge
                (le_max_left t s)))).norm.aestronglyMeasurable)
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hdiff : |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ≤ 2 * M_r := by
            have := (abs_sub (r s (X_mod h (max t s) ω)) (r s (X_pi (max t s) ω))).trans
              (add_le_add (hr_bdd _ _) (hr_bdd _ _))
            linarith
          exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
      calc ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P
          ≤ ∫ _ω, (2 * M_r) ^ p ∂P := integral_mono hm_int (integrable_const _) fun ω ↦ by
            have hdiff : |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ≤ 2 * M_r := by
              have := (abs_sub (r s (X_mod h (max t s) ω)) (r s (X_pi (max t s) ω))).trans
                (add_le_add (hr_bdd _ _) (hr_bdd _ _))
              linarith
            exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
        _ = (2 * M_r) ^ p := by simp
    exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hγ0.le _)).trans
      (mul_le_of_le_one_left (by positivity) hws)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hts : t ≤ s := hs.1.le
    have hpt_s : Tendsto (fun h ↦
        ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [max_eq_right hts]
      refine tendsto_integral_continuous_sub_rpow_zero
        (fun h hh ↦ (hX_mod h hh).measurable_of_ge hts) (hX_pi.measurable_of_ge hts)
        (hr_cont s) (hr_bdd s) hp (fun h hh ↦ ?_)
        (tendsto_integral_norm_persistentMod_sub_policy_rpow_zero hB hc hreg hπ havg X_mod hX_mod
          hX_pi hp hts)
      have hm := memLp_persistentMod_sub_policy hB hc hreg hπ (hX_mod h hh) hX_pi hts (p := p)
      have hnorm : (fun ω ↦ ‖X_mod h s ω - X_pi s ω‖ ^ p) =
          fun ω ↦ |‖X_mod h s ω - X_pi s ω‖ - 0| ^ p := by ext ω; simp
      rw [hnorm]
      exact integrable_abs_sub_rpow_of_memLp hp0 hm.norm (memLp_const 0)
    simpa only [mul_zero] using hpt_s.const_mul (γ ^ (s - t))

/-- **Eq. `(B.3)` (infinite horizon)**: for `0 < γ < 1`, under bounded running reward `r` that is
state-continuous at each `s`, `∫ s in Ioi t, γ^(s-t) * E[|r s (X_mod h s) - r s (X_pi s)|^p] → 0`
as `h ↓ 0`. -/
theorem tendsto_setIntegral_reward_Ioi_sub_rpow_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t γ M_r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : EuclideanSpace ℝ (Fin n)} {a : A}
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_cont : ∀ s, Continuous (r s)) (hr_bdd : ∀ s y, |r s y| ≤ M_r)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ ∫ s in Set.Ioi t,
        γ ^ (s - t) * ∫ ω, |r s (X_mod h s ω) - r s (X_pi s ω)| ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hMr : 0 ≤ M_r := (abs_nonneg _).trans (hr_bdd 0 0)
  let ν : Measure ℝ := volume.restrict (Set.Ioi t)
  have heq_f : ∀ h, ∫ s in Set.Ioi t,
      γ ^ (s - t) * ∫ ω, |r s (X_mod h s ω) - r s (X_pi s ω)| ^ p ∂P =
      ∫ s, γ ^ (s - t) * ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P
        ∂ν := fun h ↦ by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [max_eq_right hs.le]
  simp_rw [heq_f]
  refine (tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (F := fun h s ↦ γ ^ (s - t) *
      ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P)
    (f := fun _ : ℝ ↦ (0 : ℝ))
    (fun s ↦ (2 * M_r) ^ p * γ ^ (s - t)) ?_ ?_
    ((integrable_rpow_sub_Ioi hγ0 hγ1).const_mul ((2 * M_r) ^ p)) ?_).trans (by simp)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    have hX₁_m : Measurable (fun q : ℝ × Ω ↦ X_mod h (max t q.1) q.2) :=
      (hX_mod h hh).measurable_uncurry_max
    have hX₂_m : Measurable (fun q : ℝ × Ω ↦ X_pi (max t q.1) q.2) :=
      hX_pi.measurable_uncurry_max
    have hr₁_m : Measurable (fun q : ℝ × Ω ↦ r q.1 (X_mod h (max t q.1) q.2)) :=
      hr_meas.comp (measurable_fst.prodMk hX₁_m)
    have hr₂_m : Measurable (fun q : ℝ × Ω ↦ r q.1 (X_pi (max t q.1) q.2)) :=
      hr_meas.comp (measurable_fst.prodMk hX₂_m)
    have hint_sm : StronglyMeasurable fun s ↦ ∫ ω,
        |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P :=
      (((continuous_abs.measurable.comp (hr₁_m.sub hr₂_m)).pow_const
        p).stronglyMeasurable).integral_prod_right
    have hw_m : StronglyMeasurable fun s : ℝ ↦ γ ^ (s - t) :=
      (continuous_const.rpow (continuous_id.sub continuous_const)
        fun _ ↦ Or.inl hγ0.ne').stronglyMeasurable
    exact (hw_m.mul hint_sm).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hnn : 0 ≤ γ ^ (s - t) *
        ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P :=
      mul_nonneg (Real.rpow_nonneg hγ0.le _) (integral_nonneg fun _ ↦ by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm ((2 * M_r) ^ p) (γ ^ (s - t))]
    have hint_le : ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P ≤
        (2 * M_r) ^ p := by
      have hm_int : Integrable (fun ω ↦
          |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p) P := by
        refine Integrable.of_bound ?_ ((2 * M_r) ^ p) (.of_forall fun ω ↦ ?_)
        · exact ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
            (((hr_cont s).measurable.comp ((hX_mod h hh).measurable_of_ge (le_max_left t s))).sub
              ((hr_cont s).measurable.comp (hX_pi.measurable_of_ge
                (le_max_left t s)))).norm.aestronglyMeasurable)
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hdiff : |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ≤ 2 * M_r := by
            have := (abs_sub (r s (X_mod h (max t s) ω)) (r s (X_pi (max t s) ω))).trans
              (add_le_add (hr_bdd _ _) (hr_bdd _ _))
            linarith
          exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
      calc ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P
          ≤ ∫ _ω, (2 * M_r) ^ p ∂P := integral_mono hm_int (integrable_const _) fun ω ↦ by
            have hdiff : |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ≤ 2 * M_r := by
              have := (abs_sub (r s (X_mod h (max t s) ω)) (r s (X_pi (max t s) ω))).trans
                (add_le_add (hr_bdd _ _) (hr_bdd _ _))
              linarith
            exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
        _ = (2 * M_r) ^ p := by simp
    exact mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hγ0.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hts : t ≤ s := hs.le
    have hpt_s : Tendsto (fun h ↦
        ∫ ω, |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [max_eq_right hts]
      refine tendsto_integral_continuous_sub_rpow_zero
        (fun h hh ↦ (hX_mod h hh).measurable_of_ge hts) (hX_pi.measurable_of_ge hts)
        (hr_cont s) (hr_bdd s) hp (fun h hh ↦ ?_)
        (tendsto_integral_norm_persistentMod_sub_policy_rpow_zero hB hc hreg hπ havg X_mod hX_mod
          hX_pi hp hts)
      have hm := memLp_persistentMod_sub_policy hB hc hreg hπ (hX_mod h hh) hX_pi hts (p := p)
      have hnorm : (fun ω ↦ ‖X_mod h s ω - X_pi s ω‖ ^ p) =
          fun ω ↦ |‖X_mod h s ω - X_pi s ω‖ - 0| ^ p := by ext ω; simp
      rw [hnorm]
      exact integrable_abs_sub_rpow_of_memLp hp0 hm.norm (memLp_const 0)
    simpa only [mul_zero] using hpt_s.const_mul (γ ^ (s - t))

/-- General triangle-inequality filter helper: if every `ζ h t x a` converges in `W_p` to `η t x`
along `l`, then `wpActionGap p (ζ h) t x → 0` along `l`. -/
theorem tendsto_wpActionGap_of_forall_tendsto
    {T X A ι : Type*} [Fintype A] {l : Filter ι} {p : ℝ} (hp : 1 ≤ p)
    (ζ : ι → T → X → A → Measure ℝ) (η : T → X → Measure ℝ) (t : T) (x : X)
    [IsProbabilityMeasure (η t x)]
    (hp_ζ : ∀ᶠ h in l, ∀ a, IsProbabilityMeasure (ζ h t x a))
    (hfin_ζ : ∀ᶠ h in l, ∀ a, TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ζ h t x a))
    (hfin_η : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (η t x))
    (htend : ∀ a, Tendsto (fun h ↦ wassersteinDist p (ζ h t x a) (η t x)) l (𝓝 0)) :
    Tendsto (fun h ↦ wpActionGap p (ζ h) t x) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hall : ∀ᶠ h in l, ∀ a : A, wassersteinDist p (ζ h t x a) (η t x) < ε / 2 :=
    eventually_all.mpr fun a ↦ by
      filter_upwards [Metric.tendsto_nhds.mp (htend a) (ε / 2) (by positivity)] with h hh
      have hnn : 0 ≤ wassersteinDist p (ζ h t x a) (η t x) := by
        rw [wassersteinDist_def]; exact ENNReal.toReal_nonneg
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hh
  filter_upwards [hall, hp_ζ, hfin_ζ] with h ha hp_h hmom_h
  have : ∀ a, IsProbabilityMeasure (ζ h t x a) := hp_h
  have hgap_nn : 0 ≤ wpActionGap p (ζ h) t x := by
    rw [wpActionGap_def]
    exact distActionGap_nonneg fun _ _ _ ↦ wassersteinDist_nonneg _ _ _
  have hgap_lt : wpActionGap p (ζ h) t x < ε := by
    rw [wpActionGap_def, distActionGap_def]
    split_ifs with hA
    · obtain ⟨⟨a₁, a₂⟩, _, hmin⟩ := Finset.exists_mem_eq_inf' hA
        (fun q : A × A ↦ wassersteinDist p (ζ h t x q.1) (ζ h t x q.2))
      rw [hmin]
      have htri := wassersteinDist_triangle hp (hmom_h a₁) hfin_η (hmom_h a₂)
      rw [wassersteinDist_comm p (η t x) (ζ h t x a₂)] at htri
      linarith [ha a₁, ha a₂]
    · exact hε
  simpa [Real.dist_eq, abs_of_nonneg hgap_nn] using hgap_lt

/-- **Theorem 3.5 (`thm:vanishingwassersteingap`, return-law collapse, finite horizon)**:
under bounded state-continuous running and terminal rewards `r, f`,
`W_p(ζ_h^π(t, x, a), η^π(t, x)) → 0` as `h ↓ 0` for all `p ≥ 1` and `t ≤ M.horizon`. -/
theorem tendsto_wassersteinDist_actionReturnDist_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ M_r M_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t : ℝ} (htT : t ≤ M.horizon) {x : EuclideanSpace ℝ (Fin n)} (a : A)
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hr_cont : ∀ s, Continuous (M.reward s))
    (hf_cont : Continuous M.terminalReward)
    (hr_bdd : ∀ s y, |M.reward s y| ≤ M_r) (hf_bdd : ∀ y, |M.terminalReward y| ≤ M_f)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ wassersteinDist p
        (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M (X_mod h) t' ω) t x a)
        (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x))
      (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγ0 : 0 < M.discount := (isFiniteHorizonMDP_iff.mp hM).2.1
  have hγ1 : M.discount ≤ 1 := (isFiniteHorizonMDP_iff.mp hM).2.2
  have hMr : 0 ≤ M_r := (abs_nonneg _).trans (hr_bdd 0 0)
  have hMf : 0 ≤ M_f := (abs_nonneg _).trans (hf_bdd 0)
  let c₁ : ℝ := (2 : ℝ) ^ (p - 1) * discountMass M.horizon t M.discount ^ (p - 1)
  let c₂ : ℝ := (2 : ℝ) ^ (p - 1) * (M.discount ^ (M.horizon - t)) ^ p
  have ht1 : Tendsto (fun h ↦ c₁ * ∫ s in Set.Ioc t M.horizon, M.discount ^ (s - t) *
      ∫ ω, |M.reward s (X_mod h s ω) - M.reward s (X_pi s ω)| ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_setIntegral_reward_sub_rpow_zero hB hc hreg hπ havg
      hγ0 hγ1 X_mod hX_mod hX_pi hr_meas hr_cont hr_bdd hp).const_mul c₁
  have ht2 : Tendsto (fun h ↦ c₂ * ∫ ω,
      |M.terminalReward (X_mod h M.horizon ω) - M.terminalReward (X_pi M.horizon ω)| ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_integral_terminalReward_sub_rpow_zero hB hc hreg hπ havg
      htT X_mod hX_mod hX_pi hf_cont hf_bdd hp).const_mul c₂
  have hRHS_0 : Tendsto (fun h ↦
      (c₁ * (∫ s in Set.Ioc t M.horizon, M.discount ^ (s - t) *
          ∫ ω, |M.reward s (X_mod h s ω) - M.reward s (X_pi s ω)| ^ p ∂P) +
        c₂ * ∫ ω, |M.terminalReward (X_mod h M.horizon ω) -
          M.terminalReward (X_pi M.horizon ω)| ^ p ∂P) ^ (1 / p)) (𝓝[>] 0) (𝓝 0) := by
    have hsum := ht1.add ht2
    rw [add_zero] at hsum
    have hz : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
    simpa only [hz] using hsum.rpow_const (Or.inr (by positivity : 0 ≤ 1 / p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS_0 ?_ ?_
  · exact .of_forall fun _ ↦ wassersteinDist_nonneg _ _ _
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    have hm_mod : Measurable (trajectoryReturn M (X_mod h) t) :=
      measurable_trajectoryReturn M htT (hX_mod h hh) hr_meas hf_cont.measurable
    have hm_pi : Measurable (trajectoryReturn M X_pi t) :=
      measurable_trajectoryReturn M htT hX_pi hr_meas hf_cont.measurable
    have hmem_mod := memLp_trajectoryReturn_of_bounded M hM htT hMr hMf (hX_mod h hh) hr_meas
      hf_cont.measurable hr_bdd hf_bdd p
    have hmem_pi := memLp_trajectoryReturn_of_bounded M hM htT hMr hMf hX_pi hr_meas
      hf_cont.measurable hr_bdd hf_bdd p
    have hret_int := integrable_abs_sub_rpow_of_memLp hp0 hmem_mod hmem_pi
    have hf_int : Integrable (fun ω ↦
        |M.terminalReward (X_mod h M.horizon ω) - M.terminalReward (X_pi M.horizon ω)| ^ p) P := by
      refine Integrable.of_bound ?_ ((2 * M_f) ^ p) (.of_forall fun ω ↦ ?_)
      · exact ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
          ((hf_cont.measurable.comp ((hX_mod h hh).measurable_of_ge htT)).sub
            (hf_cont.measurable.comp (hX_pi.measurable_of_ge htT))).norm.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hdiff : |M.terminalReward (X_mod h M.horizon ω) -
            M.terminalReward (X_pi M.horizon ω)| ≤ 2 * M_f := by
          have := (abs_sub (M.terminalReward (X_mod h M.horizon ω))
            (M.terminalReward (X_pi M.horizon ω))).trans (add_le_add (hf_bdd _) (hf_bdd _))
          linarith
        exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
    let ν : Measure ℝ := volume.restrict (Set.Ioc t M.horizon)
    have hprod_int : Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ M.discount ^ (s - t) *
        |M.reward s (X_mod h (max t s) ω) - M.reward s (X_pi (max t s) ω)| ^ p) (ν.prod P) := by
      have hw_cont : Continuous (fun s : ℝ ↦ M.discount ^ (s - t)) :=
        continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ0.ne'
      have hw_int : Integrable (fun s : ℝ ↦ M.discount ^ (s - t)) ν :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mp
          (hw_cont.intervalIntegrable t M.horizon)
      have hm_u : Measurable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ M.discount ^ (s - t) *
          |M.reward s (X_mod h (max t s) ω) - M.reward s (X_pi (max t s) ω)| ^ p) := by
        have hX₁_m : Measurable (fun q : ℝ × Ω ↦ X_mod h (max t q.1) q.2) :=
          (hX_mod h hh).measurable_uncurry_max
        have hX₂_m : Measurable (fun q : ℝ × Ω ↦ X_pi (max t q.1) q.2) :=
          hX_pi.measurable_uncurry_max
        have hw_m : Measurable (fun q : ℝ × Ω ↦ M.discount ^ (q.1 - t)) :=
          hw_cont.measurable.comp measurable_fst
        exact hw_m.mul ((continuous_abs.measurable.comp
          ((hr_meas.comp (measurable_fst.prodMk hX₁_m)).sub
            (hr_meas.comp (measurable_fst.prodMk hX₂_m)))).pow_const p)
      refine ((hw_int.mul_const ((2 * M_r) ^ p)).comp_fst P).mono' hm_u.aestronglyMeasurable
        (.of_forall fun q ↦ ?_)
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hγ0.le _), abs_of_nonneg (by positivity)]
      have hdiff : |M.reward q.1 (X_mod h (max t q.1) q.2) -
          M.reward q.1 (X_pi (max t q.1) q.2)| ≤ 2 * M_r := by
        have := (abs_sub (M.reward q.1 (X_mod h (max t q.1) q.2))
          (M.reward q.1 (X_pi (max t q.1) q.2))).trans (add_le_add (hr_bdd _ _) (hr_bdd _ _))
        linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le)
        (Real.rpow_nonneg hγ0.le _)
    have hB4 := integral_rpow_trajectoryReturn_sub_le M hM htT hp (hX_mod h hh) hX_pi hr_meas
      (fun ω ↦ intervalIntegrable_reward_of_bounded hγ0 hγ1 htT hMr (hX_mod h hh) hr_meas hr_bdd ω)
      (fun ω ↦ intervalIntegrable_reward_of_bounded hγ0 hγ1 htT hMr hX_pi hr_meas hr_bdd ω)
      hret_int hf_int hprod_int
    have hW_rpow : wassersteinDist p
          (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M (X_mod h) t' ω) t x a)
          (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x) ^ p ≤
        ∫ ω, |trajectoryReturn M (X_mod h) t ω - trajectoryReturn M X_pi t ω| ^ p ∂P :=
      wassersteinDist_rpow_le_integral_of_map hp0 hm_mod.aemeasurable hm_pi.aemeasurable
        (by simp only [actionReturnDist_def]) (by simp only [returnDist_def]) hret_int
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) p)
      (hW_rpow.trans hB4) (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (wassersteinDist_nonneg _ _ _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow

/-- **Theorem 3.5 (`thm:vanishingwassersteingap`, action-gap collapse, finite horizon)**:
under bounded state-continuous running and terminal rewards `r, f`,
`wpActionGap p ζ_h^π t x → 0` as `h ↓ 0` for all `p ≥ 1` and `t ≤ M.horizon`. -/
theorem tendsto_wpActionGap_zero
    {n : ℕ} {A Ω : Type*} [Fintype A] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ M_r M_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t : ℝ} (htT : t ≤ M.horizon) {x : EuclideanSpace ℝ (Fin n)}
    (X_mod : A → ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ a, ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod a h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hr_cont : ∀ s, Continuous (M.reward s))
    (hf_cont : Continuous M.terminalReward)
    (hr_bdd : ∀ s y, |M.reward s y| ≤ M_r) (hf_bdd : ∀ y, |M.terminalReward y| ≤ M_f)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ wpActionGap p
        (fun t' x' a ↦
          actionReturnDist P (fun s _x'' a' ω ↦ trajectoryReturn M (X_mod a' h) s ω) t' x' a)
        t x)
      (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hMr : 0 ≤ M_r := (abs_nonneg _).trans (hr_bdd 0 0)
  have hMf : 0 ≤ M_f := (abs_nonneg _).trans (hf_bdd 0)
  have : IsProbabilityMeasure (returnDist P (fun s _x' ω ↦ trajectoryReturn M X_pi s ω) t x) :=
    isProbabilityMeasure_returnDist P
      (measurable_trajectoryReturn M htT hX_pi hr_meas hf_cont.measurable).aemeasurable
  refine tendsto_wpActionGap_of_forall_tendsto hp
    (fun h t' x' a ↦
      actionReturnDist P (fun s _x'' a' ω ↦ trajectoryReturn M (X_mod a' h) s ω) t' x' a)
    (returnDist P (fun s _x' ω ↦ trajectoryReturn M X_pi s ω)) t x ?_ ?_ ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh a
    exact isProbabilityMeasure_actionReturnDist P
      (measurable_trajectoryReturn M htT (hX_mod a h hh) hr_meas hf_cont.measurable).aemeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh a
    simpa only [actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_bounded
      M hM htT hMr hMf (hX_mod a h hh) hr_meas hf_cont.measurable hr_bdd hf_bdd p
  · simpa only [returnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_bounded
      M hM htT hMr hMf hX_pi hr_meas hf_cont.measurable hr_bdd hf_bdd p
  · intro a
    simpa only [actionReturnDist_def, returnDist_def] using
      tendsto_wassersteinDist_actionReturnDist_zero hB hc M hM hreg hπ havg htT a (X_mod a)
        (hX_mod a) hX_pi hr_meas hr_cont hf_cont hr_bdd hf_bdd hp

/-- **Theorem 3.5 (`thm:vanishingwassersteingap`, return-law collapse, infinite horizon)**:
for `0 < γ < 1` and bounded state-continuous running reward `r`,
`W_p(ζ_h^π(t, x, a), η^π(t, x)) → 0` as `h ↓ 0` for all `p ≥ 1`. -/
theorem tendsto_wassersteinDist_infActionReturnDist_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ M_r : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : EuclideanSpace ℝ (Fin n)} (a : A)
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry r)) (hr_cont : ∀ s, Continuous (r s))
    (hr_bdd : ∀ s y, |r s y| ≤ M_r) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ wassersteinDist p
        (actionReturnDist P (fun t' _x' _a' ω ↦ infHorizonReturn r γ (X_mod h) t' ω) t x a)
        (returnDist P (fun t' _x' ω ↦ infHorizonReturn r γ X_pi t' ω) t x))
      (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let c₁ : ℝ := (1 / (-Real.log γ)) ^ (p - 1)
  have hRHS_0 : Tendsto (fun h ↦ (c₁ * ∫ s in Set.Ioi t, γ ^ (s - t) *
      ∫ ω, |r s (X_mod h s ω) - r s (X_pi s ω)| ^ p ∂P) ^ (1 / p)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (tendsto_setIntegral_reward_Ioi_sub_rpow_zero hB hc hreg hπ havg hγ0 hγ1
      X_mod hX_mod hX_pi hr_meas hr_cont hr_bdd hp).const_mul c₁
    rw [mul_zero] at ht
    have hz : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
    simpa only [hz] using ht.rpow_const (Or.inr (by positivity : 0 ≤ 1 / p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS_0 ?_ ?_
  · exact .of_forall fun _ ↦ wassersteinDist_nonneg _ _ _
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    have hm_mod : Measurable (infHorizonReturn r γ (X_mod h) t) :=
      measurable_infHorizonReturn r γ (hX_mod h hh) hr_meas
    have hm_pi : Measurable (infHorizonReturn r γ X_pi t) :=
      measurable_infHorizonReturn r γ hX_pi hr_meas
    have hmem_mod := memLp_infHorizonReturn_of_bounded r hγ0 hγ1 (hX_mod h hh) hr_meas hr_bdd p
    have hmem_pi := memLp_infHorizonReturn_of_bounded r hγ0 hγ1 hX_pi hr_meas hr_bdd p
    have hret_int := integrable_abs_sub_rpow_of_memLp hp0 hmem_mod hmem_pi
    let ν : Measure ℝ := volume.restrict (Set.Ioi t)
    have hprod_int : Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ γ ^ (s - t) *
        |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p) (ν.prod P) := by
      have hw_int : Integrable (fun s : ℝ ↦ γ ^ (s - t)) ν := integrable_rpow_sub_Ioi hγ0 hγ1
      have hm_u : Measurable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ γ ^ (s - t) *
          |r s (X_mod h (max t s) ω) - r s (X_pi (max t s) ω)| ^ p) := by
        have hX₁_m : Measurable (fun q : ℝ × Ω ↦ X_mod h (max t q.1) q.2) :=
          (hX_mod h hh).measurable_uncurry_max
        have hX₂_m : Measurable (fun q : ℝ × Ω ↦ X_pi (max t q.1) q.2) :=
          hX_pi.measurable_uncurry_max
        have hw_m : Measurable (fun q : ℝ × Ω ↦ γ ^ (q.1 - t)) :=
          (continuous_const.rpow (continuous_id.sub continuous_const)
            fun _ ↦ Or.inl hγ0.ne').measurable.comp measurable_fst
        exact hw_m.mul ((continuous_abs.measurable.comp
          ((hr_meas.comp (measurable_fst.prodMk hX₁_m)).sub
            (hr_meas.comp (measurable_fst.prodMk hX₂_m)))).pow_const p)
      refine ((hw_int.mul_const ((2 * M_r) ^ p)).comp_fst P).mono' hm_u.aestronglyMeasurable
        (.of_forall fun q ↦ ?_)
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hγ0.le _), abs_of_nonneg (by positivity)]
      have hdiff : |r q.1 (X_mod h (max t q.1) q.2) -
          r q.1 (X_pi (max t q.1) q.2)| ≤ 2 * M_r := by
        have := (abs_sub (r q.1 (X_mod h (max t q.1) q.2))
          (r q.1 (X_pi (max t q.1) q.2))).trans (add_le_add (hr_bdd _ _) (hr_bdd _ _))
        linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le)
        (Real.rpow_nonneg hγ0.le _)
    have hB4 := integral_rpow_infHorizonReturn_sub_le r hγ0 hγ1 hp (hX_mod h hh) hX_pi hr_meas
      (fun ω ↦ integrableOn_infHorizon_reward_of_bounded hγ0 hγ1 (hX_mod h hh) hr_meas hr_bdd ω)
      (fun ω ↦ integrableOn_infHorizon_reward_of_bounded hγ0 hγ1 hX_pi hr_meas hr_bdd ω)
      hret_int hprod_int
    have hW_rpow : wassersteinDist p
          (actionReturnDist P (fun t' _x' _a' ω ↦ infHorizonReturn r γ (X_mod h) t' ω) t x a)
          (returnDist P (fun t' _x' ω ↦ infHorizonReturn r γ X_pi t' ω) t x) ^ p ≤
        ∫ ω, |infHorizonReturn r γ (X_mod h) t ω - infHorizonReturn r γ X_pi t ω| ^ p ∂P :=
      wassersteinDist_rpow_le_integral_of_map hp0 hm_mod.aemeasurable hm_pi.aemeasurable
        (by simp only [actionReturnDist_def]) (by simp only [returnDist_def]) hret_int
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) p)
      (hW_rpow.trans hB4) (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (wassersteinDist_nonneg _ _ _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow

/-- **Theorem 3.5 (`thm:vanishingwassersteingap`, action-gap collapse, infinite horizon)**:
for `0 < γ < 1` and bounded state-continuous running reward `r`,
`wpActionGap p ζ_h^π t x → 0` as `h ↓ 0` for all `p ≥ 1`. -/
theorem tendsto_wpActionGap_inf_zero
    {n : ℕ} {A Ω : Type*} [Fintype A] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ M_r : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (X_mod : A → ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ a, ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod a h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry r)) (hr_cont : ∀ s, Continuous (r s))
    (hr_bdd : ∀ s y, |r s y| ≤ M_r) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ wpActionGap p
        (fun t' x' a ↦
          actionReturnDist P (fun s _x'' a' ω ↦ infHorizonReturn r γ (X_mod a' h) s ω) t' x' a)
        t x)
      (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (returnDist P (fun s _x' ω ↦ infHorizonReturn r γ X_pi s ω) t x) :=
    isProbabilityMeasure_returnDist P (measurable_infHorizonReturn r γ hX_pi hr_meas).aemeasurable
  refine tendsto_wpActionGap_of_forall_tendsto hp
    (fun h t' x' a ↦
      actionReturnDist P (fun s _x'' a' ω ↦ infHorizonReturn r γ (X_mod a' h) s ω) t' x' a)
    (returnDist P (fun s _x' ω ↦ infHorizonReturn r γ X_pi s ω)) t x ?_ ?_ ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh a
    exact isProbabilityMeasure_actionReturnDist P
      (measurable_infHorizonReturn r γ (hX_mod a h hh) hr_meas).aemeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh a
    simpa only [actionReturnDist_def] using hasFiniteMoment_map_infHorizonReturn_of_bounded
      r hγ0 hγ1 (hX_mod a h hh) hr_meas hr_bdd p
  · simpa only [returnDist_def] using hasFiniteMoment_map_infHorizonReturn_of_bounded
      r hγ0 hγ1 hX_pi hr_meas hr_bdd p
  · intro a
    simpa only [actionReturnDist_def, returnDist_def] using
      tendsto_wassersteinDist_infActionReturnDist_zero hB hc hreg hπ havg r hγ0 hγ1 a
        (X_mod a) (hX_mod a) hX_pi hr_meas hr_cont hr_bdd hp

end BoundedRewardCollapse

/-! ### 4. Connected Proposition 3.4 Corollaries for Bounded-Reward MDPs -/

section BoundedActionGap

/-- **Proposition 3.4 (`distgapactiongap`, finite-horizon bounded MDP)**:
`scalarActionGap Q_h^π t x ≤ wpActionGap p ζ_h^π t x` for every `p ≥ 1` on bounded finite-horizon
continuous-time MDPs. -/
theorem scalarActionGap_le_wpActionGap_of_bounded
    {n : ℕ} {A Ω : Type*} [Fintype A] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {t M_r M_f : ℝ} (htT : t ≤ M.horizon) (hMr : 0 ≤ M_r) (hMf : 0 ≤ M_f)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : A → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : A → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (X : A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (hX : ∀ a, IsStrongItoSDESolution hB t x (b₀ a) (σ₀ a) (X a))
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hf_meas : Measurable M.terminalReward)
    (hr_bdd : ∀ s y, |M.reward s y| ≤ M_r) (hf_bdd : ∀ y, |M.terminalReward y| ≤ M_f)
    {p : ℝ} (hp : 1 ≤ p) :
    scalarActionGap (actionValueFn P fun s _x' a ω ↦ trajectoryReturn M (X a) s ω) t x ≤
      wpActionGap p (actionReturnDist P fun s _x' a ω ↦ trajectoryReturn M (X a) s ω) t x := by
  let Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ :=
    fun s _x' a ω ↦ trajectoryReturn M (X a) s ω
  have hmeas : ∀ a, AEMeasurable (Z t x a) P := fun a ↦
    (measurable_trajectoryReturn M htT (hX a) hr_meas hf_meas).aemeasurable
  have : ∀ a, IsProbabilityMeasure (actionReturnDist P Z t x a) := fun a ↦
    isProbabilityMeasure_actionReturnDist P (hmeas a)
  have hmom : ∀ a, TauCeti.HasFiniteMoment (ENNReal.ofReal p) (actionReturnDist P Z t x a) :=
    fun a ↦ by
      simpa only [actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_bounded
        M hM htT hMr hMf (hX a) hr_meas hf_meas hr_bdd hf_bdd p
  let Q_dist : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ :=
    fun t' x' a ↦ ∫ z, z ∂(actionReturnDist P Z t' x' a)
  have hgap_eq : scalarActionGap Q_dist t x = scalarActionGap (actionValueFn P Z) t x := by
    rw [scalarActionGap_def, scalarActionGap_def]
    split_ifs with hA
    · congr 1
      ext q
      dsimp only [Q_dist]
      rw [integral_id_actionReturnDist P (hmeas q.1),
        integral_id_actionReturnDist P (hmeas q.2)]
    · rfl
  rw [← hgap_eq]
  exact scalarActionGap_le_wpActionGap hp (actionReturnDist P Z) t x hmom

/-- **Proposition 3.4 (`distgapactiongap`, infinite-horizon bounded MDP)**:
`scalarActionGap Q_h^π t x ≤ wpActionGap p ζ_h^π t x` for every `p ≥ 1` on bounded infinite-horizon
MDPs (`0 < γ < 1`). -/
theorem scalarActionGap_le_wpActionGap_inf_of_bounded
    {n : ℕ} {A Ω : Type*} [Fintype A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {γ t M_r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : A → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : A → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (X : A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (hX : ∀ a, IsStrongItoSDESolution hB t x (b₀ a) (σ₀ a) (X a))
    (hr_meas : Measurable (Function.uncurry r)) (hr_bdd : ∀ s y, |r s y| ≤ M_r)
    {p : ℝ} (hp : 1 ≤ p) :
    scalarActionGap (actionValueFn P fun s _x' a ω ↦ infHorizonReturn r γ (X a) s ω) t x ≤
      wpActionGap p (actionReturnDist P fun s _x' a ω ↦ infHorizonReturn r γ (X a) s ω) t x := by
  let Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ :=
    fun s _x' a ω ↦ infHorizonReturn r γ (X a) s ω
  have hmeas : ∀ a, AEMeasurable (Z t x a) P := fun a ↦
    (measurable_infHorizonReturn r γ (hX a) hr_meas).aemeasurable
  have : ∀ a, IsProbabilityMeasure (actionReturnDist P Z t x a) := fun a ↦
    isProbabilityMeasure_actionReturnDist P (hmeas a)
  have hmom : ∀ a, TauCeti.HasFiniteMoment (ENNReal.ofReal p) (actionReturnDist P Z t x a) :=
    fun a ↦ by
      simpa only [actionReturnDist_def] using hasFiniteMoment_map_infHorizonReturn_of_bounded
        r hγ0 hγ1 (hX a) hr_meas hr_bdd p
  let Q_dist : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ :=
    fun t' x' a ↦ ∫ z, z ∂(actionReturnDist P Z t' x' a)
  have hgap_eq : scalarActionGap Q_dist t x = scalarActionGap (actionValueFn P Z) t x := by
    rw [scalarActionGap_def, scalarActionGap_def]
    split_ifs with hA
    · congr 1
      ext q
      dsimp only [Q_dist]
      rw [integral_id_actionReturnDist P (hmeas q.1),
        integral_id_actionReturnDist P (hmeas q.2)]
    · rfl
  rw [← hgap_eq]
  exact scalarActionGap_le_wpActionGap hp (actionReturnDist P Z) t x hmom

end BoundedActionGap

end Papers.arxiv_2410_11022
