module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Beckman, Heyrim Cho, Linh Huynh,
   "Inferring birth versus death dynamics for ecological interactions in stochastic
   heterogeneous populations", arXiv:2410.09041 (v1), https://arxiv.org/abs/2410.09041v1, DOI:
   https://doi.org/10.1007/s11538-025-01477-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09041.BirthDeathProcess
public import Papers.arxiv_2410_09041.MomentInference
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Two-Type Lotka-Volterra Birth-Death Process and Biological Regulation

This module formalizes the two-species deterministic and stochastic Lotka-Volterra birth-death
models, ecological interaction classification, tau-leaping transition measures and monoculture
invariance, and the biological sensitivity of trajectory variance and resistant-subpopulation
survival probability to birth- versus death-regulated interactions from Beckman, Cho, and Huynh
(*Inferring birth versus death dynamics for ecological interactions in stochastic heterogeneous
populations*, `arXiv:2410.09041v1`, DOI `10.1007/s11538-025-01477-3`).

## Main declarations

* `Papers.arxiv_2410_09041.LVDetParams`, `Papers.arxiv_2410_09041.lvNetGrowthS`,
  `Papers.arxiv_2410_09041.lvNetGrowthR`, `Papers.arxiv_2410_09041.IsLVDetSolution`,
  `Papers.arxiv_2410_09041.InteractionType`, `Papers.arxiv_2410_09041.classifyInteraction`:
  deterministic two-species Lotka-Volterra parameters, ODE net growth rates, solution predicate,
  and nine-regime ecological interaction classification.
* `Papers.arxiv_2410_09041.LVStochParams`, `Papers.arxiv_2410_09041.lvBirthRawS`,
  `Papers.arxiv_2410_09041.lvDeathRawS`, `Papers.arxiv_2410_09041.lvBirthRawR`,
  `Papers.arxiv_2410_09041.lvDeathRawR`, `Papers.arxiv_2410_09041.lvBirthRateS`,
  `Papers.arxiv_2410_09041.lvDeathRateS`, `Papers.arxiv_2410_09041.lvBirthRateR`,
  `Papers.arxiv_2410_09041.lvDeathRateR`, `Papers.arxiv_2410_09041.lvBirthDeathRates`:
  stochastic Lotka-Volterra birth and death rates splitting intrinsic growth, intraspecies
  competition, and interspecies interactions between birth and death, together with their
  canonical `BirthDeathRates 2` realization and PC3/DU145 prostate cancer cell line benchmarks.
* `Papers.arxiv_2410_09041.lv_det_netGrowth_invariant`,
  `Papers.arxiv_2410_09041.lvTotalRateS_strictAntiOn_gammaS`,
  `Papers.arxiv_2410_09041.lv_clipping_freeze_of_antagonistic`:
  deterministic net-growth invariance across `(δ, γ, σ)`, strict monotonicity of total outgoing
  transition rate in intraspecies birth-regulation weight `γS` (explaining trajectory variance
  reduction), and the antagonistic clipping-freeze plateau when `γS = 1`, `σS = 0`, and
  `αS < 0`.
* `Papers.arxiv_2410_09041.tauLeapingMarginal`,
  `Papers.arxiv_2410_09041.tauLeapingStepMeasure`,
  `Papers.arxiv_2410_09041.tauLeapingStepMeasure_monoculture_R_zero`:
  tau-leaping Skellam step transition measure and probability-1 invariance of monoculture axes.
* `Papers.arxiv_2410_09041.empiricalSurvivalProb`,
  `Papers.arxiv_2410_09041.integral_empiricalSurvivalProb_eq`,
  `Papers.arxiv_2410_09041.mse_empiricalSurvivalProb_le`,
  `Papers.arxiv_2410_09041.perCapitaBirthR`, `Papers.arxiv_2410_09041.perCapitaDeathR`,
  `Papers.arxiv_2410_09041.branchingSurvivalProb`,
  `Papers.arxiv_2410_09041.branching_extinction_fixed_point`,
  `Papers.arxiv_2410_09041.branchingSurvivalProb_strictMono_sigmaR_of_alphaR_pos`,
  `Papers.arxiv_2410_09041.branchingSurvivalProb_strictAnti_sigmaR_of_alphaR_neg`,
  `Papers.arxiv_2410_09041.branchingSurvivalProb_const_sigmaR_of_alphaR_zero`,
  `Papers.arxiv_2410_09041.branchingSurvivalProb_indep_sigmaS`:
  unbiasedness and `O(1/M)` mean-square consistency of the empirical survival probability
  estimator, supercritical branching extinction fixed point, and the interaction-sign dichotomy
  governing monotonicity of resistant-cell survival probability in `σR`.

## Source correspondence

- `revised_unmarked_May2025.tex`:
  Section 2.2 (`\label{sec:model-LV}`, Eqs. (2)–(11), Table 1 `\label{tab:LVsign}`),
  Section 3 (`\label{sec:inference-data}`, tau-leaping simulation and monoculture invariance),
  Section 4.1 (`\label{sec:trajstats}`, trajectory variance sensitivity and DU145 clipping freeze),
  Section 4.2 (`\label{sec:survivalprob}`, Eq. (12) `\eqref{eq:survprob}`, survival probability
  monotonicity), and Appendix A.1 (Table 3 `\label{table:modelparamlist}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace Papers.arxiv_2410_09041

/-! ### Deterministic Two-Species Lotka-Volterra Model and Interaction Classification -/

/-- Parameters `(rS, rR, KS, KR, αS, αR)` of the deterministic two-species Lotka-Volterra system
for sensitive (`S`) and resistant (`R`) subpopulations. -/
@[ext]
structure LVDetParams where
  /-- Intrinsic net growth rate $r_S$ of the sensitive ($S$) subpopulation. -/
  rS : ℝ
  /-- Intrinsic net growth rate $r_R$ of the resistant ($R$) subpopulation. -/
  rR : ℝ
  /-- Carrying capacity $K_S$ of the sensitive ($S$) subpopulation. -/
  KS : ℝ
  /-- Carrying capacity $K_R$ of the resistant ($R$) subpopulation. -/
  KR : ℝ
  /-- Interspecies interaction coefficient $\alpha_S$ of $R$ acting on $S$. -/
  αS : ℝ
  /-- Interspecies interaction coefficient $\alpha_R$ of $S$ acting on $R$. -/
  αR : ℝ

/-- Positivity predicate for deterministic Lotka-Volterra intrinsic growth rates and carrying
capacities: `0 < rS`, `0 < rR`, `0 < KS`, and `0 < KR`. -/
def LVDetParams.IsPositive (p : LVDetParams) : Prop :=
  0 < p.rS ∧ 0 < p.rR ∧ 0 < p.KS ∧ 0 < p.KR

/-- Definitional expansion of `LVDetParams.IsPositive`. -/
theorem LVDetParams.isPositive_def (p : LVDetParams) :
    p.IsPositive = (0 < p.rS ∧ 0 < p.rR ∧ 0 < p.KS ∧ 0 < p.KR) :=
  rfl

/-- Characterization of `LVDetParams.IsPositive`. -/
@[simp, grind =]
theorem LVDetParams.isPositive_iff (p : LVDetParams) :
    p.IsPositive ↔ 0 < p.rS ∧ 0 < p.rR ∧ 0 < p.KS ∧ 0 < p.KR :=
  Iff.rfl

/-- Deterministic Lotka-Volterra net growth rate
`rS * S * (1 - S / KS - αS * (R / KS))` of the sensitive (`S`) subpopulation. -/
def lvNetGrowthS (p : LVDetParams) (S R : ℝ) : ℝ :=
  p.rS * S * (1 - S / p.KS - p.αS * (R / p.KS))

/-- Definitional expansion of `lvNetGrowthS`. -/
theorem lvNetGrowthS_def (p : LVDetParams) (S R : ℝ) :
    lvNetGrowthS p S R = p.rS * S * (1 - S / p.KS - p.αS * (R / p.KS)) :=
  rfl

/-- Deterministic net growth rate of `S` vanishes when `S = 0`. -/
@[simp]
theorem lvNetGrowthS_zero_left (p : LVDetParams) (R : ℝ) :
    lvNetGrowthS p 0 R = 0 := by
  simp [lvNetGrowthS]

/-- Deterministic Lotka-Volterra net growth rate
`rR * R * (1 - R / KR - αR * (S / KR))` of the resistant (`R`) subpopulation. -/
def lvNetGrowthR (p : LVDetParams) (S R : ℝ) : ℝ :=
  p.rR * R * (1 - R / p.KR - p.αR * (S / p.KR))

/-- Definitional expansion of `lvNetGrowthR`. -/
theorem lvNetGrowthR_def (p : LVDetParams) (S R : ℝ) :
    lvNetGrowthR p S R = p.rR * R * (1 - R / p.KR - p.αR * (S / p.KR)) :=
  rfl

/-- Deterministic net growth rate of `R` vanishes when `R = 0`. -/
@[simp]
theorem lvNetGrowthR_zero_right (p : LVDetParams) (S : ℝ) :
    lvNetGrowthR p S 0 = 0 := by
  simp [lvNetGrowthR]

/-- Solution predicate for trajectories `S, R : ℝ → ℝ` solving the coupled two-species
deterministic Lotka-Volterra differential equations on `ℝ`. -/
def IsLVDetSolution (p : LVDetParams) (S R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt S (lvNetGrowthS p (S t) (R t)) t ∧
    HasDerivAt R (lvNetGrowthR p (S t) (R t)) t

/-- Definitional expansion of `IsLVDetSolution`. -/
theorem isLVDetSolution_def (p : LVDetParams) (S R : ℝ → ℝ) :
    IsLVDetSolution p S R =
      (∀ t : ℝ, HasDerivAt S (lvNetGrowthS p (S t) (R t)) t ∧
        HasDerivAt R (lvNetGrowthR p (S t) (R t)) t) :=
  rfl

/-- Characterization of `IsLVDetSolution`. -/
@[simp, grind =]
theorem isLVDetSolution_iff (p : LVDetParams) (S R : ℝ → ℝ) :
    IsLVDetSolution p S R ↔
      ∀ t : ℝ, HasDerivAt S (lvNetGrowthS p (S t) (R t)) t ∧
        HasDerivAt R (lvNetGrowthR p (S t) (R t)) t :=
  Iff.rfl

/-- The extinction state `(0, 0)` is a constant equilibrium solution of `IsLVDetSolution`. -/
theorem isLVDetSolution_zero_zero (p : LVDetParams) :
    IsLVDetSolution p (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro t
  simp only [lvNetGrowthS_zero_left, lvNetGrowthR_zero_right]
  exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩

/-- The `S`-monoculture carrying-capacity state `(KS, 0)` is a constant equilibrium solution when
`KS ≠ 0`. -/
theorem isLVDetSolution_KS_zero {p : LVDetParams} (hKS : p.KS ≠ 0) :
    IsLVDetSolution p (fun _ ↦ p.KS) (fun _ ↦ 0) := by
  intro t
  have hS : lvNetGrowthS p p.KS 0 = 0 := by
    rw [lvNetGrowthS_def]
    field_simp
    ring
  rw [hS, lvNetGrowthR_zero_right]
  exact ⟨hasDerivAt_const t p.KS, hasDerivAt_const t 0⟩

/-- The `R`-monoculture carrying-capacity state `(0, KR)` is a constant equilibrium solution when
`KR ≠ 0`. -/
theorem isLVDetSolution_zero_KR {p : LVDetParams} (hKR : p.KR ≠ 0) :
    IsLVDetSolution p (fun _ ↦ 0) (fun _ ↦ p.KR) := by
  intro t
  have hR : lvNetGrowthR p 0 p.KR = 0 := by
    rw [lvNetGrowthR_def]
    field_simp
    ring
  rw [lvNetGrowthS_zero_left, hR]
  exact ⟨hasDerivAt_const t 0, hasDerivAt_const t p.KR⟩

/-- Nine-regime ecological interaction classification determined by the signs of `(αS, αR)`,
where positive `α` represents interspecies inhibition and negative `α` represents facilitation. -/
inductive InteractionType
  | competitive
  | sAntagonizesR
  | neutral
  | rAntagonizesS
  | mutualistic
  | sCommensalR
  | rCommensalS
  | sAmensalR
  | rAmensalS
  deriving DecidableEq, Repr

/-- Classification of interspecies ecological interactions from `(αS, αR)`. -/
def classifyInteraction (αS αR : ℝ) : InteractionType :=
  if 0 < αS then
    if 0 < αR then .competitive
    else if αR < 0 then .rAntagonizesS
    else .sAmensalR
  else if αS < 0 then
    if 0 < αR then .sAntagonizesR
    else if αR < 0 then .mutualistic
    else .sCommensalR
  else
    if 0 < αR then .rAmensalS
    else if αR < 0 then .rCommensalS
    else .neutral

private lemma classifyInteraction_eq_iff (αS αR : ℝ) (t : InteractionType) :
    classifyInteraction αS αR = t ↔
      match t with
      | .competitive => 0 < αS ∧ 0 < αR
      | .sAntagonizesR => αS < 0 ∧ 0 < αR
      | .neutral => αS = 0 ∧ αR = 0
      | .rAntagonizesS => 0 < αS ∧ αR < 0
      | .mutualistic => αS < 0 ∧ αR < 0
      | .sCommensalR => αS < 0 ∧ αR = 0
      | .rCommensalS => αS = 0 ∧ αR < 0
      | .sAmensalR => 0 < αS ∧ αR = 0
      | .rAmensalS => αS = 0 ∧ 0 < αR := by
  rw [classifyInteraction]
  split_ifs <;> cases t <;>
    simp only [reduceCtorEq, eq_self, true_iff, false_iff]
  all_goals
    first
    | exact ⟨by linarith, by linarith⟩
    | exact fun h ↦ by linarith

/-- Competitive interaction (`0 < αS` and `0 < αR`): both subpopulations inhibit each other. -/
@[simp]
theorem classifyInteraction_eq_competitive_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .competitive ↔ 0 < αS ∧ 0 < αR :=
  classifyInteraction_eq_iff αS αR .competitive

/-- Antagonistic interaction where `S` antagonizes `R` (`αS < 0` and `0 < αR`): `R` promotes `S`
while `S` inhibits `R`. -/
@[simp]
theorem classifyInteraction_eq_sAntagonizesR_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .sAntagonizesR ↔ αS < 0 ∧ 0 < αR :=
  classifyInteraction_eq_iff αS αR .sAntagonizesR

/-- Neutral interaction (`αS = 0` and `αR = 0`): neither subpopulation affects the other. -/
@[simp]
theorem classifyInteraction_eq_neutral_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .neutral ↔ αS = 0 ∧ αR = 0 :=
  classifyInteraction_eq_iff αS αR .neutral

/-- Antagonistic interaction where `R` antagonizes `S` (`0 < αS` and `αR < 0`): `S` promotes `R`
while `R` inhibits `S`. -/
@[simp]
theorem classifyInteraction_eq_rAntagonizesS_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .rAntagonizesS ↔ 0 < αS ∧ αR < 0 :=
  classifyInteraction_eq_iff αS αR .rAntagonizesS

/-- Mutualistic interaction (`αS < 0` and `αR < 0`): both subpopulations promote each other. -/
@[simp]
theorem classifyInteraction_eq_mutualistic_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .mutualistic ↔ αS < 0 ∧ αR < 0 :=
  classifyInteraction_eq_iff αS αR .mutualistic

/-- Commensal interaction where `S` benefits from `R` (`αS < 0`) while `R` is unaffected
(`αR = 0`). -/
@[simp]
theorem classifyInteraction_eq_sCommensalR_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .sCommensalR ↔ αS < 0 ∧ αR = 0 :=
  classifyInteraction_eq_iff αS αR .sCommensalR

/-- Commensal interaction where `R` benefits from `S` (`αR < 0`) while `S` is unaffected
(`αS = 0`). -/
@[simp]
theorem classifyInteraction_eq_rCommensalS_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .rCommensalS ↔ αS = 0 ∧ αR < 0 :=
  classifyInteraction_eq_iff αS αR .rCommensalS

/-- Amensal interaction where `S` is inhibited by `R` (`0 < αS`) while `R` is unaffected
(`αR = 0`). -/
@[simp]
theorem classifyInteraction_eq_sAmensalR_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .sAmensalR ↔ 0 < αS ∧ αR = 0 :=
  classifyInteraction_eq_iff αS αR .sAmensalR

/-- Amensal interaction where `R` is inhibited by `S` (`0 < αR`) while `S` is unaffected
(`αS = 0`). -/
@[simp]
theorem classifyInteraction_eq_rAmensalS_iff (αS αR : ℝ) :
    classifyInteraction αS αR = .rAmensalS ↔ αS = 0 ∧ 0 < αR :=
  classifyInteraction_eq_iff αS αR .rAmensalS

/-! ### Stochastic Lotka-Volterra Birth-Death Rates -/

/-- Full parameter bundle for the two-species stochastic Lotka-Volterra birth-death process,
extending `LVDetParams` with intrinsic turnover parameters `δS, δR ≥ 0`, intraspecies
birth-versus-death weights `γS, γR ∈ [0, 1]`, and interspecies weights `σS, σR ∈ [0, 1]`. -/
@[ext]
structure LVStochParams extends LVDetParams where
  /-- Baseline turnover parameter $\delta_S \ge 0$ for the sensitive ($S$) subpopulation. -/
  δS : ℝ
  /-- Baseline turnover parameter $\delta_R \ge 0$ for the resistant ($R$) subpopulation. -/
  δR : ℝ
  /-- Intraspecies birth-versus-death allocation weight $\gamma_S \in [0, 1]$ for $S$. -/
  γS : ℝ
  /-- Intraspecies birth-versus-death allocation weight $\gamma_R \in [0, 1]$ for $R$. -/
  γR : ℝ
  /-- Interspecies birth-versus-death allocation weight $\sigma_S \in [0, 1]$ for $S$. -/
  σS : ℝ
  /-- Interspecies birth-versus-death allocation weight $\sigma_R \in [0, 1]$ for $R$. -/
  σR : ℝ

/-- Admissibility predicate for stochastic Lotka-Volterra parameters: positive deterministic rates
and carrying capacities, `0 ≤ δS`, `0 ≤ δR`, and weights `γS, γR, σS, σR ∈ [0, 1]`. -/
def LVStochParams.IsAdmissible (p : LVStochParams) : Prop :=
  p.toLVDetParams.IsPositive ∧ 0 ≤ p.δS ∧ 0 ≤ p.δR ∧
    p.γS ∈ Set.Icc 0 1 ∧ p.γR ∈ Set.Icc 0 1 ∧ p.σS ∈ Set.Icc 0 1 ∧ p.σR ∈ Set.Icc 0 1

/-- Definitional expansion of `LVStochParams.IsAdmissible`. -/
theorem LVStochParams.isAdmissible_def (p : LVStochParams) :
    p.IsAdmissible =
      (p.toLVDetParams.IsPositive ∧ 0 ≤ p.δS ∧ 0 ≤ p.δR ∧
        p.γS ∈ Set.Icc 0 1 ∧ p.γR ∈ Set.Icc 0 1 ∧ p.σS ∈ Set.Icc 0 1 ∧ p.σR ∈ Set.Icc 0 1) :=
  rfl

/-- Characterization of `LVStochParams.IsAdmissible`. -/
@[simp, grind =]
theorem LVStochParams.isAdmissible_iff (p : LVStochParams) :
    p.IsAdmissible ↔
      p.toLVDetParams.IsPositive ∧ 0 ≤ p.δS ∧ 0 ≤ p.δR ∧
        p.γS ∈ Set.Icc 0 1 ∧ p.γR ∈ Set.Icc 0 1 ∧ p.σS ∈ Set.Icc 0 1 ∧ p.σR ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Unclipped birth rate of the sensitive (`S`) subpopulation at state `(S, R)`. -/
def lvBirthRawS (p : LVStochParams) (S R : ℝ) : ℝ :=
  (1 + p.δS) * p.rS * S - p.γS * (p.rS / p.KS) * S ^ 2 -
    p.σS * p.αS * (p.rS / p.KS) * R * S

/-- Definitional expansion of `lvBirthRawS`. -/
theorem lvBirthRawS_def (p : LVStochParams) (S R : ℝ) :
    lvBirthRawS p S R =
      (1 + p.δS) * p.rS * S - p.γS * (p.rS / p.KS) * S ^ 2 -
        p.σS * p.αS * (p.rS / p.KS) * R * S :=
  rfl

/-- Unclipped death rate of the sensitive (`S`) subpopulation at state `(S, R)`. -/
def lvDeathRawS (p : LVStochParams) (S R : ℝ) : ℝ :=
  p.δS * p.rS * S + (1 - p.γS) * (p.rS / p.KS) * S ^ 2 +
    (1 - p.σS) * p.αS * (p.rS / p.KS) * R * S

/-- Definitional expansion of `lvDeathRawS`. -/
theorem lvDeathRawS_def (p : LVStochParams) (S R : ℝ) :
    lvDeathRawS p S R =
      p.δS * p.rS * S + (1 - p.γS) * (p.rS / p.KS) * S ^ 2 +
        (1 - p.σS) * p.αS * (p.rS / p.KS) * R * S :=
  rfl

/-- Unclipped birth rate of the resistant (`R`) subpopulation at state `(S, R)`. -/
def lvBirthRawR (p : LVStochParams) (S R : ℝ) : ℝ :=
  (1 + p.δR) * p.rR * R - p.γR * (p.rR / p.KR) * R ^ 2 -
    p.σR * p.αR * (p.rR / p.KR) * S * R

/-- Definitional expansion of `lvBirthRawR`. -/
theorem lvBirthRawR_def (p : LVStochParams) (S R : ℝ) :
    lvBirthRawR p S R =
      (1 + p.δR) * p.rR * R - p.γR * (p.rR / p.KR) * R ^ 2 -
        p.σR * p.αR * (p.rR / p.KR) * S * R :=
  rfl

/-- Unclipped death rate of the resistant (`R`) subpopulation at state `(S, R)`. -/
def lvDeathRawR (p : LVStochParams) (S R : ℝ) : ℝ :=
  p.δR * p.rR * R + (1 - p.γR) * (p.rR / p.KR) * R ^ 2 +
    (1 - p.σR) * p.αR * (p.rR / p.KR) * S * R

/-- Definitional expansion of `lvDeathRawR`. -/
theorem lvDeathRawR_def (p : LVStochParams) (S R : ℝ) :
    lvDeathRawR p S R =
      p.δR * p.rR * R + (1 - p.γR) * (p.rR / p.KR) * R ^ 2 +
        (1 - p.σR) * p.αR * (p.rR / p.KR) * S * R :=
  rfl

@[simp]
theorem lvBirthRawS_zero_left (p : LVStochParams) (R : ℝ) : lvBirthRawS p 0 R = 0 := by
  simp [lvBirthRawS]

@[simp]
theorem lvDeathRawS_zero_left (p : LVStochParams) (R : ℝ) : lvDeathRawS p 0 R = 0 := by
  simp [lvDeathRawS]

@[simp]
theorem lvBirthRawR_zero_right (p : LVStochParams) (S : ℝ) : lvBirthRawR p S 0 = 0 := by
  simp [lvBirthRawR]

@[simp]
theorem lvDeathRawR_zero_right (p : LVStochParams) (S : ℝ) : lvDeathRawR p S 0 = 0 := by
  simp [lvDeathRawR]

/-- Monoculture reduction of `lvBirthRawS` when `R = 0`, independent of `σS` and `αS`. -/
theorem lvBirthRawS_zero_right (p : LVStochParams) (S : ℝ) :
    lvBirthRawS p S 0 = (1 + p.δS) * p.rS * S - p.γS * (p.rS / p.KS) * S ^ 2 := by
  simp [lvBirthRawS]

/-- Monoculture reduction of `lvDeathRawS` when `R = 0`, independent of `σS` and `αS`. -/
theorem lvDeathRawS_zero_right (p : LVStochParams) (S : ℝ) :
    lvDeathRawS p S 0 = p.δS * p.rS * S + (1 - p.γS) * (p.rS / p.KS) * S ^ 2 := by
  simp [lvDeathRawS]

/-- Monoculture reduction of `lvBirthRawR` when `S = 0`, independent of `σR` and `αR`. -/
theorem lvBirthRawR_zero_left (p : LVStochParams) (R : ℝ) :
    lvBirthRawR p 0 R = (1 + p.δR) * p.rR * R - p.γR * (p.rR / p.KR) * R ^ 2 := by
  simp [lvBirthRawR]

/-- Monoculture reduction of `lvDeathRawR` when `S = 0`, independent of `σR` and `αR`. -/
theorem lvDeathRawR_zero_left (p : LVStochParams) (R : ℝ) :
    lvDeathRawR p 0 R = p.δR * p.rR * R + (1 - p.γR) * (p.rR / p.KR) * R ^ 2 := by
  simp [lvDeathRawR]

/-- Nonnegative clipped birth rate `λ_S(S, R) = max (lvBirthRawS p S R) 0` of type `S`. -/
def lvBirthRateS (p : LVStochParams) (S R : ℝ) : ℝ :=
  max (lvBirthRawS p S R) 0

/-- Nonnegative clipped death rate `μ_S(S, R) = max (lvDeathRawS p S R) 0` of type `S`. -/
def lvDeathRateS (p : LVStochParams) (S R : ℝ) : ℝ :=
  max (lvDeathRawS p S R) 0

/-- Nonnegative clipped birth rate `λ_R(S, R) = max (lvBirthRawR p S R) 0` of type `R`. -/
def lvBirthRateR (p : LVStochParams) (S R : ℝ) : ℝ :=
  max (lvBirthRawR p S R) 0

/-- Nonnegative clipped death rate `μ_R(S, R) = max (lvDeathRawR p S R) 0` of type `R`. -/
def lvDeathRateR (p : LVStochParams) (S R : ℝ) : ℝ :=
  max (lvDeathRawR p S R) 0

theorem lvBirthRateS_def (p : LVStochParams) (S R : ℝ) :
    lvBirthRateS p S R = max (lvBirthRawS p S R) 0 := rfl

theorem lvDeathRateS_def (p : LVStochParams) (S R : ℝ) :
    lvDeathRateS p S R = max (lvDeathRawS p S R) 0 := rfl

theorem lvBirthRateR_def (p : LVStochParams) (S R : ℝ) :
    lvBirthRateR p S R = max (lvBirthRawR p S R) 0 := rfl

theorem lvDeathRateR_def (p : LVStochParams) (S R : ℝ) :
    lvDeathRateR p S R = max (lvDeathRawR p S R) 0 := rfl

@[simp]
theorem lvBirthRateS_nonneg (p : LVStochParams) (S R : ℝ) : 0 ≤ lvBirthRateS p S R :=
  le_max_right _ 0

@[simp]
theorem lvDeathRateS_nonneg (p : LVStochParams) (S R : ℝ) : 0 ≤ lvDeathRateS p S R :=
  le_max_right _ 0

@[simp]
theorem lvBirthRateR_nonneg (p : LVStochParams) (S R : ℝ) : 0 ≤ lvBirthRateR p S R :=
  le_max_right _ 0

@[simp]
theorem lvDeathRateR_nonneg (p : LVStochParams) (S R : ℝ) : 0 ≤ lvDeathRateR p S R :=
  le_max_right _ 0

@[simp]
theorem lvBirthRateS_zero_left (p : LVStochParams) (R : ℝ) : lvBirthRateS p 0 R = 0 := by
  simp [lvBirthRateS]

@[simp]
theorem lvDeathRateS_zero_left (p : LVStochParams) (R : ℝ) : lvDeathRateS p 0 R = 0 := by
  simp [lvDeathRateS]

@[simp]
theorem lvBirthRateR_zero_right (p : LVStochParams) (S : ℝ) : lvBirthRateR p S 0 = 0 := by
  simp [lvBirthRateR]

@[simp]
theorem lvDeathRateR_zero_right (p : LVStochParams) (S : ℝ) : lvDeathRateR p S 0 = 0 := by
  simp [lvDeathRateR]

/-- Canonical `BirthDeathRates 2` instance realizing the two-type Lotka-Volterra birth-death
process with index `0` representing `S` and index `1` representing `R`. -/
def lvBirthDeathRates (p : LVStochParams) : BirthDeathRates 2 where
  birthRate x k := if k = 0 then lvBirthRateS p (x 0) (x 1) else lvBirthRateR p (x 0) (x 1)
  deathRate x k := if k = 0 then lvDeathRateS p (x 0) (x 1) else lvDeathRateR p (x 0) (x 1)
  birthRate_nonneg x k := by
    fin_cases k
    · exact lvBirthRateS_nonneg p _ _
    · exact lvBirthRateR_nonneg p _ _
  deathRate_nonneg x k := by
    fin_cases k
    · exact lvDeathRateS_nonneg p _ _
    · exact lvDeathRateR_nonneg p _ _
  deathRate_eq_zero_of_zero x k hx := by
    fin_cases k
    · change x 0 = 0 at hx
      simp [hx]
    · change x 1 = 0 at hx
      simp [hx]

@[simp]
theorem lvBirthDeathRates_birthRate_zero (p : LVStochParams) (x : Fin 2 → ℤ) :
    (lvBirthDeathRates p).birthRate x 0 = lvBirthRateS p (x 0) (x 1) :=
  rfl

@[simp]
theorem lvBirthDeathRates_birthRate_one (p : LVStochParams) (x : Fin 2 → ℤ) :
    (lvBirthDeathRates p).birthRate x 1 = lvBirthRateR p (x 0) (x 1) :=
  rfl

@[simp]
theorem lvBirthDeathRates_deathRate_zero (p : LVStochParams) (x : Fin 2 → ℤ) :
    (lvBirthDeathRates p).deathRate x 0 = lvDeathRateS p (x 0) (x 1) :=
  rfl

@[simp]
theorem lvBirthDeathRates_deathRate_one (p : LVStochParams) (x : Fin 2 → ℤ) :
    (lvBirthDeathRates p).deathRate x 1 = lvDeathRateR p (x 0) (x 1) :=
  rfl

/-- Prostate cancer PC3 cell line parameter family (competitive regime `αS = 0.027`,
`αR = 0.159`). -/
def pc3Params (γS γR σS σR : ℝ) : LVStochParams where
  rS := 0.293
  rR := 0.363
  KS := 843
  KR := 2217
  αS := 0.027
  αR := 0.159
  δS := 0.3784
  δR := 0.3396
  γS := γS
  γR := γR
  σS := σS
  σR := σR

/-- Admissibility of `pc3Params` whenever all four splitting weights lie in `[0, 1]`. -/
theorem pc3Params_isAdmissible {γS γR σS σR : ℝ}
    (hγS : γS ∈ Set.Icc 0 1) (hγR : γR ∈ Set.Icc 0 1)
    (hσS : σS ∈ Set.Icc 0 1) (hσR : σR ∈ Set.Icc 0 1) :
    (pc3Params γS γR σS σR).IsAdmissible := by
  refine ⟨⟨by norm_num [pc3Params], by norm_num [pc3Params], by norm_num [pc3Params],
    by norm_num [pc3Params]⟩, by norm_num [pc3Params], by norm_num [pc3Params],
    hγS, hγR, hσS, hσR⟩

/-- The PC3 cell line belongs to the competitive interaction regime. -/
theorem pc3Params_interaction (γS γR σS σR : ℝ) :
    classifyInteraction (pc3Params γS γR σS σR).αS (pc3Params γS γR σS σR).αR =
      .competitive :=
  (classifyInteraction_eq_competitive_iff _ _).2
    ⟨by norm_num [pc3Params], by norm_num [pc3Params]⟩

/-- Prostate cancer DU145 cell line parameter family (`S` antagonizes `R` regime `αS = -0.501`,
`αR = 0.221`). -/
def du145Params (γS γR σS σR : ℝ) : LVStochParams where
  rS := 0.306
  rR := 0.21
  KS := 724
  KR := 1388
  αS := -0.501
  αR := 0.221
  δS := 0.3784
  δR := 0.3396
  γS := γS
  γR := γR
  σS := σS
  σR := σR

/-- Admissibility of `du145Params` whenever all four splitting weights lie in `[0, 1]`. -/
theorem du145Params_isAdmissible {γS γR σS σR : ℝ}
    (hγS : γS ∈ Set.Icc 0 1) (hγR : γR ∈ Set.Icc 0 1)
    (hσS : σS ∈ Set.Icc 0 1) (hσR : σR ∈ Set.Icc 0 1) :
    (du145Params γS γR σS σR).IsAdmissible := by
  refine ⟨⟨by norm_num [du145Params], by norm_num [du145Params], by norm_num [du145Params],
    by norm_num [du145Params]⟩, by norm_num [du145Params], by norm_num [du145Params],
    hγS, hγR, hσS, hσR⟩

/-- The DU145 cell line belongs to the `S` antagonizes `R` interaction regime. -/
theorem du145Params_interaction (γS γR σS σR : ℝ) :
    classifyInteraction (du145Params γS γR σS σR).αS (du145Params γS γR σS σR).αR =
      .sAntagonizesR :=
  (classifyInteraction_eq_sAntagonizesR_iff _ _).2
    ⟨by norm_num [du145Params], by norm_num [du145Params]⟩

/-! ### Deterministic Net-Growth Cancellation vs. Stochastic Total-Rate Separation -/

/-- Exact cancellation of `(δS, γS, σS)` in the unclipped net growth rate of `S` when `KS ≠ 0`. -/
theorem lvBirthRawS_sub_lvDeathRawS (p : LVStochParams) (S R : ℝ) (hKS : p.KS ≠ 0) :
    lvBirthRawS p S R - lvDeathRawS p S R = lvNetGrowthS p.toLVDetParams S R := by
  rw [lvBirthRawS_def, lvDeathRawS_def, lvNetGrowthS_def]
  field_simp
  ring

/-- Exact cancellation of `(δR, γR, σR)` in the unclipped net growth rate of `R` when `KR ≠ 0`. -/
theorem lvBirthRawR_sub_lvDeathRawR (p : LVStochParams) (S R : ℝ) (hKR : p.KR ≠ 0) :
    lvBirthRawR p S R - lvDeathRawR p S R = lvNetGrowthR p.toLVDetParams S R := by
  rw [lvBirthRawR_def, lvDeathRawR_def, lvNetGrowthR_def]
  field_simp
  ring

/-- In the unclipped regime where both raw rates of `S` are nonnegative, `λ_S - μ_S` equals the
deterministic Lotka-Volterra net growth rate of `S`. -/
theorem lvBirthRateS_sub_lvDeathRateS_of_nonneg (p : LVStochParams) (S R : ℝ)
    (hb : 0 ≤ lvBirthRawS p S R) (hd : 0 ≤ lvDeathRawS p S R) (hKS : p.KS ≠ 0) :
    lvBirthRateS p S R - lvDeathRateS p S R = lvNetGrowthS p.toLVDetParams S R := by
  rw [lvBirthRateS_def, lvDeathRateS_def, max_eq_left hb, max_eq_left hd,
    lvBirthRawS_sub_lvDeathRawS p S R hKS]

/-- In the unclipped regime where both raw rates of `R` are nonnegative, `λ_R - μ_R` equals the
deterministic Lotka-Volterra net growth rate of `R`. -/
theorem lvBirthRateR_sub_lvDeathRateR_of_nonneg (p : LVStochParams) (S R : ℝ)
    (hb : 0 ≤ lvBirthRawR p S R) (hd : 0 ≤ lvDeathRawR p S R) (hKR : p.KR ≠ 0) :
    lvBirthRateR p S R - lvDeathRateR p S R = lvNetGrowthR p.toLVDetParams S R := by
  rw [lvBirthRateR_def, lvDeathRateR_def, max_eq_left hb, max_eq_left hd,
    lvBirthRawR_sub_lvDeathRawR p S R hKR]

/-- Deterministic non-identifiability of `(δS, δR, γS, γR, σS, σR)`: any two stochastic
parameter sets sharing `toLVDetParams` have identical unclipped net growth rates. -/
theorem lv_det_netGrowth_invariant {p₁ p₂ : LVStochParams}
    (hdet : p₁.toLVDetParams = p₂.toLVDetParams)
    (hKS : p₁.KS ≠ 0) (hKR : p₁.KR ≠ 0) (S R : ℝ) :
    lvBirthRawS p₁ S R - lvDeathRawS p₁ S R = lvBirthRawS p₂ S R - lvDeathRawS p₂ S R ∧
      lvBirthRawR p₁ S R - lvDeathRawR p₁ S R = lvBirthRawR p₂ S R - lvDeathRawR p₂ S R := by
  have hKS₂ : p₂.KS ≠ 0 := by simpa [← hdet] using hKS
  have hKR₂ : p₂.KR ≠ 0 := by simpa [← hdet] using hKR
  rw [lvBirthRawS_sub_lvDeathRawS p₁ S R hKS, lvBirthRawS_sub_lvDeathRawS p₂ S R hKS₂,
    lvBirthRawR_sub_lvDeathRawR p₁ S R hKR, lvBirthRawR_sub_lvDeathRawR p₂ S R hKR₂, hdet]
  exact ⟨rfl, rfl⟩

/-- Exact formula for the total outgoing transition rate `λ_S + μ_S` of subpopulation `S` in the
unclipped regime. -/
theorem lvBirthRateS_add_lvDeathRateS_of_nonneg (p : LVStochParams) (S R : ℝ)
    (hb : 0 ≤ lvBirthRawS p S R) (hd : 0 ≤ lvDeathRawS p S R) :
    lvBirthRateS p S R + lvDeathRateS p S R =
      (1 + 2 * p.δS) * p.rS * S + (1 - 2 * p.γS) * (p.rS / p.KS) * S ^ 2 +
        (1 - 2 * p.σS) * p.αS * (p.rS / p.KS) * R * S := by
  rw [lvBirthRateS_def, lvDeathRateS_def, max_eq_left hb, max_eq_left hd,
    lvBirthRawS_def, lvDeathRawS_def]
  ring

/-- Exact formula for the total outgoing transition rate `λ_R + μ_R` of subpopulation `R` in the
unclipped regime. -/
theorem lvBirthRateR_add_lvDeathRateR_of_nonneg (p : LVStochParams) (S R : ℝ)
    (hb : 0 ≤ lvBirthRawR p S R) (hd : 0 ≤ lvDeathRawR p S R) :
    lvBirthRateR p S R + lvDeathRateR p S R =
      (1 + 2 * p.δR) * p.rR * R + (1 - 2 * p.γR) * (p.rR / p.KR) * R ^ 2 +
        (1 - 2 * p.σR) * p.αR * (p.rR / p.KR) * S * R := by
  rw [lvBirthRateR_def, lvDeathRateR_def, max_eq_left hb, max_eq_left hd,
    lvBirthRawR_def, lvDeathRawR_def]
  ring

/-- Shifting intraspecies competition of `S` from death (`γS = 0`) to birth (`γS = 1`) strictly
decreases the total jump rate `λ_S + μ_S` across the unclipped regime when `0 < rS`, `0 < KS`,
and `0 < S`. -/
theorem lvTotalRateS_strictAntiOn_gammaS (p : LVStochParams) {S R : ℝ}
    (hrS : 0 < p.rS) (hKS : 0 < p.KS) (hS : 0 < S) :
    StrictAntiOn
      (fun γ ↦ lvBirthRateS { p with γS := γ } S R + lvDeathRateS { p with γS := γ } S R)
      {γ : ℝ | 0 ≤ lvBirthRawS { p with γS := γ } S R ∧
        0 ≤ lvDeathRawS { p with γS := γ } S R} := by
  rintro γ₁ ⟨hb₁, hd₁⟩ γ₂ ⟨hb₂, hd₂⟩ hγ
  dsimp only
  rw [lvBirthRateS_add_lvDeathRateS_of_nonneg { p with γS := γ₁ } S R hb₁ hd₁,
    lvBirthRateS_add_lvDeathRateS_of_nonneg { p with γS := γ₂ } S R hb₂ hd₂]
  have hdiff :
      ((1 + 2 * p.δS) * p.rS * S + (1 - 2 * γ₁) * (p.rS / p.KS) * S ^ 2 +
        (1 - 2 * p.σS) * p.αS * (p.rS / p.KS) * R * S) -
      ((1 + 2 * p.δS) * p.rS * S + (1 - 2 * γ₂) * (p.rS / p.KS) * S ^ 2 +
        (1 - 2 * p.σS) * p.αS * (p.rS / p.KS) * R * S) =
      2 * (γ₂ - γ₁) * (p.rS / p.KS) * S ^ 2 := by
    ring
  have hpos : 0 < 2 * (γ₂ - γ₁) * (p.rS / p.KS) * S ^ 2 := by positivity
  linarith

/-- Increasing `γS` in the unclipped regime strictly decreases `λ_S + μ_S` while leaving the
net growth rate `λ_S - μ_S` invariant. -/
theorem lvTotalRateS_lt_and_netGrowth_eq_of_gammaS_lt {p : LVStochParams} {γ₁ γ₂ S R : ℝ}
    (hrS : 0 < p.rS) (hKS : 0 < p.KS) (hS : 0 < S) (hγ : γ₁ < γ₂)
    (hb₁ : 0 ≤ lvBirthRawS { p with γS := γ₁ } S R)
    (hd₁ : 0 ≤ lvDeathRawS { p with γS := γ₁ } S R)
    (hb₂ : 0 ≤ lvBirthRawS { p with γS := γ₂ } S R)
    (hd₂ : 0 ≤ lvDeathRawS { p with γS := γ₂ } S R) :
    lvBirthRateS { p with γS := γ₂ } S R + lvDeathRateS { p with γS := γ₂ } S R <
        lvBirthRateS { p with γS := γ₁ } S R + lvDeathRateS { p with γS := γ₁ } S R ∧
      lvBirthRateS { p with γS := γ₂ } S R - lvDeathRateS { p with γS := γ₂ } S R =
        lvBirthRateS { p with γS := γ₁ } S R - lvDeathRateS { p with γS := γ₁ } S R := by
  refine ⟨lvTotalRateS_strictAntiOn_gammaS p hrS hKS hS ⟨hb₁, hd₁⟩ ⟨hb₂, hd₂⟩ hγ, ?_⟩
  rw [lvBirthRateS_sub_lvDeathRateS_of_nonneg { p with γS := γ₂ } S R hb₂ hd₂ hKS.ne',
    lvBirthRateS_sub_lvDeathRateS_of_nonneg { p with γS := γ₁ } S R hb₁ hd₁ hKS.ne']

/-- Shifting intraspecies competition of `R` from death (`γR = 0`) to birth (`γR = 1`) strictly
decreases the total jump rate `λ_R + μ_R` across the unclipped regime when `0 < rR`, `0 < KR`,
and `0 < R`. -/
theorem lvTotalRateR_strictAntiOn_gammaR (p : LVStochParams) {S R : ℝ}
    (hrR : 0 < p.rR) (hKR : 0 < p.KR) (hR : 0 < R) :
    StrictAntiOn
      (fun γ ↦ lvBirthRateR { p with γR := γ } S R + lvDeathRateR { p with γR := γ } S R)
      {γ : ℝ | 0 ≤ lvBirthRawR { p with γR := γ } S R ∧
        0 ≤ lvDeathRawR { p with γR := γ } S R} := by
  rintro γ₁ ⟨hb₁, hd₁⟩ γ₂ ⟨hb₂, hd₂⟩ hγ
  dsimp only
  rw [lvBirthRateR_add_lvDeathRateR_of_nonneg { p with γR := γ₁ } S R hb₁ hd₁,
    lvBirthRateR_add_lvDeathRateR_of_nonneg { p with γR := γ₂ } S R hb₂ hd₂]
  have hdiff :
      ((1 + 2 * p.δR) * p.rR * R + (1 - 2 * γ₁) * (p.rR / p.KR) * R ^ 2 +
        (1 - 2 * p.σR) * p.αR * (p.rR / p.KR) * S * R) -
      ((1 + 2 * p.δR) * p.rR * R + (1 - 2 * γ₂) * (p.rR / p.KR) * R ^ 2 +
        (1 - 2 * p.σR) * p.αR * (p.rR / p.KR) * S * R) =
      2 * (γ₂ - γ₁) * (p.rR / p.KR) * R ^ 2 := by
    ring
  have hpos : 0 < 2 * (γ₂ - γ₁) * (p.rR / p.KR) * R ^ 2 := by positivity
  linarith

/-- Antagonistic clipping-freeze phenomenon: when `αS < 0`, `γS = 1`, and `σS = 0`, once `S`
reaches `(1 + δS) * KS` and `R` reaches `-δS * KS / αS` (with `0 ≤ S`), both the clipped birth
rate `λ_S(S, R)` and the clipped death rate `μ_S(S, R)` vanish identically, freezing the
stochastic `S` population (`λ_S - μ_S = 0`). -/
theorem lv_clipping_freeze_of_antagonistic {p : LVStochParams} {S R : ℝ}
    (hαS : p.αS < 0) (hrS : 0 < p.rS) (hKS : 0 < p.KS)
    (hγS : p.γS = 1) (hσS : p.σS = 0)
    (hS0 : 0 ≤ S) (hS : (1 + p.δS) * p.KS ≤ S) (hR : -p.δS * p.KS / p.αS ≤ R) :
    lvBirthRateS p S R = 0 ∧ lvDeathRateS p S R = 0 ∧
      lvBirthRateS p S R - lvDeathRateS p S R = 0 := by
  have hKS_ne : p.KS ≠ 0 := hKS.ne'
  have hαS_ne : p.αS ≠ 0 := hαS.ne
  have hbirth_raw : lvBirthRawS p S R ≤ 0 := by
    have hfac : lvBirthRawS p S R =
        (p.rS / p.KS) * S * ((1 + p.δS) * p.KS - S) := by
      rw [lvBirthRawS_def, hγS, hσS]
      field_simp
      ring
    rw [hfac]
    have h1 : 0 ≤ (p.rS / p.KS) * S := mul_nonneg (div_nonneg hrS.le hKS.le) hS0
    have h2 : (1 + p.δS) * p.KS - S ≤ 0 := sub_nonpos.mpr hS
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hdeath_raw : lvDeathRawS p S R ≤ 0 := by
    have hfac : lvDeathRawS p S R =
        (p.rS / p.KS) * S * (p.δS * p.KS + p.αS * R) := by
      rw [lvDeathRawS_def, hγS, hσS]
      field_simp
      ring
    rw [hfac]
    have h1 : 0 ≤ (p.rS / p.KS) * S := mul_nonneg (div_nonneg hrS.le hKS.le) hS0
    have hmul : p.αS * R ≤ p.αS * (-p.δS * p.KS / p.αS) :=
      mul_le_mul_of_nonpos_left hR hαS.le
    have hcancel : p.αS * (-p.δS * p.KS / p.αS) = -p.δS * p.KS := by
      field_simp
    have h2 : p.δS * p.KS + p.αS * R ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hb0 : lvBirthRateS p S R = 0 := max_eq_right hbirth_raw
  have hd0 : lvDeathRateS p S R = 0 := max_eq_right hdeath_raw
  exact ⟨hb0, hd0, by rw [hb0, hd0, sub_zero]⟩

/-- At the clipping threshold `S = (1 + δS) * KS` with `-δS * KS / αS < R` and `αS < 0`, the
deterministic net growth rate `lvNetGrowthS` remains strictly positive even though the clipped
stochastic rates freeze at zero when `γS = 1` and `σS = 0`. -/
theorem lvNetGrowthS_pos_at_clipping_threshold {p : LVDetParams} {δS R : ℝ}
    (hαS : p.αS < 0) (hrS : 0 < p.rS) (hKS : 0 < p.KS) (hδS : 0 ≤ δS)
    (hR : -δS * p.KS / p.αS < R) :
    0 < lvNetGrowthS p ((1 + δS) * p.KS) R := by
  have hKS_ne : p.KS ≠ 0 := hKS.ne'
  have hαS_ne : p.αS ≠ 0 := hαS.ne
  have hfac : lvNetGrowthS p ((1 + δS) * p.KS) R =
      p.rS * (1 + δS) * (-(δS * p.KS + p.αS * R)) := by
    rw [lvNetGrowthS_def]
    field_simp
    ring
  rw [hfac]
  have hmul : p.αS * R < p.αS * (-δS * p.KS / p.αS) :=
    mul_lt_mul_of_neg_left hR hαS
  have hcancel : p.αS * (-δS * p.KS / p.αS) = -δS * p.KS := by
    field_simp
  have hneg : 0 < -(δS * p.KS + p.αS * R) := by linarith
  positivity

/-- Concrete DU145 clipping-freeze witness: for `du145Params 1 1 0 0` at
`S = (1 + 0.3784) * 724` and `R = 600`, both stochastic rates of `S` vanish while deterministic
net growth remains strictly positive. -/
theorem du145_clipping_freeze_witness :
    let p := du145Params 1 1 0 0
    let S := (1 + p.δS) * p.KS
    let R : ℝ := 600
    lvBirthRateS p S R = 0 ∧ lvDeathRateS p S R = 0 ∧
      0 < lvNetGrowthS p.toLVDetParams S R := by
  intro p S R
  have hfr := lv_clipping_freeze_of_antagonistic (p := p) (S := S) (R := R)
    (by norm_num [p, du145Params]) (by norm_num [p, du145Params]) (by norm_num [p, du145Params])
    rfl rfl (by norm_num [S, p, du145Params]) le_rfl (by norm_num [R, p, du145Params])
  have hdet := lvNetGrowthS_pos_at_clipping_threshold (p := p.toLVDetParams) (δS := p.δS)
    (R := R) (by norm_num [p, du145Params]) (by norm_num [p, du145Params])
    (by norm_num [p, du145Params]) (by norm_num [p, du145Params])
    (by norm_num [R, p, du145Params])
  exact ⟨hfr.1, hfr.2.1, hdet⟩

/-! ### Tau-Leaping Step Measure and Monoculture Invariance -/

/-- One-dimensional tau-leaping increment distribution over step `dt` for birth rate `rateB` and
death rate `rateD`, given by the Skellam law of independent Poisson birth and death counts. -/
def tauLeapingMarginal (rateB rateD : ℝ) (dt : ℝ≥0) : Measure ℤ :=
  TauCeti.Probability.skellamMeasure (Real.toNNReal rateB * dt) (Real.toNNReal rateD * dt)

/-- Definitional expansion of `tauLeapingMarginal`. -/
theorem tauLeapingMarginal_def (rateB rateD : ℝ) (dt : ℝ≥0) :
    tauLeapingMarginal rateB rateD dt =
      TauCeti.Probability.skellamMeasure (Real.toNNReal rateB * dt) (Real.toNNReal rateD * dt) :=
  rfl

/-- Every `tauLeapingMarginal` is a probability measure. -/
instance (rateB rateD : ℝ) (dt : ℝ≥0) :
    IsProbabilityMeasure (tauLeapingMarginal rateB rateD dt) := by
  rw [tauLeapingMarginal_def]
  infer_instance

/-- When both birth and death rates vanish, `tauLeapingMarginal` concentrates on `0`. -/
@[simp]
theorem tauLeapingMarginal_zero_zero (dt : ℝ≥0) :
    tauLeapingMarginal 0 0 dt = Measure.dirac 0 := by
  simp [tauLeapingMarginal_def]

/-- Expected increment under `tauLeapingMarginal` for nonnegative rates `rateB` and `rateD`. -/
theorem integral_tauLeapingMarginal_eq {rateB rateD : ℝ} (hB : 0 ≤ rateB) (hD : 0 ≤ rateD)
    (dt : ℝ≥0) :
    ∫ z : ℤ, (z : ℝ) ∂tauLeapingMarginal rateB rateD dt = (dt : ℝ) * (rateB - rateD) := by
  rw [tauLeapingMarginal_def, TauCeti.Probability.integral_intCast_skellamMeasure]
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ hB, Real.coe_toNNReal _ hD]
  ring

/-- Increment variance under `tauLeapingMarginal` for nonnegative rates `rateB` and `rateD`. -/
theorem variance_tauLeapingMarginal_eq {rateB rateD : ℝ} (hB : 0 ≤ rateB) (hD : 0 ≤ rateD)
    (dt : ℝ≥0) :
    variance (Int.cast : ℤ → ℝ) (tauLeapingMarginal rateB rateD dt) =
      (dt : ℝ) * (rateB + rateD) := by
  rw [tauLeapingMarginal_def, TauCeti.Probability.variance_intCast_skellamMeasure]
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ hB, Real.coe_toNNReal _ hD]
  ring

/-- Single-step tau-leaping transition distribution on `ℤ × ℤ` from state `x = (S, R)` over time
step `dt`, updating `S` and `R` by independent Skellam increments. -/
def tauLeapingStepMeasure (p : LVStochParams) (dt : ℝ≥0) (x : ℤ × ℤ) :
    Measure (ℤ × ℤ) :=
  ((tauLeapingMarginal (lvBirthRateS p x.1 x.2) (lvDeathRateS p x.1 x.2) dt).prod
    (tauLeapingMarginal (lvBirthRateR p x.1 x.2) (lvDeathRateR p x.1 x.2) dt)).map
      (fun d : ℤ × ℤ ↦ (x.1 + d.1, x.2 + d.2))

/-- Definitional expansion of `tauLeapingStepMeasure`. -/
theorem tauLeapingStepMeasure_def (p : LVStochParams) (dt : ℝ≥0) (x : ℤ × ℤ) :
    tauLeapingStepMeasure p dt x =
      ((tauLeapingMarginal (lvBirthRateS p x.1 x.2) (lvDeathRateS p x.1 x.2) dt).prod
        (tauLeapingMarginal (lvBirthRateR p x.1 x.2) (lvDeathRateR p x.1 x.2) dt)).map
          (fun d : ℤ × ℤ ↦ (x.1 + d.1, x.2 + d.2)) :=
  rfl

/-- Every single-step tau-leaping transition measure is a probability measure. -/
instance (p : LVStochParams) (dt : ℝ≥0) (x : ℤ × ℤ) :
    IsProbabilityMeasure (tauLeapingStepMeasure p dt x) := by
  refine ⟨?_⟩
  rw [tauLeapingStepMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Explicit probability-measure theorem for `tauLeapingStepMeasure`. -/
theorem tauLeapingStepMeasure_isProbabilityMeasure (p : LVStochParams) (dt : ℝ≥0) (x : ℤ × ℤ) :
    IsProbabilityMeasure (tauLeapingStepMeasure p dt x) :=
  inferInstance

/-- Monoculture invariance of the `S`-axis: starting from any state `x` with `x.2 = 0`, a
single tau-leaping step stays on `{y | y.2 = 0}` with probability `1`. -/
theorem tauLeapingStepMeasure_monoculture_R_zero (p : LVStochParams) (dt : ℝ≥0)
    {x : ℤ × ℤ} (hx : x.2 = 0) :
    tauLeapingStepMeasure p dt x {y : ℤ × ℤ | y.2 = 0} = 1 := by
  have hR : tauLeapingMarginal (lvBirthRateR p x.1 x.2) (lvDeathRateR p x.1 x.2) dt =
      Measure.dirac 0 := by
    simp [hx]
  have hpre : (fun d : ℤ × ℤ ↦ (x.1 + d.1, x.2 + d.2)) ⁻¹' {y : ℤ × ℤ | y.2 = 0} =
      Set.univ ×ˢ ({0} : Set ℤ) := by
    ext d
    simp [hx]
  rw [tauLeapingStepMeasure_def, hR, Measure.map_apply (by fun_prop) (by measurability), hpre,
    Measure.prod_prod, measure_univ, Measure.dirac_apply' (0 : ℤ) (measurableSet_singleton 0),
    Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, one_mul]

/-- Monoculture invariance of the `R`-axis: starting from any state `x` with `x.1 = 0`, a
single tau-leaping step stays on `{y | y.1 = 0}` with probability `1`. -/
theorem tauLeapingStepMeasure_monoculture_S_zero (p : LVStochParams) (dt : ℝ≥0)
    {x : ℤ × ℤ} (hx : x.1 = 0) :
    tauLeapingStepMeasure p dt x {y : ℤ × ℤ | y.1 = 0} = 1 := by
  have hS : tauLeapingMarginal (lvBirthRateS p x.1 x.2) (lvDeathRateS p x.1 x.2) dt =
      Measure.dirac 0 := by
    simp [hx]
  have hpre : (fun d : ℤ × ℤ ↦ (x.1 + d.1, x.2 + d.2)) ⁻¹' {y : ℤ × ℤ | y.1 = 0} =
      ({0} : Set ℤ) ×ˢ Set.univ := by
    ext d
    simp [hx]
  rw [tauLeapingStepMeasure_def, hS, Measure.map_apply (by fun_prop) (by measurability), hpre,
    Measure.prod_prod, Measure.dirac_apply' (0 : ℤ) (measurableSet_singleton 0),
    Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, measure_univ, one_mul]

/-! ### Empirical Survival Probability and Supercritical Branching Monotonicity -/

/-- Monte Carlo empirical survival probability `(∑ i : Fin M, 1_{survived i}) / M` across `M`
simulated trajectories. -/
def empiricalSurvivalProb {M : ℕ} (survived : Fin M → Bool) : ℝ :=
  (∑ i : Fin M, if survived i then (1 : ℝ) else 0) / M

/-- Definitional expansion of `empiricalSurvivalProb`. -/
theorem empiricalSurvivalProb_def {M : ℕ} (survived : Fin M → Bool) :
    empiricalSurvivalProb survived =
      (∑ i : Fin M, if survived i then (1 : ℝ) else 0) / M :=
  rfl

/-- Nonnegativity of `empiricalSurvivalProb`. -/
theorem empiricalSurvivalProb_nonneg {M : ℕ} (survived : Fin M → Bool) :
    0 ≤ empiricalSurvivalProb survived := by
  rw [empiricalSurvivalProb_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg M)
  split_ifs <;> norm_num

/-- Upper bound `empiricalSurvivalProb survived ≤ 1`. -/
theorem empiricalSurvivalProb_le_one {M : ℕ} (survived : Fin M → Bool) :
    empiricalSurvivalProb survived ≤ 1 := by
  rw [empiricalSurvivalProb_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hsum : (∑ i : Fin M, if survived i then (1 : ℝ) else 0) ≤ (M : ℝ) := by
      calc (∑ i : Fin M, if survived i then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs <;> norm_num
        _ = (M : ℝ) := by simp
    exact (div_le_one (Nat.cast_pos.mpr hM)).2 hsum

private lemma integral_bernoulliBool_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {X : Ω → Bool}
    (hX : HasLaw X (ProbabilityTheory.bernoulliMeasure true false p) P) (f : Bool → ℝ) :
    ∫ ω, f (X ω) ∂P = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  have hm : AEStronglyMeasurable f (Measure.map X P) :=
    (measurable_of_finite f).aestronglyMeasurable
  rw [← integral_map hX.aemeasurable hm, hX.map_eq, ProbabilityTheory.integral_bernoulliMeasure]
  simp [smul_eq_mul]

/-- Unbiasedness of the empirical survival probability estimator for `M > 0` Bernoulli(`p`)
survival indicators. -/
theorem integral_empiricalSurvivalProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M) {p : unitInterval} {X : Fin M → Ω → Bool}
    (hX : ∀ i, HasLaw (X i) (ProbabilityTheory.bernoulliMeasure true false p) P) :
    ∫ ω, empiricalSurvivalProb (fun i ↦ X i ω) ∂P = (p : ℝ) := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hint : ∀ i : Fin M, Integrable (fun ω ↦ g (X i ω)) P := fun i ↦
    Integrable.of_bound
      ((measurable_of_finite g).comp_aemeasurable (hX i).aemeasurable).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by dsimp [g]; split_ifs <;> norm_num)
  have hmean : ∀ i : Fin M, ∫ ω, g (X i ω) ∂P = (p : ℝ) := by
    intro i
    rw [integral_bernoulliBool_eval (hX i) g]
    simp [g]
  simp_rw [empiricalSurvivalProb_def]
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

/-- Exact mean-square error `E[(p̂_M - p)^2] = p * (1 - p) / M` for `M > 0` pairwise independent
Bernoulli(`p`) survival indicators. -/
theorem mse_empiricalSurvivalProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M) {p : unitInterval} {X : Fin M → Ω → Bool}
    (hX : ∀ i, HasLaw (X i) (ProbabilityTheory.bernoulliMeasure true false p) P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∫ ω, (empiricalSurvivalProb (fun i ↦ X i ω) - (p : ℝ)) ^ 2 ∂P =
      (p : ℝ) * (1 - (p : ℝ)) / M := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Z : Fin M → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hrew : ∀ ω, empiricalSurvivalProb (fun i ↦ X i ω) = TauCeti.finiteMean ℝ (Z · ω) := by
    intro ω
    rw [empiricalSurvivalProb_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      smul_eq_mul, div_eq_inv_mul]
  have hZ : ∀ i : Fin M, MemLp (Z i) 2 P := fun i ↦
    MemLp.of_bound
      ((measurable_of_finite g).comp_aemeasurable (hX i).aemeasurable).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by dsimp [Z, g]; split_ifs <;> norm_num)
  have hmean : ∀ i : Fin M, P[Z i] = (p : ℝ) := by
    intro i
    rw [integral_bernoulliBool_eval (hX i) g]
    simp [g]
  have hindepZ : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j :=
    fun i j hij ↦ (hindep hij).comp (measurable_of_finite g) (measurable_of_finite g)
  simp_rw [hrew]
  rw [TauCeti.integral_finiteMean_sub_sq hZ hmean hindepZ, Fintype.card_fin]
  have hterm : ∀ i : Fin M, ∫ ω, (Z i ω - (p : ℝ)) ^ 2 ∂P = (p : ℝ) * (1 - (p : ℝ)) := by
    intro i
    change ∫ ω, (fun b : Bool ↦ (g b - (p : ℝ)) ^ 2) (X i ω) ∂P = _
    rw [integral_bernoulliBool_eval (hX i) (fun b : Bool ↦ (g b - (p : ℝ)) ^ 2)]
    simp [g]
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

/-- Mean-square error bound `E[(p̂_M - p)^2] ≤ 1 / (4 * M)` for `M > 0` pairwise independent
Bernoulli(`p`) survival indicators. -/
theorem mse_empiricalSurvivalProb_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M) {p : unitInterval} {X : Fin M → Ω → Bool}
    (hX : ∀ i, HasLaw (X i) (ProbabilityTheory.bernoulliMeasure true false p) P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∫ ω, (empiricalSurvivalProb (fun i ↦ X i ω) - (p : ℝ)) ^ 2 ∂P ≤ 1 / (4 * (M : ℝ)) := by
  rw [mse_empiricalSurvivalProb_eq hM hX hindep]
  have hp_le : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  calc (p : ℝ) * (1 - (p : ℝ)) / M
      ≤ (1 / 4) / M := div_le_div_of_nonneg_right hp_le hM_pos.le
    _ = 1 / (4 * (M : ℝ)) := by ring

/-- Linearized low-density per-capita birth rate
`b_R(S) = (1 + δR) * rR - σR * αR * (rR / KR) * S` of the resistant subpopulation `R` near
`R = 1` in background sensitive population `S`. -/
def perCapitaBirthR (p : LVStochParams) (S : ℝ) : ℝ :=
  (1 + p.δR) * p.rR - p.σR * p.αR * (p.rR / p.KR) * S

/-- Definitional expansion of `perCapitaBirthR`. -/
theorem perCapitaBirthR_def (p : LVStochParams) (S : ℝ) :
    perCapitaBirthR p S = (1 + p.δR) * p.rR - p.σR * p.αR * (p.rR / p.KR) * S :=
  rfl

/-- Linearized low-density per-capita death rate
`d_R(S) = δR * rR + (1 - σR) * αR * (rR / KR) * S` of the resistant subpopulation `R` near
`R = 1` in background sensitive population `S`. -/
def perCapitaDeathR (p : LVStochParams) (S : ℝ) : ℝ :=
  p.δR * p.rR + (1 - p.σR) * p.αR * (p.rR / p.KR) * S

/-- Definitional expansion of `perCapitaDeathR`. -/
theorem perCapitaDeathR_def (p : LVStochParams) (S : ℝ) :
    perCapitaDeathR p S = p.δR * p.rR + (1 - p.σR) * p.αR * (p.rR / p.KR) * S :=
  rfl

/-- Supercritical linear branching non-extinction (survival) probability `1 - d / b` starting
from a single resistant cell. -/
def branchingSurvivalProb (b d : ℝ) : ℝ :=
  1 - d / b

/-- Definitional expansion of `branchingSurvivalProb`. -/
theorem branchingSurvivalProb_def (b d : ℝ) :
    branchingSurvivalProb b d = 1 - d / b :=
  rfl

/-- For supercritical linear birth-death rates `0 ≤ d < b`, the extinction probability `q = d / b`
lies in `[0, 1)` and satisfies the branching generating-function fixed-point equation
`d / (b + d) + (b / (b + d)) * q ^ 2 = q`. -/
theorem branching_extinction_fixed_point {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) :
    (d / b) ∈ Set.Ico 0 1 ∧ (d / (b + d)) + (b / (b + d)) * (d / b) ^ 2 = d / b := by
  have hb_pos : 0 < b := lt_of_le_of_lt hd hdb
  have hbd_pos : 0 < b + d := add_pos_of_pos_of_nonneg hb_pos hd
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hbd_ne : b + d ≠ 0 := hbd_pos.ne'
  refine ⟨⟨div_nonneg hd hb_pos.le, (div_lt_one hb_pos).2 hdb⟩, ?_⟩
  field_simp

/-- The per-capita net growth rate `perCapitaBirthR p S - perCapitaDeathR p S` equals
`rR * (1 - αR * (S / KR))` whenever `KR ≠ 0`, independent of `σR`, `σS`, `δR`, and `γR`. -/
theorem perCapitaBirthR_sub_perCapitaDeathR (p : LVStochParams) (S : ℝ) (hKR : p.KR ≠ 0) :
    perCapitaBirthR p S - perCapitaDeathR p S = p.rR * (1 - p.αR * (S / p.KR)) := by
  rw [perCapitaBirthR_def, perCapitaDeathR_def]
  field_simp
  ring

private lemma branchingSurvivalProb_sub_eq {b₁ d₁ b₂ d₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hnet : b₁ - d₁ = b₂ - d₂) :
    branchingSurvivalProb b₂ d₂ - branchingSurvivalProb b₁ d₁ =
      (b₁ - d₁) * (b₁ - b₂) / (b₁ * b₂) := by
  rw [branchingSurvivalProb_def, branchingSurvivalProb_def]
  have hd₂ : d₂ = b₂ - (b₁ - d₁) := by linarith
  rw [hd₂]
  field_simp
  ring

/-- When `S` inhibits `R` (`0 < αR`), increasing the interspecies birth-regulation weight `σR`
strictly increases the supercritical branching survival probability of `R`. -/
theorem branchingSurvivalProb_strictMono_sigmaR_of_alphaR_pos
    (p : LVStochParams) {S σ₁ σ₂ : ℝ}
    (hS : 0 < S) (hrR : 0 < p.rR) (hKR : 0 < p.KR) (hαR : 0 < p.αR) (hσ : σ₁ < σ₂)
    (hd₁ : 0 ≤ perCapitaDeathR { p with σR := σ₁ } S)
    (hsup₁ : perCapitaDeathR { p with σR := σ₁ } S < perCapitaBirthR { p with σR := σ₁ } S)
    (hd₂ : 0 ≤ perCapitaDeathR { p with σR := σ₂ } S)
    (hsup₂ : perCapitaDeathR { p with σR := σ₂ } S < perCapitaBirthR { p with σR := σ₂ } S) :
    branchingSurvivalProb (perCapitaBirthR { p with σR := σ₁ } S)
        (perCapitaDeathR { p with σR := σ₁ } S) <
      branchingSurvivalProb (perCapitaBirthR { p with σR := σ₂ } S)
        (perCapitaDeathR { p with σR := σ₂ } S) := by
  set p₁ : LVStochParams := { p with σR := σ₁ }
  set p₂ : LVStochParams := { p with σR := σ₂ }
  have hb₁ : 0 < perCapitaBirthR p₁ S := lt_of_le_of_lt hd₁ hsup₁
  have hb₂ : 0 < perCapitaBirthR p₂ S := lt_of_le_of_lt hd₂ hsup₂
  have hnet : perCapitaBirthR p₁ S - perCapitaDeathR p₁ S =
      perCapitaBirthR p₂ S - perCapitaDeathR p₂ S := by
    rw [perCapitaBirthR_sub_perCapitaDeathR p₁ S hKR.ne',
      perCapitaBirthR_sub_perCapitaDeathR p₂ S hKR.ne']
  rw [← sub_pos, branchingSurvivalProb_sub_eq hb₁.ne' hb₂.ne' hnet]
  have hb_diff : perCapitaBirthR p₁ S - perCapitaBirthR p₂ S =
      (σ₂ - σ₁) * p.αR * (p.rR / p.KR) * S := by
    simp only [perCapitaBirthR_def, p₁, p₂]
    ring
  have hnet_pos : 0 < perCapitaBirthR p₁ S - perCapitaDeathR p₁ S := sub_pos.mpr hsup₁
  have hb_diff_pos : 0 < perCapitaBirthR p₁ S - perCapitaBirthR p₂ S := by
    rw [hb_diff]
    positivity
  positivity

/-- When `S` promotes `R` (`αR < 0`), increasing the interspecies birth-regulation weight `σR`
strictly decreases the supercritical branching survival probability of `R`. -/
theorem branchingSurvivalProb_strictAnti_sigmaR_of_alphaR_neg
    (p : LVStochParams) {S σ₁ σ₂ : ℝ}
    (hS : 0 < S) (hrR : 0 < p.rR) (hKR : 0 < p.KR) (hαR : p.αR < 0) (hσ : σ₁ < σ₂)
    (hd₁ : 0 ≤ perCapitaDeathR { p with σR := σ₁ } S)
    (hsup₁ : perCapitaDeathR { p with σR := σ₁ } S < perCapitaBirthR { p with σR := σ₁ } S)
    (hd₂ : 0 ≤ perCapitaDeathR { p with σR := σ₂ } S)
    (hsup₂ : perCapitaDeathR { p with σR := σ₂ } S < perCapitaBirthR { p with σR := σ₂ } S) :
    branchingSurvivalProb (perCapitaBirthR { p with σR := σ₂ } S)
        (perCapitaDeathR { p with σR := σ₂ } S) <
      branchingSurvivalProb (perCapitaBirthR { p with σR := σ₁ } S)
        (perCapitaDeathR { p with σR := σ₁ } S) := by
  set p₁ : LVStochParams := { p with σR := σ₁ }
  set p₂ : LVStochParams := { p with σR := σ₂ }
  have hb₁ : 0 < perCapitaBirthR p₁ S := lt_of_le_of_lt hd₁ hsup₁
  have hb₂ : 0 < perCapitaBirthR p₂ S := lt_of_le_of_lt hd₂ hsup₂
  have hnet : perCapitaBirthR p₂ S - perCapitaDeathR p₂ S =
      perCapitaBirthR p₁ S - perCapitaDeathR p₁ S := by
    rw [perCapitaBirthR_sub_perCapitaDeathR p₂ S hKR.ne',
      perCapitaBirthR_sub_perCapitaDeathR p₁ S hKR.ne']
  rw [← sub_pos, branchingSurvivalProb_sub_eq hb₂.ne' hb₁.ne' hnet]
  have hb_diff : perCapitaBirthR p₂ S - perCapitaBirthR p₁ S =
      (σ₂ - σ₁) * (-p.αR) * (p.rR / p.KR) * S := by
    simp only [perCapitaBirthR_def, p₁, p₂]
    ring
  have hnet_pos : 0 < perCapitaBirthR p₂ S - perCapitaDeathR p₂ S := sub_pos.mpr hsup₂
  have hneg_α : 0 < -p.αR := neg_pos.mpr hαR
  have hb_diff_pos : 0 < perCapitaBirthR p₂ S - perCapitaBirthR p₁ S := by
    rw [hb_diff]
    positivity
  positivity

/-- When `S` has no interspecies effect on `R` (`αR = 0`), the branching survival probability of
`R` is constant in `σR`. -/
theorem branchingSurvivalProb_const_sigmaR_of_alphaR_zero
    (p : LVStochParams) (hαR : p.αR = 0) (S σ₁ σ₂ : ℝ) :
    branchingSurvivalProb (perCapitaBirthR { p with σR := σ₁ } S)
        (perCapitaDeathR { p with σR := σ₁ } S) =
      branchingSurvivalProb (perCapitaBirthR { p with σR := σ₂ } S)
        (perCapitaDeathR { p with σR := σ₂ } S) := by
  simp [branchingSurvivalProb_def, perCapitaBirthR_def, perCapitaDeathR_def, hαR]

/-- In all interaction regimes, the per-capita rates and branching survival probability of `R` are
independent of the opposite interspecies weight `σS`. -/
theorem branchingSurvivalProb_indep_sigmaS (p : LVStochParams) (S σ₁ σ₂ : ℝ) :
    perCapitaBirthR { p with σS := σ₁ } S = perCapitaBirthR { p with σS := σ₂ } S ∧
      perCapitaDeathR { p with σS := σ₁ } S = perCapitaDeathR { p with σS := σ₂ } S ∧
      branchingSurvivalProb (perCapitaBirthR { p with σS := σ₁ } S)
          (perCapitaDeathR { p with σS := σ₁ } S) =
        branchingSurvivalProb (perCapitaBirthR { p with σS := σ₂ } S)
          (perCapitaDeathR { p with σS := σ₂ } S) := by
  simp [branchingSurvivalProb_def, perCapitaBirthR_def, perCapitaDeathR_def]

/-- Concrete PC3 benchmark witness: at `S = 842 = KS - 1`, shifting `σR` from `0` (death-regulated)
to `1` (birth-regulated) strictly increases the supercritical branching survival probability of
resistant PC3 cells. -/
theorem pc3_branchingSurvivalProb_strictMono :
    let p := pc3Params 0.5 0.5 0.5 0
    branchingSurvivalProb (perCapitaBirthR { p with σR := 0 } 842)
        (perCapitaDeathR { p with σR := 0 } 842) <
      branchingSurvivalProb (perCapitaBirthR { p with σR := 1 } 842)
        (perCapitaDeathR { p with σR := 1 } 842) := by
  intro p
  exact branchingSurvivalProb_strictMono_sigmaR_of_alphaR_pos p
    (by norm_num) (by norm_num [p, pc3Params]) (by norm_num [p, pc3Params])
    (by norm_num [p, pc3Params]) (by norm_num)
    (by norm_num [perCapitaDeathR_def, p, pc3Params])
    (by norm_num [perCapitaDeathR_def, perCapitaBirthR_def, p, pc3Params])
    (by norm_num [perCapitaDeathR_def, p, pc3Params])
    (by norm_num [perCapitaDeathR_def, perCapitaBirthR_def, p, pc3Params])

end Papers.arxiv_2410_09041
