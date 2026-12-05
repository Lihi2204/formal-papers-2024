module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Kundu, Shovan Chowdhury, Bidhan
   Modok, "Stochastic Comparisons of Random Extremes from non-identical Random Variables",
   arXiv:2402.09174, https://arxiv.org/abs/2402.09174. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.TotalPositivity
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.LikelihoodRatio
public import PaperLib.Statistics.Survival.MonotoneHazard
public import PaperLib.Statistics.Survival.Orderings
public import PaperLib.Statistics.Survival.ReversedHazard
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Preliminaries: Stochastic Orders, Total Positivity, and Variation Diminishing Kernels

Formalizes the standing notation and Section 2 (Preliminaries) of Amarjit Kundu, Shovan Chowdhury,
and Bidhan Modok, *"Stochastic Comparisons of Random Extremes from Non-Identical Random
Variables"* (`arXiv:2402.09174`):

- Standing domains $\mathcal{N}^+ = \{1, 2, \dots\}$ (`posNatSet`) and $\mathcal{R}_+ = (0, \infty)$
  (`posRealSet`).
- **Definition 2.1**: Likelihood ratio order ($\le_{lr}$), hazard rate order
  ($\le_{hr}$), reversed hazard rate order ($\le_{rh}$), and usual stochastic order ($\le_{st}$),
  connected to the canonical `PaperLib` carriers
  `ProbabilityTheory.IsLikelihoodRatioDominated`, `ProbabilityTheory.HazardRateLe`,
  `ProbabilityTheory.RevHazardRateLe`, and `ProbabilityTheory.StochOrderLe`, together with their
  monotonic ratio and hazard/reversed-hazard rate characterizations on support domains.
- **Total Positivity ($TP_2$) and Reverse Regularity ($RR_2$)**: Two-variable
  kernel predicates `IsTP2KernelOn` and `IsRR2KernelOn` on arbitrary domain sets, connected to
  `ProbabilityTheory.IsTotallyPositiveTwo` and characterized by monotonicity/antitonicity of
  $u \mapsto f(u, v_2) / f(u, v_1)$ for $v_1 \le v_2$.
- **Sign-Change Predicates and Nanda–Das Ratio Criterion**: At-most-one sign change from negative
  to positive (`ChangesSignNegToPosOn`) and from positive to negative (`ChangesSignPosToNegOn`),
  discrete threshold splitting on $\mathcal{N}^+$, and the Nanda–Das (2012, Lemma 3.2) equivalence
  between sign changes of $F(x) - \lambda G(x)$ for all $\lambda > 0$ and monotonicity/antitonicity
  of $F(x) / G(x)$.
- **Theorem 2.3**: Karlin's (1968, Theorem 11.2, pp. 324–325) variation
  diminishing property for integral transforms $g(x) = \int_Y f(x, y) K(x, y) \, d\mu(y)$ against
  a strictly positive $TP_2$ kernel $K(x, y) > 0$.
- **Order-Statistic and Random-Sample-Size Mixture Carriers**: Canonical measure-level and
  function-level carriers for $k$-th order statistics (`orderStatMeasure`, `minOrderStatMeasure`,
  `maxOrderStatMeasure`) of independent non-identical components and random-sample-size mixtures
  (`randomMixtureFun`, equations `\label{eq2}` and `\label{eq3}`).
-/

public section

namespace Papers.arxiv_2402_09174

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ## Standing Domains $\mathcal{N}^+$ and $\mathcal{R}_+$ -/

/-- The set $\mathcal{N}^+ = \{n \in \mathbb{N} \mid 1 \le n\}$ of positive integers
(`manuscript_revised__1_.tex`, line 76). -/
def posNatSet : Set ℕ := {n : ℕ | 1 ≤ n}

theorem posNatSet_def : posNatSet = {n : ℕ | 1 ≤ n} := by rfl

@[simp]
theorem mem_posNatSet {n : ℕ} : n ∈ posNatSet ↔ 1 ≤ n := by rfl

/-- The set $\mathcal{R}_+ = (0, \infty)$ of positive real numbers
(`manuscript_revised__1_.tex`, line 76). -/
def posRealSet : Set ℝ := Set.Ioi 0

theorem posRealSet_def : posRealSet = Set.Ioi 0 := by rfl

@[simp]
theorem mem_posRealSet {x : ℝ} : x ∈ posRealSet ↔ 0 < x := by rfl

/-! ## Definition 2.1: Stochastic Orders and Ratio Characterizations -/

/-- Likelihood ratio dominance $X \le_{lr} Y$ restricted to a support set $S \subseteq \mathbb{R}$,
written in cross-multiplied form $f_X(t) f_Y(s) \le f_X(s) f_Y(t)$ for $s \le t$ in $S$
(Definition 2.1(1), line 88). -/
def LikelihoodRatioLeOn (fX fY : ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ x ∈ S, 0 ≤ fX x) ∧ (∀ x ∈ S, 0 ≤ fY x) ∧
    ∀ ⦃s : ℝ⦄, s ∈ S → ∀ ⦃t : ℝ⦄, t ∈ S → s ≤ t → fX t * fY s ≤ fX s * fY t

theorem likelihoodRatioLeOn_def (fX fY : ℝ → ℝ) (S : Set ℝ) :
    LikelihoodRatioLeOn fX fY S =
      ((∀ x ∈ S, 0 ≤ fX x) ∧ (∀ x ∈ S, 0 ≤ fY x) ∧
        ∀ ⦃s : ℝ⦄, s ∈ S → ∀ ⦃t : ℝ⦄, t ∈ S → s ≤ t → fX t * fY s ≤ fX s * fY t) := by rfl

@[simp]
theorem likelihoodRatioLeOn_iff {fX fY : ℝ → ℝ} {S : Set ℝ} :
    LikelihoodRatioLeOn fX fY S ↔
      (∀ x ∈ S, 0 ≤ fX x) ∧ (∀ x ∈ S, 0 ≤ fY x) ∧
        ∀ ⦃s : ℝ⦄, s ∈ S → ∀ ⦃t : ℝ⦄, t ∈ S → s ≤ t → fX t * fY s ≤ fX s * fY t := by rfl

/-- On `Set.univ`, `LikelihoodRatioLeOn` coincides with the canonical carrier
`ProbabilityTheory.IsLikelihoodRatioDominated`. -/
theorem likelihoodRatioLeOn_univ_iff_isLikelihoodRatioDominated {fX fY : ℝ → ℝ} :
    LikelihoodRatioLeOn fX fY Set.univ ↔ IsLikelihoodRatioDominated fX fY := by
  rw [likelihoodRatioLeOn_iff, isLikelihoodRatioDominated_iff]
  simp

/-- Definition 2.1(1) (`\label{de1}`, line 88): for strictly positive density $f_X > 0$ and
nonnegative density $f_Y \ge 0$ on $S$, $X \le_{lr} Y$ on $S$ holds if and only if
$t \mapsto f_Y(t) / f_X(t)$ is increasing (`MonotoneOn`) on $S$. -/
theorem likelihoodRatioLeOn_iff_monotoneOn_div {fX fY : ℝ → ℝ} {S : Set ℝ}
    (hfX : ∀ x ∈ S, 0 < fX x) (hfY : ∀ x ∈ S, 0 ≤ fY x) :
    LikelihoodRatioLeOn fX fY S ↔ MonotoneOn (fun t ↦ fY t / fX t) S := by
  rw [likelihoodRatioLeOn_iff]
  refine ⟨fun ⟨_, _, hmul⟩ s hs t ht hst ↦ ?_, fun hmono ↦ ?_⟩
  · rw [div_le_div_iff₀ (hfX s hs) (hfX t ht)]
    linarith [hmul hs ht hst]
  · refine ⟨fun x hx ↦ le_of_lt (hfX x hx), hfY, fun s hs t ht hst ↦ ?_⟩
    have hdiv := hmono hs ht hst
    rw [div_le_div_iff₀ (hfX s hs) (hfX t ht)] at hdiv
    linarith

/-- Dual characterization of Definition 2.1(1) (`\label{de1}`, line 88, used in Theorem 3.5
`\label{th5}`, line 392): when $f_X, f_Y > 0$ on $S$, $Y \le_{lr} X$ (i.e. $X \ge_{lr} Y$) holds
if and only if $t \mapsto f_Y(t) / f_X(t)$ is decreasing (`AntitoneOn`) on $S$. -/
theorem likelihoodRatioGeOn_iff_antitoneOn_div {fX fY : ℝ → ℝ} {S : Set ℝ}
    (hfX : ∀ x ∈ S, 0 < fX x) (hfY : ∀ x ∈ S, 0 < fY x) :
    LikelihoodRatioLeOn fY fX S ↔ AntitoneOn (fun t ↦ fY t / fX t) S := by
  rw [likelihoodRatioLeOn_iff]
  refine ⟨fun ⟨_, _, hmul⟩ s hs t ht hst ↦ ?_, fun hanti ↦ ?_⟩
  · rw [div_le_div_iff₀ (hfX t ht) (hfX s hs)]
    linarith [hmul hs ht hst]
  · refine ⟨fun x hx ↦ le_of_lt (hfY x hx), fun x hx ↦ le_of_lt (hfX x hx),
      fun s hs t ht hst ↦ ?_⟩
    have hdiv := hanti hs ht hst
    rw [div_le_div_iff₀ (hfX t ht) (hfX s hs)] at hdiv
    linarith

/-- Function-level hazard rate dominance $\bar F_X \le_{hr} \bar F_Y$ on a domain $I \subseteq
\mathbb{R}$, written in cross-multiplied form $\bar F_X(t) \bar F_Y(s) \le \bar F_X(s) \bar F_Y(t)$
for $s \le t$ in $I$ (Definition 2.1(2), lines 89–90). -/
def SurvivalHazardRateLeOn (barFX barFY : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ⦃s : ℝ⦄, s ∈ I → ∀ ⦃t : ℝ⦄, t ∈ I → s ≤ t → barFX t * barFY s ≤ barFX s * barFY t

theorem survivalHazardRateLeOn_def (barFX barFY : ℝ → ℝ) (I : Set ℝ) :
    SurvivalHazardRateLeOn barFX barFY I =
      (∀ ⦃s : ℝ⦄, s ∈ I → ∀ ⦃t : ℝ⦄, t ∈ I → s ≤ t →
        barFX t * barFY s ≤ barFX s * barFY t) := by rfl

@[simp]
theorem survivalHazardRateLeOn_iff {barFX barFY : ℝ → ℝ} {I : Set ℝ} :
    SurvivalHazardRateLeOn barFX barFY I ↔
      ∀ ⦃s : ℝ⦄, s ∈ I → ∀ ⦃t : ℝ⦄, t ∈ I → s ≤ t →
        barFX t * barFY s ≤ barFX s * barFY t := by rfl

/-- On `[0, ∞)` and survival functions of measures, `SurvivalHazardRateLeOn` coincides with the
canonical carrier `ProbabilityTheory.HazardRateLe`. -/
theorem hazardRateLe_iff_survivalHazardRateLeOn {μ ν : Measure ℝ} :
    HazardRateLe μ ν ↔ SurvivalHazardRateLeOn (survivalFun μ) (survivalFun ν) (Set.Ici 0) := by
  rw [hazardRateLe_iff, survivalHazardRateLeOn_iff]
  constructor
  · intro h s hs t _ hst
    exact h hs hst
  · intro h s t hs hst
    exact h hs (le_trans hs hst) hst

/-- Definition 2.1(2) (`\label{de1}`, line 89): when $\bar F_X > 0$ on $I$, $\bar F_X \le_{hr}
\bar F_Y$ holds if and only if $t \mapsto \bar F_Y(t) / \bar F_X(t)$ is increasing (`MonotoneOn`)
on $I$. -/
theorem survivalHazardRateLeOn_iff_monotoneOn_div {barFX barFY : ℝ → ℝ} {I : Set ℝ}
    (hFX : ∀ x ∈ I, 0 < barFX x) :
    SurvivalHazardRateLeOn barFX barFY I ↔ MonotoneOn (fun t ↦ barFY t / barFX t) I := by
  rw [survivalHazardRateLeOn_iff]
  refine ⟨fun h s hs t ht hst ↦ ?_, fun h s hs t ht hst ↦ ?_⟩
  · rw [div_le_div_iff₀ (hFX s hs) (hFX t ht)]
    linarith [h hs ht hst]
  · have hdiv := h hs ht hst
    rw [div_le_div_iff₀ (hFX s hs) (hFX t ht)] at hdiv
    linarith

/-- Reciprocal ratio characterization of Definition 2.1(2) (`\label{de1}`, line 89, used in
Theorem 3.1 `\label{th1}`, line 312): when $\bar F_Y > 0$ on $I$, $\bar F_X \le_{hr} \bar F_Y$
holds if and only if $t \mapsto \bar F_X(t) / \bar F_Y(t)$ is decreasing (`AntitoneOn`) on $I$. -/
theorem survivalHazardRateLeOn_iff_antitoneOn_div {barFX barFY : ℝ → ℝ} {I : Set ℝ}
    (hFY : ∀ x ∈ I, 0 < barFY x) :
    SurvivalHazardRateLeOn barFX barFY I ↔ AntitoneOn (fun t ↦ barFX t / barFY t) I := by
  rw [survivalHazardRateLeOn_iff]
  refine ⟨fun h s hs t ht hst ↦ ?_, fun h s hs t ht hst ↦ ?_⟩
  · rw [div_le_div_iff₀ (hFY t ht) (hFY s hs)]
    linarith [h hs ht hst]
  · have hdiv := h hs ht hst
    rw [div_le_div_iff₀ (hFY t ht) (hFY s hs)] at hdiv
    linarith

/-- Function-level reversed hazard rate dominance $F_X \le_{rh} F_Y$ on a domain $I \subseteq
\mathbb{R}$, written in cross-multiplied form $F_X(t) F_Y(s) \le F_X(s) F_Y(t)$ for $s \le t$ in
$I$ (Definition 2.1(3), lines 91–92). -/
def CdfRevHazardRateLeOn (FX FY : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ⦃s : ℝ⦄, s ∈ I → ∀ ⦃t : ℝ⦄, t ∈ I → s ≤ t → FX t * FY s ≤ FX s * FY t

theorem cdfRevHazardRateLeOn_def (FX FY : ℝ → ℝ) (I : Set ℝ) :
    CdfRevHazardRateLeOn FX FY I =
      (∀ ⦃s : ℝ⦄, s ∈ I → ∀ ⦃t : ℝ⦄, t ∈ I → s ≤ t → FX t * FY s ≤ FX s * FY t) := by rfl

@[simp]
theorem cdfRevHazardRateLeOn_iff {FX FY : ℝ → ℝ} {I : Set ℝ} :
    CdfRevHazardRateLeOn FX FY I ↔
      ∀ ⦃s : ℝ⦄, s ∈ I → ∀ ⦃t : ℝ⦄, t ∈ I → s ≤ t → FX t * FY s ≤ FX s * FY t := by rfl

/-- On `Set.univ` and cumulative distribution functions of measures, `CdfRevHazardRateLeOn`
coincides with the canonical carrier `ProbabilityTheory.RevHazardRateLe`. -/
theorem revHazardRateLe_iff_cdfRevHazardRateLeOn_univ {μ ν : Measure ℝ} :
    RevHazardRateLe μ ν ↔ CdfRevHazardRateLeOn (cdf μ) (cdf ν) Set.univ := by
  rw [revHazardRateLe_iff, cdfRevHazardRateLeOn_iff]
  simp

/-- Definition 2.1(3) (`\label{de1}`, line 91): when $F_X > 0$ on $I$, $F_X \le_{rh} F_Y$ holds if
and only if $t \mapsto F_Y(t) / F_X(t)$ is increasing (`MonotoneOn`) on $I$. -/
theorem cdfRevHazardRateLeOn_iff_monotoneOn_div {FX FY : ℝ → ℝ} {I : Set ℝ}
    (hFX : ∀ x ∈ I, 0 < FX x) :
    CdfRevHazardRateLeOn FX FY I ↔ MonotoneOn (fun t ↦ FY t / FX t) I :=
  survivalHazardRateLeOn_iff_monotoneOn_div hFX

/-- Reciprocal ratio characterization of Definition 2.1(3) (`\label{de1}`, line 91, used in
Theorem 3.3 `\label{th3}`, line 366): when $F_Y > 0$ on $I$, $F_X \le_{rh} F_Y$ holds if and only
if $t \mapsto F_X(t) / F_Y(t)$ is decreasing (`AntitoneOn`) on $I$. -/
theorem cdfRevHazardRateLeOn_iff_antitoneOn_div {FX FY : ℝ → ℝ} {I : Set ℝ}
    (hFY : ∀ x ∈ I, 0 < FY x) :
    CdfRevHazardRateLeOn FX FY I ↔ AntitoneOn (fun t ↦ FX t / FY t) I :=
  survivalHazardRateLeOn_iff_antitoneOn_div hFY

/-! ## Total Positivity ($TP_2$) and Reverse Regularity ($RR_2$) -/

/-- A function $f : \alpha \to \beta \to \mathbb{R}$ is Totally Positive of order 2 ($TP_2$) on
$A \times B$ if $f(u_2, v_1) f(u_1, v_2) \le f(u_1, v_1) f(u_2, v_2)$ for all $u_1 \le u_2$ in $A$
and $v_1 \le v_2$ in $B$ (equation `\label{eq1a}`, lines 108–112). -/
def IsTP2KernelOn {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  ∀ ⦃u₁ : α⦄, u₁ ∈ A → ∀ ⦃u₂ : α⦄, u₂ ∈ A → u₁ ≤ u₂ →
    ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
      f u₂ v₁ * f u₁ v₂ ≤ f u₁ v₁ * f u₂ v₂

theorem isTP2KernelOn_def {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β → ℝ) (A : Set α) (B : Set β) :
    IsTP2KernelOn f A B =
      (∀ ⦃u₁ : α⦄, u₁ ∈ A → ∀ ⦃u₂ : α⦄, u₂ ∈ A → u₁ ≤ u₂ →
        ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
          f u₂ v₁ * f u₁ v₂ ≤ f u₁ v₁ * f u₂ v₂) := by rfl

@[simp]
theorem isTP2KernelOn_iff {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β → ℝ} {A : Set α} {B : Set β} :
    IsTP2KernelOn f A B ↔
      ∀ ⦃u₁ : α⦄, u₁ ∈ A → ∀ ⦃u₂ : α⦄, u₂ ∈ A → u₁ ≤ u₂ →
        ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
          f u₂ v₁ * f u₁ v₂ ≤ f u₁ v₁ * f u₂ v₂ := by rfl

/-- On `Set.univ × Set.univ`, `IsTP2KernelOn` coincides with the canonical carrier
`ProbabilityTheory.IsTotallyPositiveTwo`. -/
theorem isTP2KernelOn_univ_iff_isTotallyPositiveTwo {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β → ℝ} :
    IsTP2KernelOn f Set.univ Set.univ ↔ IsTotallyPositiveTwo f := by
  rw [isTP2KernelOn_iff, isTotallyPositiveTwo_iff]
  constructor
  · intro h x x' hx y y' hy
    simpa [mul_comm] using h trivial trivial hx trivial trivial hy
  · intro h u₁ _ u₂ _ hu v₁ _ v₂ _ hv
    simpa [mul_comm] using h hu hv

/-- A function $f : \alpha \to \beta \to \mathbb{R}$ is Reverse Regular of order 2 ($RR_2$) on
$A \times B$ if $f(u_1, v_1) f(u_2, v_2) \le f(u_2, v_1) f(u_1, v_2)$ for all $u_1 \le u_2$ in $A$
and $v_1 \le v_2$ in $B$ (reversed inequality in `\label{eq1a}`, lines 112–113). -/
def IsRR2KernelOn {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  ∀ ⦃u₁ : α⦄, u₁ ∈ A → ∀ ⦃u₂ : α⦄, u₂ ∈ A → u₁ ≤ u₂ →
    ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
      f u₁ v₁ * f u₂ v₂ ≤ f u₂ v₁ * f u₁ v₂

theorem isRR2KernelOn_def {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β → ℝ) (A : Set α) (B : Set β) :
    IsRR2KernelOn f A B =
      (∀ ⦃u₁ : α⦄, u₁ ∈ A → ∀ ⦃u₂ : α⦄, u₂ ∈ A → u₁ ≤ u₂ →
        ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
          f u₁ v₁ * f u₂ v₂ ≤ f u₂ v₁ * f u₁ v₂) := by rfl

@[simp]
theorem isRR2KernelOn_iff {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β → ℝ} {A : Set α} {B : Set β} :
    IsRR2KernelOn f A B ↔
      ∀ ⦃u₁ : α⦄, u₁ ∈ A → ∀ ⦃u₂ : α⦄, u₂ ∈ A → u₁ ≤ u₂ →
        ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
          f u₁ v₁ * f u₂ v₂ ≤ f u₂ v₁ * f u₁ v₂ := by rfl

/-- Ratio characterization of $TP_2$ (`manuscript_revised__1_.tex`, line 113): a strictly positive
function $f$ on $A \times B$ is $TP_2$ if and only if $u \mapsto f(u, v_2) / f(u, v_1)$ is
increasing (`MonotoneOn`) on $A$ for all $v_1 \le v_2$ in $B$. -/
theorem isTP2KernelOn_iff_monotoneOn_div {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β → ℝ} {A : Set α} {B : Set β} (hpos : ∀ u ∈ A, ∀ v ∈ B, 0 < f u v) :
    IsTP2KernelOn f A B ↔
      ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
        MonotoneOn (fun u ↦ f u v₂ / f u v₁) A := by
  rw [isTP2KernelOn_iff]
  refine ⟨fun h v₁ hv₁ v₂ hv₂ hv u₁ hu₁ u₂ hu₂ hu ↦ ?_,
    fun h u₁ hu₁ u₂ hu₂ hu v₁ hv₁ v₂ hv₂ hv ↦ ?_⟩
  · rw [div_le_div_iff₀ (hpos u₁ hu₁ v₁ hv₁) (hpos u₂ hu₂ v₁ hv₁)]
    linarith [h hu₁ hu₂ hu hv₁ hv₂ hv]
  · have hdiv := h hv₁ hv₂ hv hu₁ hu₂ hu
    rw [div_le_div_iff₀ (hpos u₁ hu₁ v₁ hv₁) (hpos u₂ hu₂ v₁ hv₁)] at hdiv
    linarith

/-- Ratio characterization of $RR_2$ (`manuscript_revised__1_.tex`, line 113): a strictly positive
function $f$ on $A \times B$ is $RR_2$ if and only if $u \mapsto f(u, v_2) / f(u, v_1)$ is
decreasing (`AntitoneOn`) on $A$ for all $v_1 \le v_2$ in $B$. -/
theorem isRR2KernelOn_iff_antitoneOn_div {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β → ℝ} {A : Set α} {B : Set β} (hpos : ∀ u ∈ A, ∀ v ∈ B, 0 < f u v) :
    IsRR2KernelOn f A B ↔
      ∀ ⦃v₁ : β⦄, v₁ ∈ B → ∀ ⦃v₂ : β⦄, v₂ ∈ B → v₁ ≤ v₂ →
        AntitoneOn (fun u ↦ f u v₂ / f u v₁) A := by
  rw [isRR2KernelOn_iff]
  refine ⟨fun h v₁ hv₁ v₂ hv₂ hv u₁ hu₁ u₂ hu₂ hu ↦ ?_,
    fun h u₁ hu₁ u₂ hu₂ hu v₁ hv₁ v₂ hv₂ hv ↦ ?_⟩
  · rw [div_le_div_iff₀ (hpos u₂ hu₂ v₁ hv₁) (hpos u₁ hu₁ v₁ hv₁)]
    linarith [h hu₁ hu₂ hu hv₁ hv₂ hv]
  · have hdiv := h hv₁ hv₂ hv hu₁ hu₂ hu
    rw [div_le_div_iff₀ (hpos u₂ hu₂ v₁ hv₁) (hpos u₁ hu₁ v₁ hv₁)] at hdiv
    linarith

/-- Second-variable ratio characterization of $RR_2$ (used in Theorem 3.1 `\label{th1}`, line 321,
and Theorem 3.5 `\label{th5}`, line 394): a strictly positive kernel $K_n(x)$ on $A \times B$ is
$RR_2$ if and only if $x \mapsto K_{n_1}(x) / K_{n_2}(x)$ is increasing (`MonotoneOn`) on $B$ for
all $n_1 \le n_2$ in $A$. -/
theorem isRR2KernelOn_iff_monotoneOn_first_div {α β : Type*} [Preorder α] [Preorder β]
    {K : α → β → ℝ} {A : Set α} {B : Set β} (hpos : ∀ n ∈ A, ∀ x ∈ B, 0 < K n x) :
    IsRR2KernelOn K A B ↔
      ∀ ⦃n₁ : α⦄, n₁ ∈ A → ∀ ⦃n₂ : α⦄, n₂ ∈ A → n₁ ≤ n₂ →
        MonotoneOn (fun x ↦ K n₁ x / K n₂ x) B := by
  rw [isRR2KernelOn_iff]
  refine ⟨fun h n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx ↦ ?_,
    fun h n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
  · rw [div_le_div_iff₀ (hpos n₂ hn₂ x₁ hx₁) (hpos n₂ hn₂ x₂ hx₂)]
    linarith [h hn₁ hn₂ hn hx₁ hx₂ hx]
  · have hdiv := h hn₁ hn₂ hn hx₁ hx₂ hx
    rw [div_le_div_iff₀ (hpos n₂ hn₂ x₁ hx₁) (hpos n₂ hn₂ x₂ hx₂)] at hdiv
    linarith

/-- Second-variable ratio characterization of $TP_2$ (used in Theorem 3.3 `\label{th3}`, line 366,
and Theorem 3.7 `\label{th7}`, line 474): a strictly positive kernel $K_n(x)$ on $A \times B$ is
$TP_2$ if and only if $x \mapsto K_{n_1}(x) / K_{n_2}(x)$ is decreasing (`AntitoneOn`) on $B$ for
all $n_1 \le n_2$ in $A$. -/
theorem isTP2KernelOn_iff_antitoneOn_first_div {α β : Type*} [Preorder α] [Preorder β]
    {K : α → β → ℝ} {A : Set α} {B : Set β} (hpos : ∀ n ∈ A, ∀ x ∈ B, 0 < K n x) :
    IsTP2KernelOn K A B ↔
      ∀ ⦃n₁ : α⦄, n₁ ∈ A → ∀ ⦃n₂ : α⦄, n₂ ∈ A → n₁ ≤ n₂ →
        AntitoneOn (fun x ↦ K n₁ x / K n₂ x) B := by
  rw [isTP2KernelOn_iff]
  refine ⟨fun h n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx ↦ ?_,
    fun h n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
  · rw [div_le_div_iff₀ (hpos n₂ hn₂ x₂ hx₂) (hpos n₂ hn₂ x₁ hx₁)]
    linarith [h hn₁ hn₂ hn hx₁ hx₂ hx]
  · have hdiv := h hn₁ hn₂ hn hx₁ hx₂ hx
    rw [div_le_div_iff₀ (hpos n₂ hn₂ x₂ hx₂) (hpos n₂ hn₂ x₁ hx₁)] at hdiv
    linarith

/-- Multiplying a $TP_2$ kernel $K(n, x)$ by a nonnegative weight $p(n) \ge 0$ in the first
variable preserves `IsTP2KernelOn`. -/
theorem IsTP2KernelOn.mul_left_nonneg {α β : Type*} [Preorder α] [Preorder β]
    {K : α → β → ℝ} {A : Set α} {B : Set β} (hK : IsTP2KernelOn K A B)
    {p : α → ℝ} (hp : ∀ n ∈ A, 0 ≤ p n) :
    IsTP2KernelOn (fun n x ↦ K n x * p n) A B := by
  intro n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx
  have h1 := hK hn₁ hn₂ hn hx₁ hx₂ hx
  have hp12 : 0 ≤ p n₁ * p n₂ := mul_nonneg (hp n₁ hn₁) (hp n₂ hn₂)
  calc (K n₂ x₁ * p n₂) * (K n₁ x₂ * p n₁)
      = (K n₂ x₁ * K n₁ x₂) * (p n₁ * p n₂) := by ring
    _ ≤ (K n₁ x₁ * K n₂ x₂) * (p n₁ * p n₂) := mul_le_mul_of_nonneg_right h1 hp12
    _ = (K n₁ x₁ * p n₁) * (K n₂ x₂ * p n₂) := by ring

/-- Multiplying an $RR_2$ kernel $K(n, x)$ by a nonnegative weight $p(n) \ge 0$ in the first
variable preserves `IsRR2KernelOn`. -/
theorem IsRR2KernelOn.mul_left_nonneg {α β : Type*} [Preorder α] [Preorder β]
    {K : α → β → ℝ} {A : Set α} {B : Set β} (hK : IsRR2KernelOn K A B)
    {p : α → ℝ} (hp : ∀ n ∈ A, 0 ≤ p n) :
    IsRR2KernelOn (fun n x ↦ K n x * p n) A B := by
  intro n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx
  have h1 := hK hn₁ hn₂ hn hx₁ hx₂ hx
  have hp12 : 0 ≤ p n₁ * p n₂ := mul_nonneg (hp n₁ hn₁) (hp n₂ hn₂)
  calc (K n₁ x₁ * p n₁) * (K n₂ x₂ * p n₂)
      = (K n₁ x₁ * K n₂ x₂) * (p n₁ * p n₂) := by ring
    _ ≤ (K n₂ x₁ * K n₁ x₂) * (p n₁ * p n₂) := mul_le_mul_of_nonneg_right h1 hp12
    _ = (K n₂ x₁ * p n₂) * (K n₁ x₂ * p n₁) := by ring

/-! ## Sign-Change Predicates, Threshold Splits, and Nanda–Das Lemma 3.2 -/

/-- A function $h : \alpha \to \mathbb{R}$ changes sign at most once on $S$, and if the change
occurs it is from negative to positive as the argument traverses $S$ (i.e., $h$ never transitions
from strictly positive to strictly negative for $u_1 \le u_2$ in $S$;
`manuscript_revised__1_.tex`, lines 118, 141, 187). -/
def ChangesSignNegToPosOn {α : Type*} [Preorder α] (h : α → ℝ) (S : Set α) : Prop :=
  ∀ ⦃u₁ : α⦄, u₁ ∈ S → ∀ ⦃u₂ : α⦄, u₂ ∈ S → u₁ ≤ u₂ → ¬ (0 < h u₁ ∧ h u₂ < 0)

theorem changesSignNegToPosOn_def {α : Type*} [Preorder α] (h : α → ℝ) (S : Set α) :
    ChangesSignNegToPosOn h S =
      (∀ ⦃u₁ : α⦄, u₁ ∈ S → ∀ ⦃u₂ : α⦄, u₂ ∈ S → u₁ ≤ u₂ → ¬ (0 < h u₁ ∧ h u₂ < 0)) := by rfl

@[simp]
theorem changesSignNegToPosOn_iff {α : Type*} [Preorder α] {h : α → ℝ} {S : Set α} :
    ChangesSignNegToPosOn h S ↔
      ∀ ⦃u₁ : α⦄, u₁ ∈ S → ∀ ⦃u₂ : α⦄, u₂ ∈ S → u₁ ≤ u₂ → ¬ (0 < h u₁ ∧ h u₂ < 0) := by rfl

/-- A function $h : \alpha \to \mathbb{R}$ changes sign at most once on $S$, and if the change
occurs it is from positive to negative as the argument traverses $S$ (i.e., $h$ never transitions
from strictly negative to strictly positive for $u_1 \le u_2$ in $S$;
`manuscript_revised__1_.tex`, lines 145, 167, 177). -/
def ChangesSignPosToNegOn {α : Type*} [Preorder α] (h : α → ℝ) (S : Set α) : Prop :=
  ∀ ⦃u₁ : α⦄, u₁ ∈ S → ∀ ⦃u₂ : α⦄, u₂ ∈ S → u₁ ≤ u₂ → ¬ (h u₁ < 0 ∧ 0 < h u₂)

theorem changesSignPosToNegOn_def {α : Type*} [Preorder α] (h : α → ℝ) (S : Set α) :
    ChangesSignPosToNegOn h S =
      (∀ ⦃u₁ : α⦄, u₁ ∈ S → ∀ ⦃u₂ : α⦄, u₂ ∈ S → u₁ ≤ u₂ → ¬ (h u₁ < 0 ∧ 0 < h u₂)) := by rfl

@[simp]
theorem changesSignPosToNegOn_iff {α : Type*} [Preorder α] {h : α → ℝ} {S : Set α} :
    ChangesSignPosToNegOn h S ↔
      ∀ ⦃u₁ : α⦄, u₁ ∈ S → ∀ ⦃u₂ : α⦄, u₂ ∈ S → u₁ ≤ u₂ → ¬ (h u₁ < 0 ∧ 0 < h u₂) := by rfl

/-- Negating a function reverses `ChangesSignNegToPosOn` and `ChangesSignPosToNegOn`. -/
theorem changesSignPosToNegOn_neg_iff {α : Type*} [Preorder α] {h : α → ℝ} {S : Set α} :
    ChangesSignPosToNegOn (fun u ↦ -h u) S ↔ ChangesSignNegToPosOn h S := by
  simp only [changesSignPosToNegOn_iff, changesSignNegToPosOn_iff, neg_lt_zero, Left.neg_pos_iff]

/-- Negating a function reverses `ChangesSignNegToPosOn` and `ChangesSignPosToNegOn`. -/
theorem changesSignNegToPosOn_neg_iff {α : Type*} [Preorder α] {h : α → ℝ} {S : Set α} :
    ChangesSignNegToPosOn (fun u ↦ -h u) S ↔ ChangesSignPosToNegOn h S := by
  simp only [changesSignPosToNegOn_iff, changesSignNegToPosOn_iff, neg_lt_zero, Left.neg_pos_iff]

/-- Any function `MonotoneOn` on $S$ shifted by a constant $\lambda$ changes sign at most once from
negative to positive on $S$ (used in Theorem 3.1 `\label{th1}`, line 320, and Theorem 3.5
`\label{th5}`, line 393). -/
theorem changesSignNegToPosOn_sub_of_monotoneOn {α : Type*} [Preorder α]
    {h : α → ℝ} {S : Set α} (hmono : MonotoneOn h S) (c : ℝ) :
    ChangesSignNegToPosOn (fun u ↦ h u - c) S := by
  intro u₁ hu₁ u₂ hu₂ hu ⟨h1, h2⟩
  have hle := hmono hu₁ hu₂ hu
  linarith

/-- Any function `AntitoneOn` on $S$ shifted by a constant $\lambda$ changes sign at most once from
positive to negative on $S$ (used in Theorems 3.2, 3.3, 3.6, 3.8). -/
theorem changesSignPosToNegOn_sub_of_antitoneOn {α : Type*} [Preorder α]
    {h : α → ℝ} {S : Set α} (hanti : AntitoneOn h S) (c : ℝ) :
    ChangesSignPosToNegOn (fun u ↦ h u - c) S := by
  intro u₁ hu₁ u₂ hu₂ hu ⟨h1, h2⟩
  have hle := hanti hu₁ hu₂ hu
  linarith

/-- Discrete threshold splitting on $\mathcal{N}^+$ for a sequence changing sign at most once from
negative to positive (`manuscript_revised__1_.tex`, line 148): either $h_n \le 0$ for all $n \in
\mathcal{N}^+$, or there exists $n_0 \in \mathcal{N}^+$ such that $h_n \le 0$ for all $n < n_0$ in
$\mathcal{N}^+$ and $0 \le h_n$ for all $n \ge n_0$ in $\mathcal{N}^+$. -/
theorem exists_split_of_changesSignNegToPosOn {h : ℕ → ℝ}
    (hsign : ChangesSignNegToPosOn h posNatSet) :
    (∀ n ∈ posNatSet, h n ≤ 0) ∨
      ∃ n₀ ∈ posNatSet,
        (∀ n ∈ posNatSet, n < n₀ → h n ≤ 0) ∧
        (∀ n ∈ posNatSet, n₀ ≤ n → 0 ≤ h n) := by
  classical
  by_cases hex : ∃ n, n ∈ posNatSet ∧ 0 < h n
  · right
    let n₀ := Nat.find hex
    have hn₀_spec : n₀ ∈ posNatSet ∧ 0 < h n₀ := Nat.find_spec hex
    refine ⟨n₀, hn₀_spec.1, fun n hn hlt ↦ ?_, fun n hn hge ↦ ?_⟩
    · have hnot := Nat.find_min hex hlt
      by_contra hpos
      exact hnot ⟨hn, lt_of_not_ge hpos⟩
    · by_contra hneg
      exact hsign hn₀_spec.1 hn hge ⟨hn₀_spec.2, lt_of_not_ge hneg⟩
  · left
    intro n hn
    by_contra hpos
    exact hex ⟨n, hn, lt_of_not_ge hpos⟩

/-- Discrete threshold splitting on $\mathcal{N}^+$ for a sequence changing sign at most once from
positive to negative: either $0 \le h_n$ for all $n \in \mathcal{N}^+$, or there exists $n_0 \in
\mathcal{N}^+$ such that $0 \le h_n$ for all $n < n_0$ in $\mathcal{N}^+$ and $h_n \le 0$ for all
$n \ge n_0$ in $\mathcal{N}^+$. -/
theorem exists_split_of_changesSignPosToNegOn {h : ℕ → ℝ}
    (hsign : ChangesSignPosToNegOn h posNatSet) :
    (∀ n ∈ posNatSet, 0 ≤ h n) ∨
      ∃ n₀ ∈ posNatSet,
        (∀ n ∈ posNatSet, n < n₀ → 0 ≤ h n) ∧
        (∀ n ∈ posNatSet, n₀ ≤ n → h n ≤ 0) := by
  have hneg : ChangesSignNegToPosOn (fun n ↦ -h n) posNatSet := by
    rwa [changesSignNegToPosOn_neg_iff]
  rcases exists_split_of_changesSignNegToPosOn hneg with hall | ⟨n₀, hn₀, hlt, hge⟩
  · left
    intro n hn
    linarith [hall n hn]
  · right
    refine ⟨n₀, hn₀, fun n hn h ↦ ?_, fun n hn h ↦ ?_⟩
    · linarith [hlt n hn h]
    · linarith [hge n hn h]

/-- **Nanda–Das (2012, Lemma 3.2) ratio criterion (decreasing case, line 322)**:
for $F \ge 0$ and $G > 0$ on $S$, $F(x) - c G(x)$ changes sign at most once from positive to
negative on $S$ for every $c > 0$ if and only if $x \mapsto F(x) / G(x)$ is decreasing
(`AntitoneOn`) on $S$. -/
theorem forall_changesSignPosToNegOn_sub_mul_iff_antitoneOn_div {α : Type*} [Preorder α]
    {F G : α → ℝ} {S : Set α} (hF : ∀ x ∈ S, 0 ≤ F x) (hG : ∀ x ∈ S, 0 < G x) :
    (∀ c : ℝ, 0 < c → ChangesSignPosToNegOn (fun x ↦ F x - c * G x) S) ↔
      AntitoneOn (fun x ↦ F x / G x) S := by
  refine ⟨fun hsign x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun hanti c _ x₁ hx₁ x₂ hx₂ hx ⟨h1, h2⟩ ↦ ?_⟩
  · by_contra hlt_not
    have hlt : F x₁ / G x₁ < F x₂ / G x₂ := lt_of_not_ge hlt_not
    have hdiv1_nn : 0 ≤ F x₁ / G x₁ := div_nonneg (hF x₁ hx₁) (le_of_lt (hG x₁ hx₁))
    let c := (F x₁ / G x₁ + F x₂ / G x₂) / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hc1 : F x₁ / G x₁ < c := by dsimp [c]; linarith
    have hc2 : c < F x₂ / G x₂ := by dsimp [c]; linarith
    have hneg : F x₁ - c * G x₁ < 0 := by
      have := (div_lt_iff₀ (hG x₁ hx₁)).mp hc1
      linarith
    have hpos : 0 < F x₂ - c * G x₂ := by
      have := (lt_div_iff₀ (hG x₂ hx₂)).mp hc2
      linarith
    exact hsign c hc_pos hx₁ hx₂ hx ⟨hneg, hpos⟩
  · have hdiv1 : F x₁ / G x₁ < c := (div_lt_iff₀ (hG x₁ hx₁)).mpr (by linarith)
    have hdiv2 : c < F x₂ / G x₂ := (lt_div_iff₀ (hG x₂ hx₂)).mpr (by linarith)
    have hle := hanti hx₁ hx₂ hx
    linarith

/-- **Nanda–Das (2012, Lemma 3.2) ratio criterion (increasing case)**:
for $F \ge 0$ and $G > 0$ on $S$, $F(x) - c G(x)$ changes sign at most once from negative to
positive on $S$ for every $c > 0$ if and only if $x \mapsto F(x) / G(x)$ is increasing
(`MonotoneOn`) on $S$. -/
theorem forall_changesSignNegToPosOn_sub_mul_iff_monotoneOn_div {α : Type*} [Preorder α]
    {F G : α → ℝ} {S : Set α} (hF : ∀ x ∈ S, 0 ≤ F x) (hG : ∀ x ∈ S, 0 < G x) :
    (∀ c : ℝ, 0 < c → ChangesSignNegToPosOn (fun x ↦ F x - c * G x) S) ↔
      MonotoneOn (fun x ↦ F x / G x) S := by
  refine ⟨fun hsign x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun hmono c _ x₁ hx₁ x₂ hx₂ hx ⟨h1, h2⟩ ↦ ?_⟩
  · by_contra hlt_not
    have hlt : F x₂ / G x₂ < F x₁ / G x₁ := lt_of_not_ge hlt_not
    have hdiv2_nn : 0 ≤ F x₂ / G x₂ := div_nonneg (hF x₂ hx₂) (le_of_lt (hG x₂ hx₂))
    let c := (F x₁ / G x₁ + F x₂ / G x₂) / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hc1 : c < F x₁ / G x₁ := by dsimp [c]; linarith
    have hc2 : F x₂ / G x₂ < c := by dsimp [c]; linarith
    have hpos : 0 < F x₁ - c * G x₁ := by
      have := (lt_div_iff₀ (hG x₁ hx₁)).mp hc1
      linarith
    have hneg : F x₂ - c * G x₂ < 0 := by
      have := (div_lt_iff₀ (hG x₂ hx₂)).mp hc2
      linarith
    exact hsign c hc_pos hx₁ hx₂ hx ⟨hpos, hneg⟩
  · have hdiv1 : c < F x₁ / G x₁ := (lt_div_iff₀ (hG x₁ hx₁)).mpr (by linarith)
    have hdiv2 : F x₂ / G x₂ < c := (div_lt_iff₀ (hG x₂ hx₂)).mpr (by linarith)
    have hle := hmono hx₁ hx₂ hx
    linarith

/-! ## Theorem 2.3: Karlin's Variation Diminishing Property -/

/-- **Theorem 2.3 (`\label{theo13}`, Karlin 1968, Theorem 11.2, pp. 324–325,
`manuscript_revised__1_.tex`, lines 115–123)**:
Let $K(x, y) > 0$ defined on $X \times Y \subseteq \mathbb{R} \times \mathbb{R}$ be $TP_2$. Assume
that $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies:
1. for each $x \in X$, $y \mapsto f(x, y)$ changes sign at most once from negative to positive as
   $y$ traverses $Y$;
2. for each $y \in Y$, $x \mapsto f(x, y)$ is increasing (`MonotoneOn`) on $X$;
3. for each $x \in X$, $y \mapsto f(x, y) K(x, y)$ is Bochner-integrable on $Y$ with respect to
   $\mu$.
Then $g(x) = \int_{y \in Y} f(x, y) K(x, y) \, d\mu(y)$ changes sign at most once from negative to
positive on $X$. -/
theorem theorem2_3_karlin_variation_diminishing {X Y : Set ℝ} {μ : Measure ℝ}
    {K f : ℝ → ℝ → ℝ} (hY : MeasurableSet Y)
    (hK_pos : ∀ x ∈ X, ∀ y ∈ Y, 0 < K x y)
    (hK_tp2 : IsTP2KernelOn K X Y)
    (hf_sign : ∀ x ∈ X, ChangesSignNegToPosOn (fun y ↦ f x y) Y)
    (hf_mono : ∀ y ∈ Y, MonotoneOn (fun x ↦ f x y) X)
    (hint : ∀ x ∈ X, IntegrableOn (fun y ↦ f x y * K x y) Y μ) :
    ChangesSignNegToPosOn (fun x ↦ ∫ y in Y, f x y * K x y ∂μ) X := by
  intro x₀ hx₀ x hx hle ⟨hg₀_pos, hgx_neg⟩
  by_cases h_all_nonpos : ∀ y ∈ Y, f x₀ y ≤ 0
  · have h_int_nonpos : 0 ≤ ∫ y in Y, -(f x₀ y * K x₀ y) ∂μ := by
      refine setIntegral_nonneg hY fun y hy ↦ ?_
      have : f x₀ y * K x₀ y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (h_all_nonpos y hy) (le_of_lt (hK_pos x₀ hx₀ y hy))
      linarith
    rw [integral_neg] at h_int_nonpos
    linarith
  by_cases h_all_nonneg : ∀ y ∈ Y, 0 ≤ f x₀ y
  · have h_int_nonneg : 0 ≤ ∫ y in Y, f x y * K x y ∂μ := by
      refine setIntegral_nonneg hY fun y hy ↦ ?_
      have hfy : 0 ≤ f x y := le_trans (h_all_nonneg y hy) (hf_mono y hy hx₀ hx hle)
      exact mul_nonneg hfy (le_of_lt (hK_pos x hx y hy))
    linarith
  push Not at h_all_nonpos h_all_nonneg
  rcases h_all_nonpos with ⟨y_pos, hy_pos_Y, hy_pos⟩
  rcases h_all_nonneg with ⟨y_neg, hy_neg_Y, hy_neg⟩
  let Y_neg : Set ℝ := {y ∈ Y | f x₀ y < 0}
  let ψ : ℝ → ℝ := fun y ↦ K x y / K x₀ y
  have hψ_mono : MonotoneOn ψ Y := by
    intro y₁ hy₁ y₂ hy₂ hy
    dsimp [ψ]
    rw [div_le_div_iff₀ (hK_pos x₀ hx₀ y₁ hy₁) (hK_pos x₀ hx₀ y₂ hy₂)]
    have htp := hK_tp2 hx₀ hx hle hy₁ hy₂ hy
    linarith
  have hY_neg_ne : (ψ '' Y_neg).Nonempty := ⟨ψ y_neg, ⟨y_neg, ⟨hy_neg_Y, hy_neg⟩, rfl⟩⟩
  have hY_neg_bdd : BddAbove (ψ '' Y_neg) := by
    refine ⟨ψ y_pos, ?_⟩
    rintro _ ⟨y, ⟨hyY, hfy⟩, rfl⟩
    have hy_le : y ≤ y_pos := by
      by_contra hgt_not
      have hgt : y_pos < y := lt_of_not_ge hgt_not
      exact hf_sign x₀ hx₀ hy_pos_Y hyY (le_of_lt hgt) ⟨hy_pos, hfy⟩
    exact hψ_mono hyY hy_pos_Y hy_le
  let c : ℝ := sSup (ψ '' Y_neg)
  have hc_pos : 0 < c := by
    have h1 : 0 < ψ y_neg := div_pos (hK_pos x hx y_neg hy_neg_Y) (hK_pos x₀ hx₀ y_neg hy_neg_Y)
    have h2 : ψ y_neg ≤ c := le_csSup hY_neg_bdd ⟨y_neg, ⟨hy_neg_Y, hy_neg⟩, rfl⟩
    linarith
  have h_pointwise : ∀ y ∈ Y, c * (f x₀ y * K x₀ y) ≤ f x y * K x y := by
    intro y hyY
    have h_step1 : c * (f x₀ y * K x₀ y) ≤ f x₀ y * K x y := by
      rcases lt_trichotomy (f x₀ y) 0 with hlt | heq | hgt
      · have hψ_le : ψ y ≤ c := le_csSup hY_neg_bdd ⟨y, ⟨hyY, hlt⟩, rfl⟩
        have hK_le : K x y ≤ c * K x₀ y :=
          (div_le_iff₀ (hK_pos x₀ hx₀ y hyY)).mp hψ_le
        nlinarith
      · simp [heq]
      · have hc_le : c ≤ ψ y := by
          refine csSup_le hY_neg_ne ?_
          rintro _ ⟨u, ⟨huY, hfu⟩, rfl⟩
          have hu_le : u ≤ y := by
            by_contra hgt_u_not
            have hgt_u : y < u := lt_of_not_ge hgt_u_not
            exact hf_sign x₀ hx₀ hyY huY (le_of_lt hgt_u) ⟨hgt, hfu⟩
          exact hψ_mono huY hyY hu_le
        have hK_ge : c * K x₀ y ≤ K x y :=
          (le_div_iff₀ (hK_pos x₀ hx₀ y hyY)).mp hc_le
        nlinarith
    have h_step2 : f x₀ y * K x y ≤ f x y * K x y :=
      mul_le_mul_of_nonneg_right (hf_mono y hyY hx₀ hx hle) (le_of_lt (hK_pos x hx y hyY))
    exact le_trans h_step1 h_step2
  have h_int_le :
      c * ∫ y in Y, f x₀ y * K x₀ y ∂μ ≤ ∫ y in Y, f x y * K x y ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hint x₀ hx₀).const_mul c) (hint x hx) hY h_pointwise
  nlinarith

/-! ## Canonical Carriers for Order Statistics and Random-Sample-Size Mixtures -/

/-- The law of the 1-indexed $k$-th order statistic $X_{(k:m)}$ of $m$ independent non-identical
random variables with marginal distributions $\mu_0, \dots, \mu_{m-1}$, defined on the canonical
product space via `TauCeti.orderStatistic` (`manuscript_revised__1_.tex`, lines 100–107, 294). -/
noncomputable def orderStatMeasure (μ : ℕ → Measure ℝ) (m k : ℕ) : Measure ℝ :=
  if h : 1 ≤ k ∧ k ≤ m then
    (Measure.pi fun i : Fin m ↦ μ i).map
      (fun x : Fin m → ℝ ↦ TauCeti.orderStatistic ⟨k - 1, by omega⟩ x)
  else 0

theorem orderStatMeasure_def (μ : ℕ → Measure ℝ) (m k : ℕ) :
    orderStatMeasure μ m k =
      if h : 1 ≤ k ∧ k ≤ m then
        (Measure.pi fun i : Fin m ↦ μ i).map
          (fun x : Fin m → ℝ ↦ TauCeti.orderStatistic ⟨k - 1, by omega⟩ x)
      else 0 := by rfl

@[simp]
theorem orderStatMeasure_of_bounds (μ : ℕ → Measure ℝ) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    orderStatMeasure μ m k =
      (Measure.pi fun i : Fin m ↦ μ i).map
        (fun x : Fin m → ℝ ↦ TauCeti.orderStatistic ⟨k - 1, by omega⟩ x) := by
  have h : 1 ≤ k ∧ k ≤ m := ⟨hk1, hkm⟩
  rw [orderStatMeasure_def]
  exact dite_eq_left_of_eq_true (eq_true h)

/-- The law of the sample minimum $X_{1:n} = \min\{X_1, \dots, X_n\}$ of the first $n$ independent
random variables with marginal laws $\mu_0, \dots, \mu_{n-1}$ (`manuscript_revised__1_.tex`,
line 294). -/
noncomputable def minOrderStatMeasure (μ : ℕ → Measure ℝ) (n : ℕ) : Measure ℝ :=
  orderStatMeasure μ n 1

theorem minOrderStatMeasure_def (μ : ℕ → Measure ℝ) (n : ℕ) :
    minOrderStatMeasure μ n = orderStatMeasure μ n 1 := by rfl

/-- The law of the sample maximum $X_{n:n} = \max\{X_1, \dots, X_n\}$ of the first $n$ independent
random variables with marginal laws $\mu_0, \dots, \mu_{n-1}$ (`manuscript_revised__1_.tex`,
line 294). -/
noncomputable def maxOrderStatMeasure (μ : ℕ → Measure ℝ) (n : ℕ) : Measure ℝ :=
  orderStatMeasure μ n n

theorem maxOrderStatMeasure_def (μ : ℕ → Measure ℝ) (n : ℕ) :
    maxOrderStatMeasure μ n = orderStatMeasure μ n n := by rfl

/-- The random-sample-size mixture function $\sum_{n=1}^\infty H_n(x) p(n)$ of a family of
functions $H_n(x)$ (such as survival functions $\bar F_{1:n}(x)$, distribution functions
$F_{n:n}(x)$, or densities $f_{1:n}(x), f_{n:n}(x)$) against a probability mass function $p(n)$
supported on $\mathcal{N}^+$ (equations `\label{eq2}` and `\label{eq3}`, lines 295–300). -/
noncomputable def randomMixtureFun (H : ℕ → ℝ → ℝ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then H n x * p n else 0

theorem randomMixtureFun_def (H : ℕ → ℝ → ℝ) (p : ℕ → ℝ) (x : ℝ) :
    randomMixtureFun H p x = ∑' n : ℕ, if 1 ≤ n then H n x * p n else 0 := by rfl

@[simp]
theorem randomMixtureFun_apply (H : ℕ → ℝ → ℝ) (p : ℕ → ℝ) (x : ℝ) :
    randomMixtureFun H p x = ∑' n : ℕ, if 1 ≤ n then H n x * p n else 0 := by rfl

end Papers.arxiv_2402_09174
