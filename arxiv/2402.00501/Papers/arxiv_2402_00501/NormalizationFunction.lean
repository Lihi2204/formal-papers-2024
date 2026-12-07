module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v2), https://arxiv.org/abs/2402.00501v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00501.OptimalMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Normalization Function and Permissible Regularization Factors

This module formalizes Section IV-A of `arXiv:2402.00501v2` (Equations (18a)–(21)): the pointwise
and $Q$-almost everywhere admissible multiplier sets $\mathcal{B}, \mathcal{B}_{\mathrm{a.e.}}$,
normalizing-multiplier predicates, permissible regularization-factor sets $\mathcal{A},
\mathcal{A}_{\mathrm{a.e.}}$, normalization functions $N_{Q, \boldsymbol{z}}$ and
$N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$, and infima $t^\star_{Q, \boldsymbol{z}}$ and
$\lambda^\star$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_00501.aeValidBetaSet`: $Q$-a.e. admissible multiplier set
  $\mathcal{B}_{\mathrm{a.e.}}$.
- `Papers.arxiv_2402_00501.IsNormalizingBeta`, `Papers.arxiv_2402_00501.IsNormalizingBetaAE`:
  pointwise and $Q$-a.e. normalizing multiplier conditions at regularization factor $\gamma$.
- `Papers.arxiv_2402_00501.permissibleLambdaSet`,
  `Papers.arxiv_2402_00501.aePermissibleLambdaSet`: permissible regularization-factor sets
  $\mathcal{A}, \mathcal{A}_{\mathrm{a.e.}} \subseteq (0, \infty)$.
- `Papers.arxiv_2402_00501.normalizationFun`,
  `Papers.arxiv_2402_00501.aeNormalizationFun`: normalization functions
  $N_{Q, \boldsymbol{z}}$ and $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$.
- `Papers.arxiv_2402_00501.tStar`, `Papers.arxiv_2402_00501.aeTStar`,
  `Papers.arxiv_2402_00501.lambdaStar`, `Papers.arxiv_2402_00501.aeLambdaStar`:
  infimum thresholds $t^\star_{Q, \boldsymbol{z}} = \inf \mathcal{B}$ and
  $\lambda^\star = \inf \mathcal{A}$ (and their $Q$-a.e. variants).

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section IV-A
(`\label{sec:analysisRegFact}`, Eqs. `\label{EqDefNormFunction}`–`\label{EqDefTStar}`,
Eqs. (18a)–(21)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

/-! ### Section IV-A: Admissible Multipliers and Normalization Function -/

/-- $Q$-almost everywhere admissible multiplier set
$\mathcal{B}_{\mathrm{a.e.}} = \{t \in \mathbb{R} :
\forall^{\mathrm{a.e.}}_{Q}\,\theta,\; 0 < \dot{f}^{-1}(-(t + L(\theta))/\lambda)\}$,
which is insensitive to $Q$-null boundary points on $\mathrm{supp}\,Q$. -/
def aeValidBetaSet (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) : Set ℝ :=
  {t : ℝ | ∀ᵐ θ ∂Q, 0 < fDerivInv (-(t + L θ) / lam)}

/-- Definitional formula for `aeValidBetaSet`. -/
theorem aeValidBetaSet_def (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    aeValidBetaSet Q L fDerivInv lam =
      {t : ℝ | ∀ᵐ θ ∂Q, 0 < fDerivInv (-(t + L θ) / lam)} := by rfl

/-- Membership characterization for `aeValidBetaSet`. -/
@[simp, grind =]
theorem mem_aeValidBetaSet_iff {Q : Measure M} {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam t : ℝ} :
    t ∈ aeValidBetaSet Q L fDerivInv lam ↔
      ∀ᵐ θ ∂Q, 0 < fDerivInv (-(t + L θ) / lam) := by rfl

/-- On a hereditarily Lindelöf space, every pointwise admissible multiplier $t \in \mathcal{B}$
belongs to `aeValidBetaSet`. -/
theorem validBetaSet_subset_aeValidBetaSet [TopologicalSpace M] [HereditarilyLindelofSpace M]
    (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    validBetaSet Q L fDerivInv lam ⊆ aeValidBetaSet Q L fDerivInv lam :=
  fun _ ht ↦ by
    simpa only [mem_aeValidBetaSet_iff, ermFDROptimalDensity_apply] using
      ermFDROptimalDensity_pos_ae_of_mem_validBetaSet ht

/-- Every universally valid parameter belongs to `aeValidBetaSet`. -/
theorem validBetaSetUniv_subset_aeValidBetaSet (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    validBetaSetUniv L fDerivInv lam ⊆ aeValidBetaSet Q L fDerivInv lam :=
  fun _ ht ↦
    mem_aeValidBetaSet_iff.mpr (Filter.Eventually.of_forall (mem_validBetaSetUniv_iff.mp ht))

/-- Predicate asserting that $t \in \mathbb{R}$ is a valid normalizing multiplier for
regularization factor $\gamma$: $t \in \mathcal{B}$ (`validBetaSet`), the optimal density
$\theta \mapsto \dot{f}^{-1}(-(t + L(\theta))/\gamma)$ is $Q$-integrable, and its $Q$-integral
equals $1$. -/
def IsNormalizingBeta [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (gam t : ℝ) : Prop :=
  t ∈ validBetaSet Q L fDerivInv gam ∧
    Integrable (ermFDROptimalDensity L fDerivInv gam t) Q ∧
    ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1

/-- Definitional formula for `IsNormalizingBeta`. -/
theorem isNormalizingBeta_def [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (gam t : ℝ) :
    IsNormalizingBeta Q L fDerivInv gam t =
      (t ∈ validBetaSet Q L fDerivInv gam ∧
        Integrable (ermFDROptimalDensity L fDerivInv gam t) Q ∧
        ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1) := by rfl

/-- Characterization of `IsNormalizingBeta`. -/
@[simp, grind =]
theorem isNormalizingBeta_iff [TopologicalSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam t : ℝ} :
    IsNormalizingBeta Q L fDerivInv gam t ↔
      t ∈ validBetaSet Q L fDerivInv gam ∧
        Integrable (ermFDROptimalDensity L fDerivInv gam t) Q ∧
        ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1 := by rfl

/-- Any normalizing multiplier $t$ belongs to `validBetaSet`. -/
theorem IsNormalizingBeta.mem_validBetaSet [TopologicalSpace M] {Q : Measure M}
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t : ℝ}
    (h : IsNormalizingBeta Q L fDerivInv gam t) :
    t ∈ validBetaSet Q L fDerivInv gam :=
  h.1

/-- Any normalizing multiplier $t$ yields a $Q$-integrable optimal density. -/
theorem IsNormalizingBeta.integrable [TopologicalSpace M] {Q : Measure M}
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t : ℝ}
    (h : IsNormalizingBeta Q L fDerivInv gam t) :
    Integrable (ermFDROptimalDensity L fDerivInv gam t) Q :=
  h.2.1

/-- Any normalizing multiplier $t$ satisfies the unit-integral condition. -/
theorem IsNormalizingBeta.integral_eq_one [TopologicalSpace M] {Q : Measure M}
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t : ℝ}
    (h : IsNormalizingBeta Q L fDerivInv gam t) :
    ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1 :=
  h.2.2

/-- $Q$-almost everywhere normalizing multiplier predicate: $t \in \mathcal{B}_{\mathrm{a.e.}}$,
the optimal density $\theta \mapsto \dot{f}^{-1}(-(t + L(\theta))/\gamma)$ is $Q$-integrable, and
its $Q$-integral equals $1$. -/
def IsNormalizingBetaAE (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (gam t : ℝ) : Prop :=
  t ∈ aeValidBetaSet Q L fDerivInv gam ∧
    Integrable (ermFDROptimalDensity L fDerivInv gam t) Q ∧
    ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1

/-- Definitional formula for `IsNormalizingBetaAE`. -/
theorem isNormalizingBetaAE_def (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (gam t : ℝ) :
    IsNormalizingBetaAE Q L fDerivInv gam t =
      (t ∈ aeValidBetaSet Q L fDerivInv gam ∧
        Integrable (ermFDROptimalDensity L fDerivInv gam t) Q ∧
        ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1) := by rfl

/-- Characterization of `IsNormalizingBetaAE`. -/
@[simp, grind =]
theorem isNormalizingBetaAE_iff {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam t : ℝ} :
    IsNormalizingBetaAE Q L fDerivInv gam t ↔
      t ∈ aeValidBetaSet Q L fDerivInv gam ∧
        Integrable (ermFDROptimalDensity L fDerivInv gam t) Q ∧
        ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1 := by rfl

/-- Any $Q$-a.e. normalizing multiplier belongs to `aeValidBetaSet`. -/
theorem IsNormalizingBetaAE.mem_aeValidBetaSet {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam t : ℝ} (h : IsNormalizingBetaAE Q L fDerivInv gam t) :
    t ∈ aeValidBetaSet Q L fDerivInv gam :=
  h.1

/-- Any $Q$-a.e. normalizing multiplier yields a $Q$-integrable optimal density. -/
theorem IsNormalizingBetaAE.integrable {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam t : ℝ} (h : IsNormalizingBetaAE Q L fDerivInv gam t) :
    Integrable (ermFDROptimalDensity L fDerivInv gam t) Q :=
  h.2.1

/-- Any $Q$-a.e. normalizing multiplier satisfies the unit-integral condition. -/
theorem IsNormalizingBetaAE.integral_eq_one {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam t : ℝ} (h : IsNormalizingBetaAE Q L fDerivInv gam t) :
    ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q = 1 :=
  h.2.2

/-- Every pointwise `IsNormalizingBeta` witness gives `IsNormalizingBetaAE` on a hereditarily
Lindelöf space. -/
theorem IsNormalizingBeta.toAE [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t : ℝ}
    (h : IsNormalizingBeta Q L fDerivInv gam t) :
    IsNormalizingBetaAE Q L fDerivInv gam t :=
  ⟨validBetaSet_subset_aeValidBetaSet Q L fDerivInv gam h.1, h.2.1, h.2.2⟩

private lemma integral_pos_of_ae_pos {Q : Measure M} [IsProbabilityMeasure Q]
    {g : M → ℝ} (hg_int : Integrable g Q) (hg_pos : ∀ᵐ θ ∂Q, 0 < g θ) :
    0 < ∫ θ, g θ ∂Q := by
  by_contra hnot_pos
  push Not at hnot_pos
  have hzero : ∫ θ, g θ ∂Q = 0 :=
    le_antisymm hnot_pos (integral_nonneg_of_ae (hg_pos.mono fun _ h ↦ h.le))
  have hae_zero : g =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hg_pos.mono fun _ h ↦ h.le) hg_int).mp hzero
  have hfalse : ∀ᵐ θ ∂Q, False := by
    filter_upwards [hae_zero, hg_pos] with θ h0 hp
    exact hp.ne' h0
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero Q hfalse

/-- Two $Q$-a.e. normalizing multipliers cannot have one transformed argument strictly below the
other $Q$-almost everywhere whenever $\dot{f}^{-1}$ is strictly increasing on $S$. -/
theorem not_ae_arg_lt_of_isNormalizingBetaAE {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ}
    {gam₁ gam₂ t₁ t₂ : ℝ} (hmono : StrictMonoOn fDerivInv S)
    (h₁ : IsNormalizingBetaAE Q L fDerivInv gam₁ t₁)
    (h₂ : IsNormalizingBetaAE Q L fDerivInv gam₂ t₂)
    (hS₁ : ∀ᵐ θ ∂Q, -(t₁ + L θ) / gam₁ ∈ S) (hS₂ : ∀ᵐ θ ∂Q, -(t₂ + L θ) / gam₂ ∈ S) :
    ¬ (∀ᵐ θ ∂Q, -(t₁ + L θ) / gam₁ < -(t₂ + L θ) / gam₂) := by
  intro hall
  have hpos : 0 < ∫ θ, (ermFDROptimalDensity L fDerivInv gam₂ t₂ θ -
      ermFDROptimalDensity L fDerivInv gam₁ t₁ θ) ∂Q := by
    refine integral_pos_of_ae_pos (h₂.integrable.sub h₁.integrable) ?_
    filter_upwards [hS₁, hS₂, hall] with θ hs₁ hs₂ hlt
    rw [ermFDROptimalDensity_apply, ermFDROptimalDensity_apply]
    exact sub_pos.mpr (hmono hs₁ hs₂ hlt)
  rw [integral_sub h₂.integrable h₁.integrable, h₂.integral_eq_one, h₁.integral_eq_one,
    sub_self] at hpos
  exact lt_irrefl 0 hpos

/-- Uniqueness of a $Q$-a.e. normalizing multiplier under `StrictMonoOn` on an a.e.-containing
subset $S \subseteq \mathbb{R}$. -/
theorem IsNormalizingBetaAE.unique_of_strictMonoOn {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam t₁ t₂ : ℝ}
    (hgam : 0 < gam) (hmono : StrictMonoOn fDerivInv S)
    (h₁ : IsNormalizingBetaAE Q L fDerivInv gam t₁)
    (h₂ : IsNormalizingBetaAE Q L fDerivInv gam t₂)
    (hS₁ : ∀ᵐ θ ∂Q, -(t₁ + L θ) / gam ∈ S) (hS₂ : ∀ᵐ θ ∂Q, -(t₂ + L θ) / gam ∈ S) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim (not_ae_arg_lt_of_isNormalizingBetaAE hmono h₂ h₁ hS₂ hS₁
      (Filter.Eventually.of_forall fun θ ↦ div_lt_div_of_pos_right (by linarith) hgam))
  · rfl
  · exact False.elim (not_ae_arg_lt_of_isNormalizingBetaAE hmono h₁ h₂ hS₁ hS₂
      (Filter.Eventually.of_forall fun θ ↦ div_lt_div_of_pos_right (by linarith) hgam))

/-- Uniqueness of a $Q$-a.e. normalizing multiplier when $\dot{f}^{-1}$ is strictly increasing
on $\mathbb{R}$. -/
theorem IsNormalizingBetaAE.unique {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t₁ t₂ : ℝ}
    (hgam : 0 < gam) (hmono : StrictMono fDerivInv)
    (h₁ : IsNormalizingBetaAE Q L fDerivInv gam t₁)
    (h₂ : IsNormalizingBetaAE Q L fDerivInv gam t₂) :
    t₁ = t₂ :=
  unique_beta_of_integral_eq_one hgam hmono h₁.integrable h₂.integrable
    h₁.integral_eq_one h₂.integral_eq_one

/-- When $\dot{f}^{-1}$ is strictly increasing on a subset $S \subseteq \mathbb{R}$ containing the
transformed arguments for $t_1$ and $t_2$, the normalizing multiplier for $\gamma > 0$ is unique. -/
theorem IsNormalizingBeta.unique_of_strictMonoOn [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam t₁ t₂ : ℝ}
    (hgam : 0 < gam) (hmono : StrictMonoOn fDerivInv S)
    (h₁ : IsNormalizingBeta Q L fDerivInv gam t₁)
    (h₂ : IsNormalizingBeta Q L fDerivInv gam t₂)
    (hS₁ : ∀ θ, -(t₁ + L θ) / gam ∈ S) (hS₂ : ∀ θ, -(t₂ + L θ) / gam ∈ S) :
    t₁ = t₂ :=
  IsNormalizingBetaAE.unique_of_strictMonoOn hgam hmono h₁.toAE h₂.toAE
    (Filter.Eventually.of_forall hS₁) (Filter.Eventually.of_forall hS₂)

/-- When $\dot{f}^{-1}$ is strictly increasing on $\mathbb{R}$, the normalizing multiplier for
$\gamma > 0$ is unique. -/
theorem IsNormalizingBeta.unique [TopologicalSpace M] {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t₁ t₂ : ℝ}
    (hgam : 0 < gam) (hmono : StrictMono fDerivInv)
    (h₁ : IsNormalizingBeta Q L fDerivInv gam t₁)
    (h₂ : IsNormalizingBeta Q L fDerivInv gam t₂) :
    t₁ = t₂ :=
  unique_beta_of_integral_eq_one hgam hmono h₁.integrable h₂.integrable
    h₁.integral_eq_one h₂.integral_eq_one

/-- The set $\mathcal{A} \subseteq (0, \infty)$ of permissible regularization factors $\gamma > 0$
for which there exists a normalizing multiplier $t \in \mathcal{B}$ satisfying
$\int \dot{f}^{-1}(-(t + L(\theta))/\gamma)\,\mathrm{d}Q(\theta) = 1$. -/
def permissibleLambdaSet [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) : Set ℝ :=
  {gam : ℝ | 0 < gam ∧ ∃ t : ℝ, IsNormalizingBeta Q L fDerivInv gam t}

/-- Definitional formula for `permissibleLambdaSet`. -/
theorem permissibleLambdaSet_def [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) :
    permissibleLambdaSet Q L fDerivInv =
      {gam : ℝ | 0 < gam ∧ ∃ t : ℝ, IsNormalizingBeta Q L fDerivInv gam t} := by rfl

/-- Membership characterization for `permissibleLambdaSet`. -/
@[simp, grind =]
theorem mem_permissibleLambdaSet_iff [TopologicalSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam : ℝ} :
    gam ∈ permissibleLambdaSet Q L fDerivInv ↔
      0 < gam ∧ ∃ t : ℝ, IsNormalizingBeta Q L fDerivInv gam t := by rfl

/-- Every permissible regularization factor is strictly positive:
$\mathcal{A} \subseteq (0, \infty)$. -/
theorem permissibleLambdaSet_subset_Ioi [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) :
    permissibleLambdaSet Q L fDerivInv ⊆ Set.Ioi 0 :=
  fun _ h ↦ h.1

/-- Any $\gamma \in \mathcal{A}$ is strictly positive. -/
theorem pos_of_mem_permissibleLambdaSet [TopologicalSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam : ℝ} (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv) :
    0 < gam :=
  hgam.1

/-- $Q$-a.e. permissible regularization-factor set $\mathcal{A}_{\mathrm{a.e.}} \subseteq
(0, \infty)$. -/
def aePermissibleLambdaSet (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) : Set ℝ :=
  {gam : ℝ | 0 < gam ∧ ∃ t : ℝ, IsNormalizingBetaAE Q L fDerivInv gam t}

/-- Definitional formula for `aePermissibleLambdaSet`. -/
theorem aePermissibleLambdaSet_def (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) :
    aePermissibleLambdaSet Q L fDerivInv =
      {gam : ℝ | 0 < gam ∧ ∃ t : ℝ, IsNormalizingBetaAE Q L fDerivInv gam t} := by rfl

/-- Membership characterization for `aePermissibleLambdaSet`. -/
@[simp, grind =]
theorem mem_aePermissibleLambdaSet_iff {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam : ℝ} :
    gam ∈ aePermissibleLambdaSet Q L fDerivInv ↔
      0 < gam ∧ ∃ t : ℝ, IsNormalizingBetaAE Q L fDerivInv gam t := by rfl

/-- Every $Q$-a.e. permissible regularization factor is strictly positive. -/
theorem aePermissibleLambdaSet_subset_Ioi (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) :
    aePermissibleLambdaSet Q L fDerivInv ⊆ Set.Ioi 0 :=
  fun _ h ↦ h.1

/-- Every $\gamma \in \mathcal{A}$ belongs to $\mathcal{A}_{\mathrm{a.e.}}$ on a hereditarily
Lindelöf space. -/
theorem permissibleLambdaSet_subset_aePermissibleLambdaSet [TopologicalSpace M]
    [HereditarilyLindelofSpace M] (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) :
    permissibleLambdaSet Q L fDerivInv ⊆ aePermissibleLambdaSet Q L fDerivInv :=
  fun _ ⟨hpos, t, ht⟩ ↦ ⟨hpos, t, ht.toAE⟩

/-- The normalization function $N_{Q, \boldsymbol{z}} : \mathcal{A} \to \mathcal{B}$, assigning to
each permissible regularization factor $\gamma \in \mathcal{A}$ a normalizing multiplier
$t \in \mathcal{B}$ (defaulting to $0$ outside $\mathcal{A}$). -/
noncomputable def normalizationFun [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (gam : ℝ) : ℝ :=
  @dite ℝ (∃ t : ℝ, IsNormalizingBeta Q L fDerivInv gam t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional formula for `normalizationFun`. -/
theorem normalizationFun_def [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (gam : ℝ) :
    normalizationFun Q L fDerivInv gam =
      @dite ℝ (∃ t : ℝ, IsNormalizingBeta Q L fDerivInv gam t) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- For every $\gamma \in \mathcal{A}$, $N_{Q, \boldsymbol{z}}(\gamma)$ satisfies
`IsNormalizingBeta`. -/
theorem normalizationFun_spec [TopologicalSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam : ℝ} (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv) :
    IsNormalizingBeta Q L fDerivInv gam (normalizationFun Q L fDerivInv gam) := by
  rw [normalizationFun_def]
  split_ifs with h
  · exact Classical.choose_spec h
  · exact False.elim (h hgam.2)

/-- For every $\gamma \in \mathcal{A}$, $N_{Q, \boldsymbol{z}}(\gamma) \in \mathcal{B}$. -/
theorem normalizationFun_mem_validBetaSet [TopologicalSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam : ℝ} (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv) :
    normalizationFun Q L fDerivInv gam ∈ validBetaSet Q L fDerivInv gam :=
  (normalizationFun_spec hgam).mem_validBetaSet

/-- For every $\gamma \in \mathcal{A}$, the optimal density evaluated at
$N_{Q, \boldsymbol{z}}(\gamma)$ is $Q$-integrable. -/
theorem integrable_ermFDROptimalDensity_normalizationFun [TopologicalSpace M]
    {Q : Measure M} {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam : ℝ}
    (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv) :
    Integrable (ermFDROptimalDensity L fDerivInv gam (normalizationFun Q L fDerivInv gam)) Q :=
  (normalizationFun_spec hgam).integrable

/-- **Fundamental normalization identity for $N_{Q, \boldsymbol{z}}$**: for every
$\gamma \in \mathcal{A}$,
$\int \dot{f}^{-1}(-(N_{Q, \boldsymbol{z}}(\gamma) + L(\theta))/\gamma)\,\mathrm{d}Q(\theta)
= 1$. -/
theorem integral_ermFDROptimalDensity_normalizationFun [TopologicalSpace M]
    {Q : Measure M} {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam : ℝ}
    (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv) :
    ∫ θ, ermFDROptimalDensity L fDerivInv gam (normalizationFun Q L fDerivInv gam) θ ∂Q = 1 :=
  (normalizationFun_spec hgam).integral_eq_one

/-- Unfolded form of `integral_ermFDROptimalDensity_normalizationFun`. -/
theorem integral_fDerivInv_normalizationFun [TopologicalSpace M]
    {Q : Measure M} {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam : ℝ}
    (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv) :
    ∫ θ, fDerivInv (-(normalizationFun Q L fDerivInv gam + L θ) / gam) ∂Q = 1 := by
  simpa only [ermFDROptimalDensity_apply] using (normalizationFun_spec hgam).integral_eq_one

/-- Uniqueness characterization of `normalizationFun`: when $\dot{f}^{-1}$ is strictly increasing
on $\mathbb{R}$ and $\gamma \in \mathcal{A}$, $N_{Q, \boldsymbol{z}}(\gamma) = t$ if and only if
$t$ is a normalizing multiplier for $\gamma$. -/
theorem normalizationFun_eq_iff [TopologicalSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t : ℝ} (hmono : StrictMono fDerivInv)
    (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv) :
    normalizationFun Q L fDerivInv gam = t ↔ IsNormalizingBeta Q L fDerivInv gam t :=
  ⟨fun h ↦ h ▸ normalizationFun_spec hgam,
    fun ht ↦ IsNormalizingBeta.unique hgam.1 hmono (normalizationFun_spec hgam) ht⟩

/-- Subset-monotonicity version of `normalizationFun_eq_iff`. -/
theorem normalizationFun_eq_of_isNormalizingBeta_on [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam t : ℝ}
    (hgam : 0 < gam) (hmono : StrictMonoOn fDerivInv S)
    (ht : IsNormalizingBeta Q L fDerivInv gam t)
    (hS_norm : ∀ θ, -(normalizationFun Q L fDerivInv gam + L θ) / gam ∈ S)
    (hS_t : ∀ θ, -(t + L θ) / gam ∈ S) :
    normalizationFun Q L fDerivInv gam = t :=
  IsNormalizingBeta.unique_of_strictMonoOn hgam hmono
    (normalizationFun_spec ⟨hgam, t, ht⟩) ht hS_norm hS_t

/-- $Q$-a.e. normalization function $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}} :
\mathcal{A}_{\mathrm{a.e.}} \to \mathcal{B}_{\mathrm{a.e.}}$. -/
noncomputable def aeNormalizationFun (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (gam : ℝ) : ℝ :=
  @dite ℝ (∃ t : ℝ, IsNormalizingBetaAE Q L fDerivInv gam t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional formula for `aeNormalizationFun`. -/
theorem aeNormalizationFun_def (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (gam : ℝ) :
    aeNormalizationFun Q L fDerivInv gam =
      @dite ℝ (∃ t : ℝ, IsNormalizingBetaAE Q L fDerivInv gam t) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- For every $\gamma \in \mathcal{A}_{\mathrm{a.e.}}$, `aeNormalizationFun Q L fDerivInv gam`
satisfies `IsNormalizingBetaAE`. -/
theorem aeNormalizationFun_spec {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {gam : ℝ} (hgam : gam ∈ aePermissibleLambdaSet Q L fDerivInv) :
    IsNormalizingBetaAE Q L fDerivInv gam (aeNormalizationFun Q L fDerivInv gam) := by
  rw [aeNormalizationFun_def]
  split_ifs with h
  · exact Classical.choose_spec h
  · exact False.elim (h hgam.2)

/-- Uniqueness characterization of `aeNormalizationFun` when $\dot{f}^{-1}$ is strictly
increasing on $\mathbb{R}$. -/
theorem aeNormalizationFun_eq_iff {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam t : ℝ} (hmono : StrictMono fDerivInv)
    (hgam : gam ∈ aePermissibleLambdaSet Q L fDerivInv) :
    aeNormalizationFun Q L fDerivInv gam = t ↔ IsNormalizingBetaAE Q L fDerivInv gam t :=
  ⟨fun h ↦ h ▸ aeNormalizationFun_spec hgam,
    fun ht ↦ IsNormalizingBetaAE.unique hgam.1 hmono (aeNormalizationFun_spec hgam) ht⟩

/-- Subset-monotonicity characterization of `aeNormalizationFun`. -/
theorem aeNormalizationFun_eq_of_isNormalizingBetaAE_on {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam t : ℝ}
    (hgam : 0 < gam) (hmono : StrictMonoOn fDerivInv S)
    (ht : IsNormalizingBetaAE Q L fDerivInv gam t)
    (hS_norm : ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L fDerivInv gam + L θ) / gam ∈ S)
    (hS_t : ∀ᵐ θ ∂Q, -(t + L θ) / gam ∈ S) :
    aeNormalizationFun Q L fDerivInv gam = t :=
  IsNormalizingBetaAE.unique_of_strictMonoOn hgam hmono
    (aeNormalizationFun_spec ⟨hgam, t, ht⟩) ht hS_norm hS_t

/-- On a hereditarily Lindelöf space, when $\gamma \in \mathcal{A}$ and $\dot{f}^{-1}$ is
strictly increasing on $S$ containing the transformed arguments $Q$-a.e., `aeNormalizationFun`
and `normalizationFun` coincide. -/
theorem aeNormalizationFun_eq_normalizationFun_on [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam : ℝ}
    (hmono : StrictMonoOn fDerivInv S)
    (hgam : gam ∈ permissibleLambdaSet Q L fDerivInv)
    (hS_ae : ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L fDerivInv gam + L θ) / gam ∈ S)
    (hS_pt : ∀ᵐ θ ∂Q, -(normalizationFun Q L fDerivInv gam + L θ) / gam ∈ S) :
    aeNormalizationFun Q L fDerivInv gam = normalizationFun Q L fDerivInv gam :=
  aeNormalizationFun_eq_of_isNormalizingBetaAE_on hgam.1 hmono
    (normalizationFun_spec hgam).toAE hS_ae hS_pt

/-- Infimum multiplier $t^\star_{Q, \boldsymbol{z}} \triangleq \inf \mathcal{B}$ of the admissible
multiplier set $\mathcal{B}$. -/
noncomputable def tStar [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sInf (validBetaSet Q L fDerivInv lam)

/-- Definitional formula for `tStar`. -/
theorem tStar_def [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    tStar Q L fDerivInv lam = sInf (validBetaSet Q L fDerivInv lam) := by rfl

/-- $Q$-a.e. infimum multiplier $t^\star_{Q, \boldsymbol{z}, \mathrm{a.e.}} \triangleq
\inf \mathcal{B}_{\mathrm{a.e.}}$. -/
noncomputable def aeTStar (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sInf (aeValidBetaSet Q L fDerivInv lam)

/-- Definitional formula for `aeTStar`. -/
theorem aeTStar_def (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    aeTStar Q L fDerivInv lam = sInf (aeValidBetaSet Q L fDerivInv lam) := by rfl

/-- Infimum regularization factor $\lambda^\star \triangleq \inf \mathcal{A}$ of the permissible
regularization-factor set $\mathcal{A}$. -/
noncomputable def lambdaStar [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) : ℝ :=
  sInf (permissibleLambdaSet Q L fDerivInv)

/-- Definitional formula for `lambdaStar`. -/
theorem lambdaStar_def [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) :
    lambdaStar Q L fDerivInv = sInf (permissibleLambdaSet Q L fDerivInv) := by rfl

/-- $Q$-a.e. infimum regularization factor $\lambda^\star_{\mathrm{a.e.}} \triangleq
\inf \mathcal{A}_{\mathrm{a.e.}}$. -/
noncomputable def aeLambdaStar (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) : ℝ :=
  sInf (aePermissibleLambdaSet Q L fDerivInv)

/-- Definitional formula for `aeLambdaStar`. -/
theorem aeLambdaStar_def (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) :
    aeLambdaStar Q L fDerivInv = sInf (aePermissibleLambdaSet Q L fDerivInv) := by rfl

/-- The infimum regularization factor $\lambda^\star = \inf \mathcal{A}$ is always nonnegative. -/
theorem lambdaStar_nonneg [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) :
    0 ≤ lambdaStar Q L fDerivInv :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- The $Q$-a.e. infimum regularization factor $\lambda^\star_{\mathrm{a.e.}}$ is nonnegative. -/
theorem aeLambdaStar_nonneg (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) :
    0 ≤ aeLambdaStar Q L fDerivInv :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

end Papers.arxiv_2402_00501
