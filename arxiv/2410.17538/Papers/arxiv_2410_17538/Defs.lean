module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2410_17538.Value

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Primal-Dual Spectral Representations and Standing Assumptions

This module formalizes low-rank state transition representations, primal-dual state-action spectral
representations on `EuclideanSpace ℝ (Fin d)`, candidate transition parameterizations, and the five
standing assumptions of `arXiv:2410.17538v1` under standard Lean axioms, re-exporting
`Occupancy.lean` and `Value.lean`.

## Main declarations

* `Papers.arxiv_2410_17538.FeatureVec`, `IsNaiveSpectralRep`, `IsPrimalDualSpectralRep`,
  `primalDualDualFeature`, `isPrimalDualSpectralRep_of_isNaiveSpectralRep`:
  spectral decompositions on `EuclideanSpace ℝ (Fin d)` and the canonical dual feature map
  $\mu^\pi(s', a') = \frac{\pi(a' \mid s')}{\pi_b(a' \mid s')} \mu(s')$.
* `Papers.arxiv_2410_17538.HasLowRankReward`, `HasInitialRepresentation`,
  `HasConcentratability`: low-rank reward, initial-distribution representation, and
  concentratability assumptions.
* `Papers.arxiv_2410_17538.candidateSATransition`, `IsRealizableFamily`, `HasOLSRegularity`,
  `HasNCERegularity`: candidate state-action transition parameterization, realizable hypothesis
  family, and regularity assumptions for OLS and NCE representation learning.

## Source correspondence

* `sections/02-settings.tex`:
  low-rank spectral decomposition and Assumptions 1–2.
* `sections/03-algorithm.tex`:
  primal-dual spectral representation of $P^\pi$.
* `sections/04-analysis.tex`:
  Assumption 3 (realizable candidate representation family).
* `sections/A3-RepLearn.tex`:
  Assumptions 4–5 (OLS and NCE regularity).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_17538

/-- Euclidean feature space $\mathbb{R}^d$ modeled via canonical `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
abbrev FeatureVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Naive reparameterized spectral decomposition of the state transition density:
$P(s' \mid s, a) = \langle \phi(s, a),\, q(s') \mu(s') \rangle$ for all $s, s' \in S$, $a \in A$. -/
@[expose, nolint defsWithUnderscore]
def IsNaiveSpectralRep {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (P : S × A → S → ℝ) (q : S → ℝ)
    (φ : S × A → FeatureVec d) (μ : S → FeatureVec d) : Prop :=
  Measurable φ ∧ Measurable μ ∧ ∀ sa s', P sa s' = ⟪φ sa, q s' • μ s'⟫_ℝ

lemma isNaiveSpectralRep_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (P : S × A → S → ℝ) (q : S → ℝ)
    (φ : S × A → FeatureVec d) (μ : S → FeatureVec d) :
    IsNaiveSpectralRep P q φ μ =
      (Measurable φ ∧ Measurable μ ∧ ∀ sa s', P sa s' = ⟪φ sa, q s' • μ s'⟫_ℝ) := by rfl

@[simp]
lemma isNaiveSpectralRep_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    {P : S × A → S → ℝ} {q : S → ℝ}
    {φ : S × A → FeatureVec d} {μ : S → FeatureVec d} :
    IsNaiveSpectralRep P q φ μ ↔
      Measurable φ ∧ Measurable μ ∧ ∀ sa s', P sa s' = ⟪φ sa, q s' • μ s'⟫_ℝ := by
  rw [isNaiveSpectralRep_def]

/-- Primal-dual spectral representation of the state-action transition density:
$P^\pi(s', a' \mid s, a) =
  \langle \phi(s, a),\, q(s') \pi_b(a' \mid s') \mu^\pi(s', a') \rangle$. -/
@[expose, nolint defsWithUnderscore]
def IsPrimalDualSpectralRep {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {d : ℕ} (P : S × A → S → ℝ) (π πb : S → A → ℝ) (q : S → ℝ)
    (φ μPi : S × A → FeatureVec d) : Prop :=
  Measurable φ ∧ Measurable μPi ∧
    ∀ sa sa', saTransitionDensity P π sa sa' =
      ⟪φ sa, (q sa'.1 * πb sa'.1 sa'.2) • μPi sa'⟫_ℝ

lemma isPrimalDualSpectralRep_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (P : S × A → S → ℝ) (π πb : S → A → ℝ) (q : S → ℝ)
    (φ μPi : S × A → FeatureVec d) :
    IsPrimalDualSpectralRep P π πb q φ μPi =
      (Measurable φ ∧ Measurable μPi ∧
        ∀ sa sa', saTransitionDensity P π sa sa' =
          ⟪φ sa, (q sa'.1 * πb sa'.1 sa'.2) • μPi sa'⟫_ℝ) := by rfl

@[simp]
lemma isPrimalDualSpectralRep_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    {P : S × A → S → ℝ} {π πb : S → A → ℝ}
    {q : S → ℝ} {φ μPi : S × A → FeatureVec d} :
    IsPrimalDualSpectralRep P π πb q φ μPi ↔
      Measurable φ ∧ Measurable μPi ∧
        ∀ sa sa', saTransitionDensity P π sa sa' =
          ⟪φ sa, (q sa'.1 * πb sa'.1 sa'.2) • μPi sa'⟫_ℝ := by
  rw [isPrimalDualSpectralRep_def]

/-- Canonical dual feature map
$\mu^\pi(s', a') = \frac{\pi(a' \mid s')}{\pi_b(a' \mid s')} \mu(s')$ inducing a primal-dual
spectral representation from a state transition decomposition. -/
@[nolint defsWithUnderscore]
noncomputable def primalDualDualFeature {S A : Type*} {d : ℕ}
    (π πb : S → A → ℝ) (μ : S → FeatureVec d) (sa' : S × A) : FeatureVec d :=
  (π sa'.1 sa'.2 / πb sa'.1 sa'.2) • μ sa'.1

lemma primalDualDualFeature_def {S A : Type*} {d : ℕ}
    (π πb : S → A → ℝ) (μ : S → FeatureVec d) :
    primalDualDualFeature π πb μ = fun sa' ↦ (π sa'.1 sa'.2 / πb sa'.1 sa'.2) • μ sa'.1 := by rfl

@[simp]
lemma primalDualDualFeature_apply {S A : Type*} {d : ℕ}
    (π πb : S → A → ℝ) (μ : S → FeatureVec d) (sa' : S × A) :
    primalDualDualFeature π πb μ sa' = (π sa'.1 sa'.2 / πb sa'.1 sa'.2) • μ sa'.1 := by rfl

/-- Any naive state transition decomposition
$P(s' \mid s, a) = \langle \phi(s, a), q(s')\mu(s') \rangle$ induces a primal-dual spectral
representation of $P^\pi$ via `primalDualDualFeature π πb μ` whenever `πb s' a' = 0 → π s' a' = 0`
(in particular whenever `πb > 0`). -/
theorem isPrimalDualSpectralRep_of_isNaiveSpectralRep {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    {P : S × A → S → ℝ} {π πb : S → A → ℝ} {q : S → ℝ}
    {φ : S × A → FeatureVec d} {μ : S → FeatureVec d}
    (hrep : IsNaiveSpectralRep P q φ μ)
    (hπ : Measurable (Function.uncurry π)) (hπb : Measurable (Function.uncurry πb))
    (hsupp : ∀ s' a', πb s' a' = 0 → π s' a' = 0) :
    IsPrimalDualSpectralRep P π πb q φ (primalDualDualFeature π πb μ) := by
  refine ⟨hrep.1, ?_, fun sa sa' ↦ ?_⟩
  · rw [primalDualDualFeature_def]
    exact (hπ.div hπb).smul (hrep.2.1.comp measurable_fst)
  · rw [saTransitionDensity_apply, hrep.2.2 sa sa'.1, primalDualDualFeature_apply, smul_smul]
    by_cases h0 : πb sa'.1 sa'.2 = 0
    · simp [h0, hsupp sa'.1 sa'.2 h0]
    · have hsc : (q sa'.1 * πb sa'.1 sa'.2) * (π sa'.1 sa'.2 / πb sa'.1 sa'.2) =
          π sa'.1 sa'.2 * q sa'.1 := by field_simp [h0]
      rw [hsc, ← smul_smul]
      simp only [inner_smul_right]
      ring

/-- Low-rank reward linear representation $r(s, a) = \langle \phi(s, a), \theta_r \rangle$. -/
@[expose, nolint defsWithUnderscore]
def HasLowRankReward {S A : Type*} {d : ℕ} (r : S × A → ℝ) (φ : S × A → FeatureVec d)
    (θr : FeatureVec d) : Prop :=
  ∀ sa, r sa = ⟪φ sa, θr⟫_ℝ

lemma hasLowRankReward_def {S A : Type*} {d : ℕ} (r : S × A → ℝ) (φ : S × A → FeatureVec d)
    (θr : FeatureVec d) :
    HasLowRankReward r φ θr = (∀ sa, r sa = ⟪φ sa, θr⟫_ℝ) := by rfl

@[simp]
lemma hasLowRankReward_iff {S A : Type*} {d : ℕ} {r : S × A → ℝ} {φ : S × A → FeatureVec d}
    {θr : FeatureVec d} :
    HasLowRankReward r φ θr ↔ ∀ sa, r sa = ⟪φ sa, θr⟫_ℝ := by rw [hasLowRankReward_def]

/-- **Initial-distribution linear representation assumption**: there exists
$\omega_0 \in \mathbb{R}^d$ such that $\mu_0(s) = q(s) \langle \mu(s), \omega_0 \rangle$ for all
$s \in S$. -/
@[expose, nolint defsWithUnderscore]
def HasInitialRepresentation {S : Type*} {d : ℕ} (μ₀ q : S → ℝ)
    (μ : S → FeatureVec d) : Prop :=
  ∃ ω₀ : FeatureVec d, ∀ s, μ₀ s = q s * ⟪μ s, ω₀⟫_ℝ

lemma hasInitialRepresentation_def {S : Type*} {d : ℕ} (μ₀ q : S → ℝ) (μ : S → FeatureVec d) :
    HasInitialRepresentation μ₀ q μ =
      ∃ ω₀ : FeatureVec d, ∀ s, μ₀ s = q s * ⟪μ s, ω₀⟫_ℝ := by rfl

@[simp]
lemma hasInitialRepresentation_iff {S : Type*} {d : ℕ} {μ₀ q : S → ℝ} {μ : S → FeatureVec d} :
    HasInitialRepresentation μ₀ q μ ↔
      ∃ ω₀ : FeatureVec d, ∀ s, μ₀ s = q s * ⟪μ s, ω₀⟫_ℝ := by
  rw [hasInitialRepresentation_def]

/-- **Concentratability assumption**: $d^\pi(s, a) \le C_\infty^\pi d^{\pi_b}(s, a)$ (and when
$d^{\pi_b}(s, a) > 0$, equivalently $d^\pi(s, a) / d^{\pi_b}(s, a) \le C_\infty^\pi$) for all
$(s, a) \in S \times A$, with $0 \le C_\infty^\pi$. -/
@[expose, nolint defsWithUnderscore]
def HasConcentratability {S A : Type*} (dPi dPib : S × A → ℝ) (Cpi : ℝ) : Prop :=
  0 ≤ Cpi ∧ ∀ sa, dPi sa ≤ Cpi * dPib sa

lemma hasConcentratability_def {S A : Type*} (dPi dPib : S × A → ℝ) (Cpi : ℝ) :
    HasConcentratability dPi dPib Cpi = (0 ≤ Cpi ∧ ∀ sa, dPi sa ≤ Cpi * dPib sa) := by rfl

@[simp]
lemma hasConcentratability_iff {S A : Type*} {dPi dPib : S × A → ℝ} {Cpi : ℝ} :
    HasConcentratability dPi dPib Cpi ↔ 0 ≤ Cpi ∧ ∀ sa, dPi sa ≤ Cpi * dPib sa := by
  rw [hasConcentratability_def]

lemma HasConcentratability.ratio_le {S A : Type*} {dPi dPib : S × A → ℝ} {Cpi : ℝ}
    (hc : HasConcentratability dPi dPib Cpi) (hdPib : ∀ sa, 0 ≤ dPib sa) (sa : S × A) :
    stationaryCorrectionRatio dPi dPib sa ≤ Cpi := by
  rw [stationaryCorrectionRatio_apply]
  rcases (hdPib sa).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact hc.1
  · exact (div_le_iff₀ hpos).mpr (hc.2 sa)

/-- State-action transition kernel induced by a candidate feature pair
$(\hat{\phi}, \hat{\mu}^\pi)$:
$\hat{P}^\pi(s', a' \mid s, a) = d_P^{\pi_b}(s', a') \langle \hat{\phi}(s, a),
\hat{\mu}^\pi(s', a') \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def candidateSATransition {S A : Type*} {d : ℕ} (dPib : S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (sa sa' : S × A) : ℝ :=
  dPib sa' * ⟪rep.1 sa, rep.2 sa'⟫_ℝ

lemma candidateSATransition_def {S A : Type*} {d : ℕ} (dPib : S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) :
    candidateSATransition dPib rep = fun sa sa' ↦ dPib sa' * ⟪rep.1 sa, rep.2 sa'⟫_ℝ := by rfl

@[simp]
lemma candidateSATransition_apply {S A : Type*} {d : ℕ} (dPib : S × A → ℝ)
    (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (sa sa' : S × A) :
    candidateSATransition dPib rep sa sa' = dPib sa' * ⟪rep.1 sa, rep.2 sa'⟫_ℝ := by rfl

/-- Joint measurability of `candidateSATransition dPib rep` when `dPib`, `rep.1`, and `rep.2` are
measurable. -/
lemma measurable_uncurry_candidateSATransition {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    {dPib : S × A → ℝ} {rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hd : Measurable dPib) (h1 : Measurable rep.1) (h2 : Measurable rep.2) :
    Measurable (Function.uncurry (candidateSATransition dPib rep)) := by
  have hm_inner : Measurable (fun p : (S × A) × (S × A) ↦ ⟪rep.1 p.1, rep.2 p.2⟫_ℝ) :=
    continuous_inner.measurable.comp ((h1.comp measurable_fst).prodMk (h2.comp measurable_snd))
  exact (hd.comp measurable_snd).mul hm_inner

/-- **Realizability of a finite candidate representation family $\mathcal{F}$**: every
$(\hat{\phi}, \hat{\mu}^\pi) \in \mathcal{F}$ consists of measurable maps inducing a valid
state-action transition density on `(S × A, νS.prod νA)`, and the ground-truth pair
$(\phi^\star, \mu^{\pi, \star})$ belongs to $\mathcal{F}$. -/
@[expose, nolint defsWithUnderscore]
def IsRealizableFamily {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (νS : Measure S) (νA : Measure A) (dPib : S × A → ℝ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)) : Prop :=
  repStar ∈ F ∧
    ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2 ∧
      ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib rep sa)

lemma isRealizableFamily_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (νS : Measure S) (νA : Measure A) (dPib : S × A → ℝ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)) :
    IsRealizableFamily νS νA dPib F repStar =
      (repStar ∈ F ∧
        ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2 ∧
          ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib rep sa)) := by rfl

@[simp]
lemma isRealizableFamily_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    {νS : Measure S} {νA : Measure A} {dPib : S × A → ℝ}
    {F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d))}
    {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)} :
    IsRealizableFamily νS νA dPib F repStar ↔
      repStar ∈ F ∧
        ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2 ∧
          ∀ sa, IsProbDensity (νS.prod νA) (candidateSATransition dPib rep sa) := by
  rw [isRealizableFamily_def]

/-- **Regularity assumption for OLS representation learning**:
(1) $P^\pi(s', a' \mid s, a) \ge 1 / C_P > 0$ for all $s, a, s', a'$;
(2) $d^{\pi_b}(s, a) / d^{\pi_b}(s', a') \le C_{\mathrm{cov}}$ with $d^{\pi_b} > 0$. -/
@[expose, nolint defsWithUnderscore]
def HasOLSRegularity {S A : Type*} (Ppi : S × A → S × A → ℝ) (dPib : S × A → ℝ)
    (CP Ccov : ℝ) : Prop :=
  0 < CP ∧ 0 < Ccov ∧
    (∀ sa sa', 1 / CP ≤ Ppi sa sa') ∧
    (∀ sa, 0 < dPib sa) ∧
    (∀ sa sa', dPib sa / dPib sa' ≤ Ccov)

lemma hasOLSRegularity_def {S A : Type*} (Ppi : S × A → S × A → ℝ) (dPib : S × A → ℝ)
    (CP Ccov : ℝ) :
    HasOLSRegularity Ppi dPib CP Ccov =
      (0 < CP ∧ 0 < Ccov ∧
        (∀ sa sa', 1 / CP ≤ Ppi sa sa') ∧
        (∀ sa, 0 < dPib sa) ∧
        (∀ sa sa', dPib sa / dPib sa' ≤ Ccov)) := by rfl

@[simp]
lemma hasOLSRegularity_iff {S A : Type*} {Ppi : S × A → S × A → ℝ} {dPib : S × A → ℝ}
    {CP Ccov : ℝ} :
    HasOLSRegularity Ppi dPib CP Ccov ↔
      0 < CP ∧ 0 < Ccov ∧
        (∀ sa sa', 1 / CP ≤ Ppi sa sa') ∧
        (∀ sa, 0 < dPib sa) ∧
        (∀ sa sa', dPib sa / dPib sa' ≤ Ccov) := by rw [hasOLSRegularity_def]

/-- **Regularity assumption for NCE representation learning**:
$d_P^{\pi_b}(s, a) \ge 1 / C_d > 0$ for all $(s, a) \in S \times A$. -/
@[expose, nolint defsWithUnderscore]
def HasNCERegularity {S A : Type*} (dPib : S × A → ℝ) (Cd : ℝ) : Prop :=
  0 < Cd ∧ ∀ sa, 1 / Cd ≤ dPib sa

lemma hasNCERegularity_def {S A : Type*} (dPib : S × A → ℝ) (Cd : ℝ) :
    HasNCERegularity dPib Cd = (0 < Cd ∧ ∀ sa, 1 / Cd ≤ dPib sa) := by rfl

@[simp]
lemma hasNCERegularity_iff {S A : Type*} {dPib : S × A → ℝ} {Cd : ℝ} :
    HasNCERegularity dPib Cd ↔ 0 < Cd ∧ ∀ sa, 1 / Cd ≤ dPib sa := by rw [hasNCERegularity_def]

end Papers.arxiv_2410_17538
