module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v1), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.PPLExpectation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# PPL-Weights and Estimators for Gibbs, Poisson, Hard-Core, and Strauss Models

This module formalizes Section 4.1 (through Section 4.1.3), Section 4.2, and Appendix A.1.3–A.1.4
of Jansson and Cronie (`arXiv:2405.19523v1`), covering general Gibbs PPL-weight representations
(Theorem 4, `\label{thm:PPLweights}`), Poisson, hard-core (`\label{lemma:HardCore}`), and Strauss
(`\label{lemma:Strauss}`) processes, two-sided local-stability bounds, and Section 4.2 weight
estimators (`\label{e:WeightEst}`). Geyer saturation processes are in `GeyerModel.lean`.

## Main declarations

- `Papers.«arxiv-2405.19523».autoPredictionError_eq_innovationError`,
  `Papers.«arxiv-2405.19523».pplWeight_self_eq_one`,
  `Papers.«arxiv-2405.19523».pplCompensator_self_ae_eq`,
  `Papers.«arxiv-2405.19523».pplWeight_gibbs`, `Papers.«arxiv-2405.19523».pplWeight_gibbs_pullOut`,
  `Papers.«arxiv-2405.19523».pplWeight_gibbs_of_add`,
  `Papers.«arxiv-2405.19523».pairwiseGibbsInteraction`,
  `Papers.«arxiv-2405.19523».pplWeight_gibbs_poisson`: Theorem 4 and Poisson specialization.
- `Papers.«arxiv-2405.19523».hardCoreCondIntensity`,
  `Papers.«arxiv-2405.19523».isRepulsiveModel_hardCoreCondIntensity`,
  `Papers.«arxiv-2405.19523».pplWeight_hardCoreCondIntensity`,
  `Papers.«arxiv-2405.19523».pplWeight_hardCoreCondIntensity_le`,
  `Papers.«arxiv-2405.19523».pplCompensator_hardCoreCondIntensity`: hard-core process & Lemma 1.
- `Papers.«arxiv-2405.19523».straussNeighborCount`,
  `Papers.«arxiv-2405.19523».straussCondIntensity`,
  `Papers.«arxiv-2405.19523».isRepulsiveModel_straussCondIntensity`,
  `Papers.«arxiv-2405.19523».pplWeight_straussCondIntensity`,
  `Papers.«arxiv-2405.19523».pplWeight_straussCondIntensity_zero`,
  `Papers.«arxiv-2405.19523».pplWeight_straussCondIntensity_le`: Strauss process and Lemma 2.
- `Papers.«arxiv-2405.19523».pplWeight_between_of_isLocallyStableModel`,
  `Papers.«arxiv-2405.19523».le_locallyStableLower_of_isAttractiveModel`,
  `Papers.«arxiv-2405.19523».pplWeightMidpointEst`, `Papers.«arxiv-2405.19523».pplWeightRatioEst`,
  `Papers.«arxiv-2405.19523».pplWeightSampleEst`,
  `Papers.«arxiv-2405.19523».pplWeightSpatialAvgEst`,
  `Papers.«arxiv-2405.19523».bermanTurnerPredError`: Section 4.2 bounds and estimators, and
  Appendix B Berman–Turner quadrature rewrite.

## Source correspondence

- `main.tex` (`arXiv:2405.19523v1`), Section 4 (`\label{s:Gibbs}`),
  Theorem 4 (`\label{thm:PPLweights}`), Lemma 1 (`\label{lemma:HardCore}`), Lemma 2
  (`\label{lemma:Strauss}`), `\eqref{e:WeightEst}`, and Appendix B (`\label{sec:implementation}`).

## Convention note

- `main.tex:614,963-978,1003,3410` (Lemma 1 & Lemma 2 at $\gamma = 0$): `main.tex:1003,3410` obtain
  the hard-core PPL weight via $\gamma \to 0^+$ / $0/0 = 1$, whereas Lean's real division matches
  the `0/0 = 0` convention of `main.tex:614`, introducing the training-support indicator
  $\mathbf{1}\{u \notin \bigcup_{y \in X^T} b(y, R)\}$ in `pplWeight_hardCoreCondIntensity`
  (dropped a.e. on the support in `pplWeight_hardCoreCondIntensity_of_notMem` and cancelling
  unconditionally in `pplCompensator_hardCoreCondIntensity`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 1. General Gibbs PPL-weights (Theorem 4) and Poisson specialization -/

section GeneralGibbsWeights

private lemma pointConfig_union_self {S : Type*} [Bornology S] (x : PointConfig S) :
    x.union x = x := by
  ext u; simp [PointConfig.pts_union]

/-- Pairwise interaction potential $\Phi_2(u, \mathbf{x}; \theta) = \sum_{x \in \mathbf{x}}
g_\theta(u, x)$ (Section 4.1). -/
def pairwiseGibbsInteraction {Θ S : Type*} [Bornology S] (g : S → S → Θ → ℝ)
    (u : S) (x : PointConfig S) (θ : Θ) : ℝ :=
  ∑' y : x.pts, g u y.1 θ

/-- Defining equation for `pairwiseGibbsInteraction`. -/
theorem pairwiseGibbsInteraction_def {Θ S : Type*} [Bornology S] (g : S → S → Θ → ℝ)
    (u : S) (x : PointConfig S) (θ : Θ) :
    pairwiseGibbsInteraction g u x θ = ∑' y : x.pts, g u y.1 θ := (rfl)

/-- Disjoint additivity of `pairwiseGibbsInteraction` for summable interactions. -/
theorem pairwiseGibbsInteraction_union_disjoint {Θ S : Type*} [Bornology S] (g : S → S → Θ → ℝ)
    (u : S) (θ : Θ) {x y : PointConfig S} (hx : Summable fun v : x.pts ↦ g u v.1 θ)
    (hy : Summable fun v : y.pts ↦ g u v.1 θ) (hd : Disjoint x.pts y.pts) :
    pairwiseGibbsInteraction g u (x.union y) θ =
      pairwiseGibbsInteraction g u x θ + pairwiseGibbsInteraction g u y θ := by
  classical
  rw [pairwiseGibbsInteraction_def, pairwiseGibbsInteraction_def, pairwiseGibbsInteraction_def,
    PointConfig.pts_union, tsum_subtype (x.pts ∪ y.pts) (fun v ↦ g u v θ),
    tsum_subtype x.pts (fun v ↦ g u v θ), tsum_subtype y.pts (fun v ↦ g u v θ)]
  have hsum : Summable (x.pts.indicator fun v ↦ g u v θ) := by
    rwa [← summable_subtype_iff_indicator]
  have hsum' : Summable (y.pts.indicator fun v ↦ g u v θ) := by
    rwa [← summable_subtype_iff_indicator]
  have hind : (x.pts ∪ y.pts).indicator (fun v ↦ g u v θ) =
      fun v ↦ x.pts.indicator (fun v ↦ g u v θ) v + y.pts.indicator (fun v ↦ g u v θ) v := by
    ext v
    by_cases hvx : v ∈ x.pts <;> by_cases hvy : v ∈ y.pts
    · exact absurd hvy (Set.disjoint_left.mp hd hvx)
    · simp [hvx, hvy]
    · simp [hvx, hvy]
    · simp [hvx, hvy]
  rw [hind]
  exact hsum.tsum_add hsum'

variable {Ω Θ S : Type*} [MeasurableSpace Ω] [Bornology S] [MeasurableSpace S]

/-- Under auto-prediction ($X^V = X^T = X$, $p \equiv 1$), `autoPredictionError` coincides with
`innovationError`. -/
theorem autoPredictionError_eq_innovationError (μ : Measure S) (lam h : S → PointConfig S → ℝ)
    (A : Set S) (x : PointConfig S) :
    autoPredictionError μ lam h A x = innovationError μ lam h A x := by
  rw [autoPredictionError_def, innovationError_def]

/-- Under auto-prediction ($X^V = X^T = X$ and $p \equiv 1$), whenever $\lambda(u \mid X) \ne 0$,
`pplWeight` equals $1$ identically. -/
theorem pplWeight_self_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : S → PointConfig S → ℝ) {X : Ω → PointConfig S} (hX : Measurable X)
    {u : S} (hne : ∀ ω, lam u (X ω) ≠ 0) :
    (fun ω ↦ pplWeight P lam (fun _ ↦ 1) X X u ω) = fun _ ↦ 1 := by
  have hdiv : (fun ω ↦ lam u ((X ω).union (X ω)) / lam u (X ω)) = fun _ ↦ (1 : ℝ) := by
    ext ω; rw [pointConfig_union_self, div_self (hne ω)]
  ext ω
  simp only [pplWeight_def, hdiv, condExp_const (trainSigma_le hX) (1 : ℝ), one_mul]

/-- Under auto-prediction ($X^V = X^T = X$, $p \equiv 1$), for any `X`-measurable conditional
intensity $\lambda(u \mid X)$, the PPL compensator agrees $P$-a.e. with $\lambda(u \mid X)$
(Theorem 4, auto-prediction case). -/
theorem pplCompensator_self_ae_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : S → PointConfig S → ℝ) {X : Ω → PointConfig S} (hX : Measurable X) (u : S)
    (hlam : Measurable fun x : PointConfig S ↦ lam u x)
    (hInt : Integrable (fun ω ↦ lam u (X ω)) P) :
    (fun ω ↦ pplCompensator P lam (fun _ ↦ 1) X X u ω) =ᵐ[P] fun ω ↦ lam u (X ω) := by
  have hQuotInt : Integrable (fun ω ↦ lam u ((X ω).union (X ω)) / lam u (X ω)) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · have hmeas : Measurable (fun ω ↦ lam u ((X ω).union (X ω)) / lam u (X ω)) := by
        simp_rw [pointConfig_union_self]; exact (hlam.comp hX).div (hlam.comp hX)
      exact hmeas.aestronglyMeasurable
    · rw [pointConfig_union_self, Real.norm_eq_abs]
      by_cases h0 : lam u (X ω) = 0
      · simp [h0]
      · simp [div_self h0]
  have hcomp := pplCompensator_ae_eq_condExp P lam (fun _ ↦ 1) X X u hlam hQuotInt
    (by simpa only [pointConfig_union_self] using hInt)
    (fun ω h0 ↦ by simpa only [pointConfig_union_self] using h0)
  have hce := condExp_of_stronglyMeasurable (trainSigma_le hX)
    (stronglyMeasurable_trainSigma_comp X hlam) hInt
  filter_upwards [hcomp] with ω h1
  rw [h1, one_mul]
  simpa only [pointConfig_union_self] using congrFun hce ω

/-- **Gibbs PPL-weight ratio identity** (Theorem 4): for $\lambda_\theta(u \mid \mathbf{x}) =
\mathrm{e}^{\Phi_1(u;\theta) + \Phi_2(u,\mathbf{x};\theta)}$, the baseline term $\Phi_1$ cancels
and $V_\theta(u, X^T, X^V) = p(u)\mathbb{E}[\mathrm{e}^{\Phi_2(u, X^T \cup X^V;\theta) -
\Phi_2(u, X^T;\theta)} \mid X^T]$. -/
theorem pplWeight_gibbs (P : Measure Ω) (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ)
    (θ : Θ) (p : S → ℝ) (X_T X_V : Ω → PointConfig S) (u : S) :
    pplWeight P (gibbsCondIntensity Φ₁ Φ₂ θ) p X_T X_V u =
      fun ω ↦ p u *
        P[fun ω' ↦ Real.exp (Φ₂ u ((X_T ω').union (X_V ω')) θ - Φ₂ u (X_T ω') θ) |
          trainSigma X_T] ω := by
  ext ω
  rw [pplWeight_def]
  have hquot :
      (fun ω' ↦ gibbsCondIntensity Φ₁ Φ₂ θ u ((X_T ω').union (X_V ω')) /
        gibbsCondIntensity Φ₁ Φ₂ θ u (X_T ω')) =
      fun ω' ↦ Real.exp (Φ₂ u ((X_T ω').union (X_V ω')) θ - Φ₂ u (X_T ω') θ) := by
    ext ω'; rw [gibbsCondIntensity_def, gibbsCondIntensity_def, ← Real.exp_sub]; congr 1; ring
  rw [hquot]

/-- **Gibbs PPL-weight pulled-out representation** (Theorem 4, `\eqref{eq:PPLweight_nonlinear}`):
$V_\theta(u, X^T, X^V) = p(u)\mathrm{e}^{-\Phi_2(u, X^T;\theta)}
\mathbb{E}[\mathrm{e}^{\Phi_2(u, X^T \cup X^V;\theta)} \mid X^T]$ almost surely. -/
theorem pplWeight_gibbs_pullOut (P : Measure Ω) (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (p : S → ℝ) (X_T X_V : Ω → PointConfig S) (u : S)
    (hPhi2T : Measurable fun x : PointConfig S ↦ Φ₂ u x θ)
    (hFullInt : Integrable (fun ω ↦ Real.exp (Φ₂ u ((X_T ω).union (X_V ω)) θ)) P)
    (hDiffInt :
      Integrable (fun ω ↦ Real.exp (Φ₂ u ((X_T ω).union (X_V ω)) θ - Φ₂ u (X_T ω) θ)) P) :
    pplWeight P (gibbsCondIntensity Φ₁ Φ₂ θ) p X_T X_V u =ᵐ[P]
      fun ω ↦ p u * Real.exp (-Φ₂ u (X_T ω) θ) *
        P[fun ω' ↦ Real.exp (Φ₂ u ((X_T ω').union (X_V ω')) θ) | trainSigma X_T] ω := by
  have hsm : StronglyMeasurable[trainSigma X_T] (fun ω ↦ Real.exp (-Φ₂ u (X_T ω) θ)) :=
    stronglyMeasurable_trainSigma_comp X_T (Real.continuous_exp.measurable.comp hPhi2T.neg)
  have hsplit : (fun ω' ↦ Real.exp (Φ₂ u ((X_T ω').union (X_V ω')) θ - Φ₂ u (X_T ω') θ)) =
      (fun ω' ↦ Real.exp (-Φ₂ u (X_T ω') θ)) *
        fun ω' ↦ Real.exp (Φ₂ u ((X_T ω').union (X_V ω')) θ) := by
    ext ω'; rw [Pi.mul_apply, ← Real.exp_add, neg_add_eq_sub]
  have hProdInt :
      Integrable ((fun ω' ↦ Real.exp (-Φ₂ u (X_T ω') θ)) *
        fun ω' ↦ Real.exp (Φ₂ u ((X_T ω').union (X_V ω')) θ)) P := by
    rwa [← hsplit]
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hsm hProdInt hFullInt
  filter_upwards [hpull] with ω hω
  rw [pplWeight_gibbs, mul_assoc, hsplit]
  exact congrArg (p u * ·) hω

/-- **Linear/additive interaction Gibbs PPL-weight** (Theorem 4, `\eqref{eq:PPLweight_linear}`):
when $\Phi_2(u, \mathbf{x} \cup \mathbf{y}; \theta) =
\Phi_2(u, \mathbf{x}; \theta) + \Phi_2(u, \mathbf{y}; \theta)$ on disjoint configurations
$(X^T, X^V)$, $V_\theta(u, X^T, X^V) = p(u)\mathbb{E}[\mathrm{e}^{\Phi_2(u, X^V;\theta)} \mid
X^T]$. -/
theorem pplWeight_gibbs_of_add (P : Measure Ω) (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (p : S → ℝ) (X_T X_V : Ω → PointConfig S) (u : S)
    (hDisj : ∀ ω, Disjoint (X_T ω).pts (X_V ω).pts)
    (hAdd : ∀ ⦃x y : PointConfig S⦄, Disjoint x.pts y.pts →
      Φ₂ u (x.union y) θ = Φ₂ u x θ + Φ₂ u y θ) :
    pplWeight P (gibbsCondIntensity Φ₁ Φ₂ θ) p X_T X_V u =
      fun ω ↦ p u * P[fun ω' ↦ Real.exp (Φ₂ u (X_V ω') θ) | trainSigma X_T] ω := by
  rw [pplWeight_gibbs]
  have hfun : (fun ω' ↦ Real.exp (Φ₂ u ((X_T ω').union (X_V ω')) θ - Φ₂ u (X_T ω') θ)) =
      fun ω' ↦ Real.exp (Φ₂ u (X_V ω') θ) := by
    ext ω'; rw [hAdd (hDisj ω'), add_sub_cancel_left]
  rw [hfun]

/-- **Poisson specialization of Gibbs PPL-weight** (Section 4.1.1): when $\Phi_2 \equiv 0$,
$V_\theta(u, X^T, X^V) = p(u)$. -/
theorem pplWeight_gibbs_poisson (P : Measure Ω) [IsProbabilityMeasure P] (Φ₁ : S → Θ → ℝ)
    (θ : Θ) (p : S → ℝ) {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) (u : S) :
    pplWeight P (gibbsCondIntensity Φ₁ (fun _ _ _ ↦ 0) θ) p X_T X_V u = fun _ ↦ p u := by
  rw [pplWeight_gibbs]; simp [condExp_const (trainSigma_le hXT)]

end GeneralGibbsWeights

/-! ### 2. Hard-core and Strauss Gibbs models (Sections 4.1.2–4.1.3) -/

section HardCoreAndStrauss

variable {S : Type*} [MetricSpace S]

/-- **Hard-core conditional intensity** (Section 4.1.2):
$\lambda(u \mid \mathbf{x}) = \beta \mathbf{1}\{u \notin \bigcup_{x \in \mathbf{x}} b(x, R)\}$. -/
def hardCoreCondIntensity (β R : ℝ) (u : S) (x : PointConfig S) : ℝ :=
  (⋃ y ∈ x.pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ β) u

/-- Defining equation for `hardCoreCondIntensity`. -/
theorem hardCoreCondIntensity_def (β R : ℝ) (u : S) (x : PointConfig S) :
    hardCoreCondIntensity β R u x =
      (⋃ y ∈ x.pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ β) u := (rfl)

/-- Membership in the union of radius-`R` closed balls around `x.pts` is equivalent to nonempty
intersection of `x.pts` with `Metric.closedBall u R`. -/
theorem mem_iUnion_closedBall_iff_ncard_ne_zero {R : ℝ} {u : S} {x : PointConfig S} :
    (u ∈ ⋃ y ∈ x.pts, Metric.closedBall y R) ↔ (x.pts ∩ Metric.closedBall u R).ncard ≠ 0 := by
  have hfin : (x.pts ∩ Metric.closedBall u R).Finite := x.finite_inter Metric.isBounded_closedBall
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, hyx, hyu⟩
    exact Set.ncard_ne_zero_of_mem ⟨hyx, by rwa [Metric.mem_closedBall, dist_comm]⟩ hfin
  · intro hne
    obtain ⟨y, hyx, hyu⟩ := (Set.ncard_pos hfin).mp (Nat.pos_of_ne_zero hne)
    exact ⟨y, hyx, by rwa [Metric.mem_closedBall, dist_comm]⟩

/-- Measurability of `x ↦ hardCoreCondIntensity β R u x` on `PointConfig S`. -/
theorem measurable_hardCoreCondIntensity [MeasurableSpace S] [BorelSpace S]
    (β R : ℝ) (u : S) :
    Measurable fun x : PointConfig S ↦ hardCoreCondIntensity β R u x := by
  have hnc : Measurable fun x : PointConfig S ↦ (x.pts ∩ Metric.closedBall u R).ncard :=
    measurable_ncard_inter_of_isBounded Metric.isBounded_closedBall measurableSet_closedBall
  have hset : MeasurableSet {x : PointConfig S | (x.pts ∩ Metric.closedBall u R).ncard = 0} :=
    hnc (measurableSet_singleton 0)
  have hfn : (fun x : PointConfig S ↦ hardCoreCondIntensity β R u x) =
      {x : PointConfig S | (x.pts ∩ Metric.closedBall u R).ncard = 0}.indicator fun _ ↦ β := by
    ext x
    by_cases hx : (x.pts ∩ Metric.closedBall u R).ncard = 0
    · have hnot : u ∉ ⋃ y ∈ x.pts, Metric.closedBall y R := by
        rwa [mem_iUnion_closedBall_iff_ncard_ne_zero, not_not]
      rw [hardCoreCondIntensity_def, Set.indicator_of_mem hnot, Set.indicator_of_mem hx]
    · have hmem : u ∈ ⋃ y ∈ x.pts, Metric.closedBall y R :=
        mem_iUnion_closedBall_iff_ncard_ne_zero.mpr hx
      rw [hardCoreCondIntensity_def, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem),
        Set.indicator_of_notMem hx]
  rw [hfn]; exact measurable_const.indicator hset

/-- **Hard-core repulsiveness** (Lemma 1, part 1): for $\beta \ge 0$, `hardCoreCondIntensity β R`
is a repulsive point process model. -/
theorem isRepulsiveModel_hardCoreCondIntensity {β : ℝ} (hβ : 0 ≤ β) (R : ℝ) :
    IsRepulsiveModel (hardCoreCondIntensity (S := S) β R) := by
  rw [isRepulsiveModel_iff]
  intro u x y hxy
  rw [hardCoreCondIntensity_def, hardCoreCondIntensity_def]
  by_cases hy : u ∈ ⋃ z ∈ y.pts, Metric.closedBall z R
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
    exact Set.indicator_apply_nonneg fun _ ↦ hβ
  · have hx : u ∉ ⋃ z ∈ x.pts, Metric.closedBall z R := fun hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨z, hzx, hzu⟩
      exact hy (Set.mem_iUnion₂.mpr ⟨z, hxy hzx, hzu⟩)
    rw [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_mem (Set.mem_compl hy)]

/-- At $R = 0$ and outside `x.pts`, the hard-core conditional intensity equals $\beta$. -/
theorem hardCoreCondIntensity_zero_radius {β : ℝ} {u : S} {x : PointConfig S}
    (hu : u ∉ x.pts) :
    hardCoreCondIntensity β 0 u x = β := by
  rw [hardCoreCondIntensity_def]
  refine Set.indicator_of_mem ?_ _
  simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, Metric.mem_closedBall, dist_le_zero]
  rintro ⟨y, hy, rfl⟩; exact hu hy

/-- **Hard-core PPL-weight identity** (Lemma 1, repaired with training-support indicator): under
$0/0 = 0$ and for $\beta \ne 0$,
$V_\theta(u, X^T, X^V) = p(u) \mathbf{1}\{u \notin \bigcup_{y \in X^T} b(y, R)\}
\mathbb{P}(u \notin \bigcup_{x \in X^V} b(x, R) \mid X^T)$ $P$-a.s. -/
theorem pplWeight_hardCoreCondIntensity {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ≠ 0) (R : ℝ) (p : S → ℝ)
    {X_T X_V : Ω → PointConfig S} (hXT : Measurable X_T) (hXV : Measurable X_V) (u : S) :
    pplWeight P (hardCoreCondIntensity β R) p X_T X_V u =ᵐ[P]
      fun ω ↦
        (⋃ y ∈ (X_T ω).pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ p u) u *
          P[{ω' | u ∉ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R}.indicator (fun _ ↦ (1 : ℝ)) |
            trainSigma X_T] ω := by
  let indT : Ω → ℝ := fun ω ↦ (⋃ y ∈ (X_T ω).pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ 1) u
  let indV : Ω → ℝ := {ω' | u ∉ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R}.indicator fun _ ↦ 1
  have hQuot_eq :
      (fun ω' ↦ hardCoreCondIntensity β R u ((X_T ω').union (X_V ω')) /
        hardCoreCondIntensity β R u (X_T ω')) = indT * indV := by
    ext ω'
    simp only [Pi.mul_apply]
    rw [hardCoreCondIntensity_def, hardCoreCondIntensity_def, PointConfig.pts_union]
    by_cases hT : u ∈ ⋃ y ∈ (X_T ω').pts, Metric.closedBall y R
    · have hU : u ∈ ⋃ y ∈ (X_T ω').pts ∪ (X_V ω').pts, Metric.closedBall y R := by
        rcases Set.mem_iUnion₂.mp hT with ⟨y, hy, hyu⟩
        exact Set.mem_iUnion₂.mpr ⟨y, Or.inl hy, hyu⟩
      have hindT0 : indT ω' = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT) _
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hU),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT), zero_div, hindT0, zero_mul]
    · have hindT1 : indT ω' = 1 := Set.indicator_of_mem (Set.mem_compl hT) _
      rw [Set.indicator_of_mem (Set.mem_compl hT), hindT1, one_mul]
      by_cases hV : u ∈ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R
      · have hU : u ∈ ⋃ y ∈ (X_T ω').pts ∪ (X_V ω').pts, Metric.closedBall y R := by
          rcases Set.mem_iUnion₂.mp hV with ⟨x, hx, hxu⟩
          exact Set.mem_iUnion₂.mpr ⟨x, Or.inr hx, hxu⟩
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hU), zero_div]
        exact (Set.indicator_of_notMem (by simpa using hV) _).symm
      · have hU : u ∉ ⋃ y ∈ (X_T ω').pts ∪ (X_V ω').pts, Metric.closedBall y R := by
          simp only [Set.mem_iUnion, Set.mem_union, exists_prop] at hT hV ⊢
          rintro ⟨y, hy | hy, hyu⟩ <;> [exact hT ⟨y, hy, hyu⟩; exact hV ⟨y, hy, hyu⟩]
        rw [Set.indicator_of_mem (Set.mem_compl hU), div_self hβ]
        dsimp only [indV]
        rw [Set.indicator_of_mem (show ω' ∈ {ω' | u ∉ ⋃ x ∈ (X_V ω').pts,
          Metric.closedBall x R} from hV)]
  have hIndT_meas : Measurable fun x : PointConfig S ↦
      (⋃ y ∈ x.pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) u :=
    measurable_hardCoreCondIntensity (S := S) 1 R u
  have hIndV_fn : indV = fun ω' ↦ hardCoreCondIntensity 1 R u (X_V ω') := by
    ext ω'; dsimp only [indV]; rw [hardCoreCondIntensity_def]
    by_cases hV : u ∈ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R
    · rw [Set.indicator_of_notMem (by simpa using hV),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hV)]
    · rw [Set.indicator_of_mem (show ω' ∈ {ω' | u ∉ ⋃ x ∈ (X_V ω').pts,
        Metric.closedBall x R} from hV), Set.indicator_of_mem (Set.mem_compl hV)]
  have hIndV_meas : Measurable indV := by
    rw [hIndV_fn]; exact (measurable_hardCoreCondIntensity (S := S) 1 R u).comp hXV
  have hIndV_int : Integrable indV P := by
    rw [hIndV_fn]
    refine Integrable.of_bound ((measurable_hardCoreCondIntensity (S := S) 1 R u).comp hXV
      ).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [hardCoreCondIntensity_def, Real.norm_eq_abs]
    by_cases h : u ∈ ⋃ y ∈ (X_V ω).pts, Metric.closedBall y R
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), abs_zero]; exact zero_le_one
    · rw [Set.indicator_of_mem (Set.mem_compl h), abs_one]
  have hProd_int : Integrable (indT * indV) P := by
    refine Integrable.of_bound ((hIndT_meas.comp hXT).mul hIndV_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have h1 : |indT ω| ≤ 1 := by
      dsimp only [indT]
      by_cases h : u ∈ ⋃ y ∈ (X_T ω).pts, Metric.closedBall y R
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), abs_zero]; exact zero_le_one
      · rw [Set.indicator_of_mem (Set.mem_compl h), abs_one]
    have h2 : |indV ω| ≤ 1 := by
      rw [hIndV_fn]; change |hardCoreCondIntensity 1 R u (X_V ω)| ≤ 1
      rw [hardCoreCondIntensity_def]
      by_cases h : u ∈ ⋃ y ∈ (X_V ω).pts, Metric.closedBall y R
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), abs_zero]; exact zero_le_one
      · rw [Set.indicator_of_mem (Set.mem_compl h), abs_one]
    simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (stronglyMeasurable_trainSigma_comp X_T hIndT_meas) hProd_int hIndV_int
  filter_upwards [hpull] with ω hω
  rw [pplWeight_def, hQuot_eq, hω, Pi.mul_apply, ← mul_assoc]
  congr 1
  by_cases hT : u ∈ ⋃ y ∈ (X_T ω).pts, Metric.closedBall y R
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT), mul_zero]
  · rw [Set.indicator_of_mem (Set.mem_compl hT), Set.indicator_of_mem (Set.mem_compl hT), mul_one]

/-- Equivalent intersection-form conditional probability in `pplWeight_hardCoreCondIntensity`
(matching both expressions in Lemma 1, `\label{lemma:HardCore}`). -/
theorem pplWeight_hardCoreCondIntensity_forall {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ≠ 0) (R : ℝ) (p : S → ℝ)
    {X_T X_V : Ω → PointConfig S} (hXT : Measurable X_T) (hXV : Measurable X_V) (u : S) :
    pplWeight P (hardCoreCondIntensity β R) p X_T X_V u =ᵐ[P]
      fun ω ↦
        (⋃ y ∈ (X_T ω).pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ p u) u *
          P[{ω' | ∀ x ∈ (X_V ω').pts, u ∉ Metric.closedBall x R}.indicator (fun _ ↦ (1 : ℝ)) |
            trainSigma X_T] ω := by
  have heq : {ω' | u ∉ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R} =
      {ω' | ∀ x ∈ (X_V ω').pts, u ∉ Metric.closedBall x R} := by ext ω'; simp
  simpa only [heq] using pplWeight_hardCoreCondIntensity P hβ R p hXT hXV u

/-- On the training-safe event $u \notin \bigcup_{y \in X^T} b(y, R)$, the hard-core PPL-weight
simplifies to $p(u)\mathbb{P}(u \notin \bigcup_{x \in X^V} b(x, R) \mid X^T)$ (Lemma 1). -/
theorem pplWeight_hardCoreCondIntensity_of_notMem {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ≠ 0) (R : ℝ) (p : S → ℝ)
    {X_T X_V : Ω → PointConfig S} (hXT : Measurable X_T) (hXV : Measurable X_V) (u : S)
    (huT : ∀ᵐ ω ∂P, u ∉ ⋃ y ∈ (X_T ω).pts, Metric.closedBall y R) :
    pplWeight P (hardCoreCondIntensity β R) p X_T X_V u =ᵐ[P]
      fun ω ↦ p u *
        P[{ω' | u ∉ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R}.indicator (fun _ ↦ (1 : ℝ)) |
          trainSigma X_T] ω := by
  filter_upwards [pplWeight_hardCoreCondIntensity P hβ R p hXT hXV u, huT] with ω h1 h2
  rwa [Set.indicator_of_mem (Set.mem_compl h2)] at h1

/-- **Upper bound on hard-core PPL-weight** (`main.tex:979`): for $p(u) \ge 0$,
$V_\theta(u, X^T, X^V) \le p(u)$ $P$-a.s. -/
theorem pplWeight_hardCoreCondIntensity_le {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ≠ 0) (R : ℝ) {p : S → ℝ}
    {X_T X_V : Ω → PointConfig S} (hXT : Measurable X_T) (hXV : Measurable X_V) (u : S)
    (hp : 0 ≤ p u) :
    ∀ᵐ ω ∂P, pplWeight P (hardCoreCondIntensity β R) p X_T X_V u ω ≤ p u := by
  let indV : Ω → ℝ := {ω'' | u ∉ ⋃ x ∈ (X_V ω'').pts, Metric.closedBall x R}.indicator fun _ ↦ 1
  have hIndV_fn : indV = fun ω' ↦ hardCoreCondIntensity 1 R u (X_V ω') := by
    ext ω'; dsimp only [indV]; rw [hardCoreCondIntensity_def]
    by_cases hV : u ∈ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R
    · rw [Set.indicator_of_notMem (by simpa using hV),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hV)]
    · rw [Set.indicator_of_mem (show ω' ∈ {ω'' | u ∉ ⋃ x ∈ (X_V ω'').pts,
        Metric.closedBall x R} from hV), Set.indicator_of_mem (Set.mem_compl hV)]
  have hint : Integrable indV P := by
    rw [hIndV_fn]
    refine Integrable.of_bound ((measurable_hardCoreCondIntensity (S := S) 1 R u).comp hXV
      ).aestronglyMeasurable 1 (Eventually.of_forall fun ω' ↦ ?_)
    rw [hardCoreCondIntensity_def, Real.norm_eq_abs]
    by_cases h : u ∈ ⋃ y ∈ (X_V ω').pts, Metric.closedBall y R
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), abs_zero]; exact zero_le_one
    · rw [Set.indicator_of_mem (Set.mem_compl h), abs_one]
  have hcond := condExp_mono (m := trainSigma X_T) hint (integrable_const (1 : ℝ))
    (Eventually.of_forall fun ω' ↦ by
      dsimp only [indV]
      by_cases h : u ∈ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R
      · rw [Set.indicator_of_notMem (by simpa using h)]; exact zero_le_one
      · rw [Set.indicator_of_mem (show ω' ∈ {ω'' | u ∉ ⋃ x ∈ (X_V ω'').pts,
          Metric.closedBall x R} from h)])
  rw [condExp_const (trainSigma_le hXT) (1 : ℝ)] at hcond
  filter_upwards [pplWeight_hardCoreCondIntensity P hβ R p hXT hXV u, hcond] with ω hw hc
  rw [hw]
  have hind : (⋃ y ∈ (X_T ω).pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ p u) u ≤ p u := by
    by_cases h : u ∈ ⋃ y ∈ (X_T ω).pts, Metric.closedBall y R
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]; exact hp
    · rw [Set.indicator_of_mem (Set.mem_compl h)]
  calc _ ≤ (⋃ y ∈ (X_T ω).pts, Metric.closedBall y R)ᶜ.indicator (fun _ ↦ p u) u * 1 :=
        mul_le_mul_of_nonneg_left hc (Set.indicator_apply_nonneg fun _ ↦ hp)
    _ ≤ p u := by rwa [mul_one]

/-- **Hard-core PPL compensator identity**: even unconditionally without restricting away from
$\bigcup_{y \in X^T} b(y, R)$, `pplCompensator` equals
$p(u) \lambda(u \mid X^T) \mathbb{P}(u \notin \bigcup_{x \in X^V} b(x, R) \mid X^T)$ almost
surely. -/
theorem pplCompensator_hardCoreCondIntensity {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ≠ 0) (R : ℝ) (p : S → ℝ)
    {X_T X_V : Ω → PointConfig S} (hXT : Measurable X_T) (hXV : Measurable X_V) (u : S) :
    pplCompensator P (hardCoreCondIntensity β R) p X_T X_V u =ᵐ[P]
      fun ω ↦ hardCoreCondIntensity β R u (X_T ω) * (p u *
        P[{ω' | u ∉ ⋃ x ∈ (X_V ω').pts, Metric.closedBall x R}.indicator (fun _ ↦ (1 : ℝ)) |
          trainSigma X_T] ω) := by
  filter_upwards [pplWeight_hardCoreCondIntensity P hβ R p hXT hXV u] with ω hω
  rw [pplCompensator_def, hω, hardCoreCondIntensity_def]
  by_cases hT : u ∈ ⋃ y ∈ (X_T ω).pts, Metric.closedBall y R
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT), zero_mul, mul_zero, zero_mul]
  · rw [Set.indicator_of_mem (Set.mem_compl hT), Set.indicator_of_mem (Set.mem_compl hT)]; ring

/-- **$R$-close neighbour count** $D_R(u; \mathbf{x}) = \#((\mathbf{x} \setminus \{u\}) \cap
b(u, R))$ (`\eqref{eq:DR}`). -/
def straussNeighborCount (R : ℝ) (u : S) (x : PointConfig S) : ℕ :=
  ((x.pts \ {u}) ∩ Metric.closedBall u R).ncard

/-- Defining equation for `straussNeighborCount`. -/
theorem straussNeighborCount_def (R : ℝ) (u : S) (x : PointConfig S) :
    straussNeighborCount R u x = ((x.pts \ {u}) ∩ Metric.closedBall u R).ncard := (rfl)

/-- Measurability of `x ↦ straussNeighborCount R u x` on `PointConfig S`. -/
theorem measurable_straussNeighborCount [MeasurableSpace S] [BorelSpace S] (R : ℝ) (u : S) :
    Measurable fun x : PointConfig S ↦ straussNeighborCount R u x := by
  have heq : (fun x : PointConfig S ↦ straussNeighborCount R u x) =
      fun x : PointConfig S ↦ (x.pts ∩ (Metric.closedBall u R \ {u})).ncard := by
    ext x; rw [straussNeighborCount_def]; congr 1; ext v
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
  rw [heq]
  exact measurable_ncard_inter_of_isBounded (Metric.isBounded_closedBall.subset Set.sdiff_subset)
    (measurableSet_closedBall.diff (measurableSet_singleton u))

/-- Monotonicity of `straussNeighborCount` under configuration inclusion. -/
theorem straussNeighborCount_mono {R : ℝ} {u : S} {x y : PointConfig S} (hxy : x.pts ⊆ y.pts) :
    straussNeighborCount R u x ≤ straussNeighborCount R u y := by
  refine Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.sdiff_subset_sdiff_left hxy)) ?_
  exact (y.finite_inter Metric.isBounded_closedBall).subset
    (Set.inter_subset_inter_left _ sdiff_subset)

/-- Additivity of `straussNeighborCount` across disjoint configurations. -/
theorem straussNeighborCount_union_disjoint (R : ℝ) (u : S) {x y : PointConfig S}
    (hd : Disjoint x.pts y.pts) :
    straussNeighborCount R u (x.union y) =
      straussNeighborCount R u x + straussNeighborCount R u y := by
  rw [straussNeighborCount_def, straussNeighborCount_def, straussNeighborCount_def]
  have hunion : ((x.union y).pts \ {u}) ∩ Metric.closedBall u R =
      ((x.pts \ {u}) ∩ Metric.closedBall u R) ∪ ((y.pts \ {u}) ∩ Metric.closedBall u R) := by
    ext v; simp only [PointConfig.pts_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]; tauto
  have hdisj : Disjoint ((x.pts \ {u}) ∩ Metric.closedBall u R)
      ((y.pts \ {u}) ∩ Metric.closedBall u R) := by
    rw [Set.disjoint_left]; rintro v ⟨⟨hvx, _⟩, _⟩ ⟨⟨hvy, _⟩, _⟩; exact hd.le_bot ⟨hvx, hvy⟩
  rw [hunion]
  refine Set.ncard_union_eq hdisj ?_ ?_
  · exact (x.finite_inter Metric.isBounded_closedBall).subset
      (Set.inter_subset_inter_left _ sdiff_subset)
  · exact (y.finite_inter Metric.isBounded_closedBall).subset
      (Set.inter_subset_inter_left _ sdiff_subset)

/-- Window-sum representation of `straussNeighborCount` matching `\eqref{eq:DR}`. -/
theorem straussNeighborCount_cast_eq_sum (R : ℝ) (u : S) (x : PointConfig S) :
    (straussNeighborCount R u x : ℝ) =
      configWindowSum (Metric.closedBall u R \ {u}) x (fun _ ↦ 1) := by
  classical
  have hsub : x.pts ∩ (Metric.closedBall u R \ {u}) = (x.pts \ {u}) ∩ Metric.closedBall u R := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [configWindowSum_eq_sum_windowFinset (Metric.isBounded_closedBall.subset Set.sdiff_subset),
    Finset.sum_const, nsmul_eq_mul, mul_one, PointConfig.windowFinset_def,
    ← Set.ncard_eq_toFinset_card _ ((x.finite_inter Metric.isBounded_closedBall).subset
      (Set.inter_subset_inter_right _ Set.sdiff_subset)), hsub, straussNeighborCount_def]

/-- **Strauss conditional intensity** (Section 4.1.3, `\eqref{eq:DR}`):
$\lambda(u \mid \mathbf{x}) = \beta \gamma^{D_R(u; \mathbf{x})}$. -/
def straussCondIntensity (β R γ : ℝ) (u : S) (x : PointConfig S) : ℝ :=
  β * γ ^ straussNeighborCount R u x

/-- Defining equation for `straussCondIntensity`. -/
theorem straussCondIntensity_def (β R γ : ℝ) (u : S) (x : PointConfig S) :
    straussCondIntensity β R γ u x = β * γ ^ straussNeighborCount R u x := (rfl)

/-- For $\gamma = 1$, `straussCondIntensity` reduces to the homogeneous Poisson rate $\beta$. -/
@[simp, grind =]
theorem straussCondIntensity_one (β R : ℝ) (u : S) (x : PointConfig S) :
    straussCondIntensity β R 1 u x = β := by
  simp [straussCondIntensity_def]

/-- For $\gamma = 0$ and $u \notin \mathbf{x}$, `straussCondIntensity` coincides with
`hardCoreCondIntensity`. -/
theorem straussCondIntensity_zero_of_notMem (β R : ℝ) {u : S} {x : PointConfig S}
    (hu : u ∉ x.pts) :
    straussCondIntensity β R 0 u x = hardCoreCondIntensity β R u x := by
  rw [straussCondIntensity_def, hardCoreCondIntensity_def]
  have hiff : straussNeighborCount R u x = 0 ↔ u ∉ ⋃ y ∈ x.pts, Metric.closedBall y R := by
    rw [mem_iUnion_closedBall_iff_ncard_ne_zero, not_not, straussNeighborCount_def]
    have hset : (x.pts \ {u}) ∩ Metric.closedBall u R = x.pts ∩ Metric.closedBall u R := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hv, _⟩, hvb⟩ ↦ ⟨hv, hvb⟩,
        fun ⟨hv, hvb⟩ ↦ ⟨⟨hv, fun hvu ↦ hu (hvu ▸ hv)⟩, hvb⟩⟩
    rw [hset]
  by_cases h0 : straussNeighborCount R u x = 0
  · rw [h0, pow_zero, mul_one, Set.indicator_of_mem (Set.mem_compl (hiff.mp h0))]
  · have hmem : u ∈ ⋃ y ∈ x.pts, Metric.closedBall y R := by
      by_contra hnot; exact h0 (hiff.mpr hnot)
    rw [zero_pow h0, mul_zero, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]

/-- **Strauss repulsiveness** (Lemma 2, part 1): for $\beta \ge 0$ and $\gamma \in [0, 1]$,
`straussCondIntensity β R γ` is repulsive. -/
theorem isRepulsiveModel_straussCondIntensity {β : ℝ} (hβ : 0 ≤ β) (R : ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsRepulsiveModel (straussCondIntensity (S := S) β R γ) := by
  rw [isRepulsiveModel_iff]
  intro u x y hxy
  rw [straussCondIntensity_def, straussCondIntensity_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hγ0 hγ1 (straussNeighborCount_mono hxy)) hβ

/-- Local stability bound $\lambda(u \mid \mathbf{x}) \le \beta$ for Strauss models with
$\beta \ge 0$ and $\gamma \in [0, 1]$. -/
theorem straussCondIntensity_le {β : ℝ} (hβ : 0 ≤ β) (R : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : S) (x : PointConfig S) :
    straussCondIntensity β R γ u x ≤ β := by
  rw [straussCondIntensity_def]
  exact mul_le_of_le_one_right hβ (pow_le_one₀ hγ0 hγ1)

/-- **Strauss PPL-weight identity** (Lemma 2, part 2): for $\beta \ne 0$, $\gamma \ne 0$, and
disjoint splits $(X^T, X^V)$,
$V_\theta(u, X^T, X^V) = p(u)\mathbb{E}[\gamma^{D_R(u; X^V)} \mid X^T]$. -/
theorem pplWeight_straussCondIntensity {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) {β : ℝ} (hβ : β ≠ 0) (R : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (p : S → ℝ)
    (X_T X_V : Ω → PointConfig S) (hDisj : ∀ ω, Disjoint (X_T ω).pts (X_V ω).pts) (u : S) :
    pplWeight P (straussCondIntensity β R γ) p X_T X_V u =
      fun ω ↦ p u * P[fun ω' ↦ γ ^ straussNeighborCount R u (X_V ω') | trainSigma X_T] ω := by
  ext ω
  rw [pplWeight_def]
  have hfun :
      (fun ω' ↦ straussCondIntensity β R γ u ((X_T ω').union (X_V ω')) /
        straussCondIntensity β R γ u (X_T ω')) =
      fun ω' ↦ γ ^ straussNeighborCount R u (X_V ω') := by
    ext ω'
    rw [straussCondIntensity_def, straussCondIntensity_def,
      straussNeighborCount_union_disjoint R u (hDisj ω'), pow_add, mul_div_mul_left _ _ hβ,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hγ)]
  rw [hfun]

/-- **Strauss PPL-weight identity at $\gamma = 0$** (Lemma 2 boundary case): under $0 / 0 = 0$,
when $\gamma = 0$ and $(X^T, X^V)$ are disjoint, the Strauss PPL-weight equals
$\mathbf{1}\{D_R(u; X^T) = 0\} \, p(u) \, \mathbb{E}[0^{D_R(u; X^V)} \mid X^T]$ $P$-almost
surely (picking up the training-support indicator $\mathbf{1}\{D_R(u; X^T) = 0\}$ just as in
Lemma 1). -/
theorem pplWeight_straussCondIntensity_zero {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ≠ 0) (R : ℝ)
    (p : S → ℝ) {X_T X_V : Ω → PointConfig S} (hXT : Measurable X_T) (hXV : Measurable X_V)
    (hDisj : ∀ ω, Disjoint (X_T ω).pts (X_V ω).pts) (u : S) :
    pplWeight P (straussCondIntensity β R 0) p X_T X_V u =ᵐ[P]
      fun ω ↦ ({d : ℕ | d = 0}.indicator (fun _ ↦ p u) (straussNeighborCount R u (X_T ω))) *
        P[fun ω' ↦ (0 : ℝ) ^ straussNeighborCount R u (X_V ω') | trainSigma X_T] ω := by
  let indT : PointConfig S → ℝ :=
    fun x ↦ {d : ℕ | d = 0}.indicator (fun _ ↦ (1 : ℝ)) (straussNeighborCount R u x)
  let indV : Ω → ℝ := fun ω' ↦ (0 : ℝ) ^ straussNeighborCount R u (X_V ω')
  have hQuot : (fun ω' ↦ straussCondIntensity β R 0 u ((X_T ω').union (X_V ω')) /
      straussCondIntensity β R 0 u (X_T ω')) = (fun ω' ↦ indT (X_T ω')) * indV := by
    ext ω'; rw [Pi.mul_apply, straussCondIntensity_def, straussCondIntensity_def,
      straussNeighborCount_union_disjoint R u (hDisj ω')]
    by_cases hT : straussNeighborCount R u (X_T ω') = 0
    · rw [hT, zero_add, pow_zero, mul_one, mul_div_cancel_left₀ _ hβ]
      simp [indT, indV, hT]
    · rw [zero_pow hT, mul_zero, div_zero]
      simp [indT, hT]
  have hIndT_meas : Measurable indT :=
    (measurable_const.indicator (measurableSet_singleton 0)).comp
      (measurable_straussNeighborCount R u)
  have hIndV_meas : Measurable indV :=
    measurable_const.pow ((measurable_straussNeighborCount R u).comp hXV)
  have hIndV_int : Integrable indV P := Integrable.of_bound hIndV_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun ω' ↦ by
      dsimp only [indV]; rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg le_rfl _)]
      exact pow_le_one₀ le_rfl zero_le_one)
  have hProd_int : Integrable ((fun ω' ↦ indT (X_T ω')) * indV) P :=
    Integrable.of_bound ((hIndT_meas.comp hXT).mul hIndV_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω' ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        have h1 : |indT (X_T ω')| ≤ 1 := by
          dsimp only [indT]
          by_cases h : straussNeighborCount R u (X_T ω') = 0 <;> simp [h]
        have h2 : |indV ω'| ≤ 1 := by
          dsimp only [indV]; rw [abs_of_nonneg (pow_nonneg le_rfl _)]
          exact pow_le_one₀ le_rfl zero_le_one
        simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (stronglyMeasurable_trainSigma_comp X_T hIndT_meas) hProd_int hIndV_int
  filter_upwards [hpull] with ω hω
  rw [pplWeight_def, hQuot, hω, Pi.mul_apply, ← mul_assoc]
  congr 1
  by_cases hT : straussNeighborCount R u (X_T ω) = 0 <;> simp [indT, hT]

/-- **Upper bound on Strauss PPL-weight** (`main.tex:1014-1016`): for $\beta \ne 0$,
$0 \le \gamma \le 1$, disjoint splits $(X^T, X^V)$, and $p(u) \ge 0$, $V_\theta(u, X^T, X^V) \le
p(u)$ $P$-a.s. -/
theorem pplWeight_straussCondIntensity_le {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ≠ 0) (R : ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {p : S → ℝ} (X_T X_V : Ω → PointConfig S)
    (hXT : Measurable X_T) (hXV : Measurable X_V)
    (hDisj : ∀ ω, Disjoint (X_T ω).pts (X_V ω).pts) (u : S) (hp : 0 ≤ p u) :
    ∀ᵐ ω ∂P, pplWeight P (straussCondIntensity β R γ) p X_T X_V u ω ≤ p u := by
  have hint : Integrable (fun ω' ↦ γ ^ straussNeighborCount R u (X_V ω')) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω' ↦ ?_)
    · exact (measurable_const.pow ((measurable_straussNeighborCount R u).comp hXV)
        ).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 _)]; exact pow_le_one₀ hγ0 hγ1
  have hcond := condExp_mono (m := trainSigma X_T) hint (integrable_const (1 : ℝ))
    (Eventually.of_forall fun _ ↦ pow_le_one₀ hγ0 hγ1)
  rw [condExp_const (trainSigma_le hXT) (1 : ℝ)] at hcond
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · filter_upwards [pplWeight_straussCondIntensity_zero P hβ R p hXT hXV hDisj u, hcond]
      with ω hw hc
    rw [hw]
    have hind : {d : ℕ | d = 0}.indicator (fun _ ↦ p u) (straussNeighborCount R u (X_T ω)) ≤
        p u := by
      by_cases h0 : straussNeighborCount R u (X_T ω) = 0
      · simp [h0]
      · simp [h0, hp]
    calc _ ≤ {d : ℕ | d = 0}.indicator (fun _ ↦ p u) (straussNeighborCount R u (X_T ω)) * 1 :=
          mul_le_mul_of_nonneg_left hc (Set.indicator_apply_nonneg fun _ ↦ hp)
      _ ≤ p u := by rwa [mul_one]
  · filter_upwards [hcond] with ω hω
    rw [pplWeight_straussCondIntensity P hβ R hγ_pos.ne' p X_T X_V hDisj u]
    calc p u * P[fun ω' ↦ γ ^ straussNeighborCount R u (X_V ω') | trainSigma X_T] ω
        ≤ p u * 1 := mul_le_mul_of_nonneg_left hω hp
      _ = p u := mul_one _

end HardCoreAndStrauss

/-! ### 3. Section 4.2 PPL-weight bounds and estimators (`e:WeightEst`) -/

section WeightBoundsAndEstimation

section TwoSidedBounds

variable {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] [MeasurableSpace S]

/-- **Section 4.2 two-sided local-stability bounds on PPL-weights**: for any locally stable model
with bound `φ(u)`, $p(u) \ge 0$, and $X = X^T \cup X^V$,
$\frac{p(u)\mathbb{E}[\lambda(u \mid X) \mid X^T]}{\phi(u)} \le V_\theta(u, X^T, X^V) \le
\frac{p(u)\phi(u)}{\lambda(u \mid X^T)}$ $P$-almost surely (when $\lambda(u \mid X^T) > 0$). -/
theorem pplWeight_between_of_isLocallyStableModel (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure S} {lam : S → PointConfig S → ℝ} {φ : S → ℝ}
    (hStab : IsLocallyStableModel μ lam φ) {p : S → ℝ}
    {X_T : Ω → PointConfig S} (hXT : Measurable X_T) (X_V : Ω → PointConfig S) {u : S}
    (hp : 0 ≤ p u)
    (hlamT : Measurable fun x : PointConfig S ↦ lam u x)
    (hpos : ∀ ω, 0 < lam u (X_T ω))
    (hnonnegFull : ∀ ω, 0 ≤ lam u ((X_T ω).union (X_V ω)))
    (hFullInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω))) P)
    (hQuotInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) P) :
    ∀ᵐ ω ∂P,
      p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω / φ u ≤
        pplWeight P lam p X_T X_V u ω ∧
      pplWeight P lam p X_T X_V u ω ≤ p u * φ u / lam u (X_T ω) := by
  have hcomp := pplCompensator_ae_eq_condExp P lam p X_T X_V u hlamT hQuotInt hFullInt
    (fun ω h0 ↦ absurd h0 (hpos ω).ne')
  have hbound := condExp_le_of_isLocallyStableModel P hStab hXT X_V hp hFullInt
  have hlamT_le : ∀ ω, lam u (X_T ω) ≤ φ u :=
    fun ω ↦ (isLocallyStableModel_iff.mp hStab).2 u (X_T ω)
  have hCE_nonneg : ∀ᵐ ω ∂P, 0 ≤ P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω :=
    condExp_nonneg (Eventually.of_forall hnonnegFull)
  filter_upwards [hcomp, hbound, hCE_nonneg] with ω h1 h2 h3
  rw [pplCompensator_def] at h1
  have hV_eq : pplWeight P lam p X_T X_V u ω =
      (p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω) /
        lam u (X_T ω) :=
    (eq_div_iff (hpos ω).ne').mpr h1
  rw [hV_eq]
  exact ⟨div_le_div_of_nonneg_left (mul_nonneg hp h3) (hpos ω) (hlamT_le ω),
    div_le_div_of_nonneg_right h2 (hpos ω).le⟩

/-- Attractive refinement of the Section 4.2 lower bound: when `lam` is attractive with
`φ(u) > 0` and $p(u) \ge 0$, `p(u) * lam(u | X^T) / φ(u)` bounds
`p(u) * E[lam(u | X^T ∪ X^V) | X^T] / φ(u)` from below $P$-almost surely. -/
theorem le_locallyStableLower_of_isAttractiveModel (P : Measure Ω) [IsProbabilityMeasure P]
    {lam : S → PointConfig S → ℝ} (hAttr : IsAttractiveModel lam)
    (φ p : S → ℝ) {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) {u : S} (hp : 0 ≤ p u) (hφ : 0 < φ u)
    (hlamT : Measurable fun x : PointConfig S ↦ lam u x)
    (hTInt : Integrable (fun ω ↦ lam u (X_T ω)) P)
    (hFullInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω))) P) :
    ∀ᵐ ω ∂P,
      p u * lam u (X_T ω) / φ u ≤
        p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω / φ u := by
  have hle : (fun ω ↦ lam u (X_T ω)) ≤ᵐ[P] fun ω ↦ lam u ((X_T ω).union (X_V ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    exact isAttractiveModel_iff.mp hAttr u
      (by rw [PointConfig.pts_union]; exact Set.subset_union_left)
  have hmono := condExp_mono (m := trainSigma X_T) hTInt hFullInt hle
  have hself : P[fun ω ↦ lam u (X_T ω) | trainSigma X_T] =ᵐ[P] fun ω ↦ lam u (X_T ω) :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (trainSigma_le hXT)
      (stronglyMeasurable_trainSigma_comp X_T hlamT) hTInt)
  filter_upwards [hmono, hself] with ω h1 h2
  rw [h2] at h1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp) hφ.le

end TwoSidedBounds

section WeightEstimators

/-- **Ratio weight approximation** (Section 4.2, `main.tex:1137`):
$\widehat{V}_\theta(u) = p(u) / (1 - p(u))$. -/
def pplWeightRatioEst {S : Type*} (p : S → ℝ) (u : S) : ℝ :=
  p u / (1 - p u)

/-- Defining equation for `pplWeightRatioEst`. -/
theorem pplWeightRatioEst_def {S : Type*} (p : S → ℝ) (u : S) :
    pplWeightRatioEst p u = p u / (1 - p u) := (rfl)

/-- For $0 < p(u) < 1$, `p u < pplWeightRatioEst p u`. -/
theorem lt_pplWeightRatioEst {S : Type*} {p : S → ℝ} {u : S} (hp0 : 0 < p u) (hp1 : p u < 1) :
    p u < pplWeightRatioEst p u := by
  rw [pplWeightRatioEst_def, lt_div_iff₀ (sub_pos.mpr hp1)]; nlinarith

variable {S : Type*} [Bornology S]

/-- **Midpoint weight estimator** (Section 4.2, `main.tex:1127`):
$\widehat{V}_\theta(u) = \frac{1}{2} p(u)
(\lambda_\theta(u \mid X^T)/\phi_\theta(u) + \phi_\theta(u)/\lambda_\theta(u \mid X^T))$. -/
def pplWeightMidpointEst (lam : S → PointConfig S → ℝ) (φ p : S → ℝ)
    (u : S) (x : PointConfig S) : ℝ :=
  p u * (lam u x / φ u + φ u / lam u x) / 2

/-- Defining equation for `pplWeightMidpointEst`. -/
theorem pplWeightMidpointEst_def (lam : S → PointConfig S → ℝ) (φ p : S → ℝ)
    (u : S) (x : PointConfig S) :
    pplWeightMidpointEst lam φ p u x = p u * (lam u x / φ u + φ u / lam u x) / 2 := (rfl)

/-- When $\lambda(u \mid \mathbf{x}) = \phi(u) \ne 0$, `pplWeightMidpointEst` equals $p(u)$. -/
theorem pplWeightMidpointEst_eq_of_eq (lam : S → PointConfig S → ℝ) (φ p : S → ℝ)
    {u : S} {x : PointConfig S} (heq : lam u x = φ u) (hφ : φ u ≠ 0) :
    pplWeightMidpointEst lam φ p u x = p u := by
  rw [pplWeightMidpointEst_def, heq, div_self hφ]; ring

/-- **Pointwise thinning-sample PPL-weight estimator** (Section 4.2, `main.tex:1149`):
$\widetilde{V}_\theta(u; \mathbf{x}) =
\frac{p(u)}{k'} \sum_{i=1}^{k'} \frac{\lambda_\theta(u \mid \mathbf{x})}
{\lambda_\theta(u \mid \mathbf{z}_i^T)}$. -/
def pplWeightSampleEst (lam : S → PointConfig S → ℝ) (p : S → ℝ) {k' : ℕ}
    (zT : Fin k' → PointConfig S) (u : S) (x : PointConfig S) : ℝ :=
  (p u / (k' : ℝ)) * ∑ i : Fin k', lam u x / lam u (zT i)

/-- Defining equation for `pplWeightSampleEst`. -/
theorem pplWeightSampleEst_def (lam : S → PointConfig S → ℝ) (p : S → ℝ) {k' : ℕ}
    (zT : Fin k' → PointConfig S) (u : S) (x : PointConfig S) :
    pplWeightSampleEst lam p zT u x =
      (p u / (k' : ℝ)) * ∑ i : Fin k', lam u x / lam u (zT i) := (rfl)

/-- **Spatial average PPL-weight estimator** (Section 4.2, `\eqref{e:WeightEst}`):
$\widehat{V}_\theta = \frac{1}{|A|} \int_A \widetilde{V}_\theta(v; \mathbf{x}) \, \mathrm{d}\mu(v)$.
-/
def pplWeightSpatialAvgEst [MeasurableSpace S] (μ : Measure S) (A : Set S)
    (lam : S → PointConfig S → ℝ) (p : S → ℝ) {k' : ℕ} (zT : Fin k' → PointConfig S)
    (x : PointConfig S) : ℝ :=
  (μ.real A)⁻¹ * ∫ v in A, pplWeightSampleEst lam p zT v x ∂μ

/-- Defining equation for `pplWeightSpatialAvgEst`. -/
theorem pplWeightSpatialAvgEst_def [MeasurableSpace S] (μ : Measure S) (A : Set S)
    (lam : S → PointConfig S → ℝ) (p : S → ℝ) {k' : ℕ} (zT : Fin k' → PointConfig S)
    (x : PointConfig S) :
    pplWeightSpatialAvgEst μ A lam p zT x =
      (μ.real A)⁻¹ * ∫ v in A, pplWeightSampleEst lam p zT v x ∂μ := (rfl)

/-- **Gibbs rewrite of `pplWeightSampleEst`** (Section 4.2, `main.tex:1150, 1177`): for $k' \ge 1$,
$\widetilde{V}_\theta(u; \mathbf{x}) =
\frac{p(u)}{k'} \sum_{i=1}^{k'} \mathrm{e}^{\Phi_2(u, \mathbf{x}; \theta) -
\Phi_2(u, \mathbf{z}_i^T; \theta)}$, which is strictly positive whenever $p(u) > 0$. -/
theorem pplWeightSampleEst_gibbs {Θ : Type*} (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (p : S → ℝ) {k' : ℕ} (hk' : 0 < k')
    (zT : Fin k' → PointConfig S) (u : S) (x : PointConfig S) :
    pplWeightSampleEst (gibbsCondIntensity Φ₁ Φ₂ θ) p zT u x =
      (p u / (k' : ℝ)) * ∑ i : Fin k', Real.exp (Φ₂ u x θ - Φ₂ u (zT i) θ) ∧
      (0 < p u → 0 < pplWeightSampleEst (gibbsCondIntensity Φ₁ Φ₂ θ) p zT u x) := by
  have heq : pplWeightSampleEst (gibbsCondIntensity Φ₁ Φ₂ θ) p zT u x =
      (p u / (k' : ℝ)) * ∑ i : Fin k', Real.exp (Φ₂ u x θ - Φ₂ u (zT i) θ) := by
    rw [pplWeightSampleEst_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gibbsCondIntensity_def, gibbsCondIntensity_def, ← Real.exp_sub]; congr 1; ring
  refine ⟨heq, fun hpu ↦ ?_⟩
  rw [heq]; refine mul_pos (div_pos hpu (Nat.cast_pos.mpr hk')) ?_
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hk'⟩, Finset.mem_univ _⟩

/-- **Linear-interaction Gibbs rewrite of `pplWeightSampleEst`** (Section 4.2, `main.tex:1185`):
for $k' \ge 1$, when $\Phi_2$ is disjointly additive and $z_i^T \subseteq \mathbf{x}$,
$\widetilde{V}_\theta(u; \mathbf{x}) =
\frac{p(u)}{k'} \sum_{i=1}^{k'} \mathrm{e}^{\Phi_2(u, \mathbf{x} \setminus \mathbf{z}_i^T;
\theta)}$, which is strictly positive whenever $p(u) > 0$. -/
theorem pplWeightSampleEst_gibbs_linear {Θ : Type*} (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (p : S → ℝ) {k' : ℕ} (hk' : 0 < k')
    (zT : Fin k' → PointConfig S) (u : S) (x : PointConfig S)
    (hsub : ∀ i, (zT i).pts ⊆ x.pts)
    (hAdd : ∀ ⦃a b : PointConfig S⦄, Disjoint a.pts b.pts →
      Φ₂ u (a.union b) θ = Φ₂ u a θ + Φ₂ u b θ) :
    pplWeightSampleEst (gibbsCondIntensity Φ₁ Φ₂ θ) p zT u x =
      (p u / (k' : ℝ)) * ∑ i : Fin k', Real.exp (Φ₂ u (x.eraseSet (zT i).pts) θ) ∧
      (0 < p u → 0 < pplWeightSampleEst (gibbsCondIntensity Φ₁ Φ₂ θ) p zT u x) := by
  obtain ⟨hgibbs, hpos⟩ := pplWeightSampleEst_gibbs Φ₁ Φ₂ θ p hk' zT u x
  refine ⟨hgibbs.trans ?_, hpos⟩
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : Disjoint (zT i).pts (x.eraseSet (zT i).pts).pts := by
    rw [PointConfig.pts_eraseSet]; exact disjoint_sdiff_self_right
  have hu : (zT i).union (x.eraseSet (zT i).pts) = x := by
    apply PointConfig.ext; rw [PointConfig.pts_union, PointConfig.pts_eraseSet]
    exact Set.union_sdiff_cancel (hsub i)
  have heq : Φ₂ u x θ = Φ₂ u (zT i) θ + Φ₂ u (x.eraseSet (zT i).pts) θ := by
    simpa [hu] using hAdd hd
  rw [heq, add_sub_cancel_left]

end WeightEstimators

section BermanTurnerImplementation

variable {S : Type*} [Bornology S]

/-- **Berman–Turner quadrature approximation of prediction error** (Appendix B,
`main.tex:3646-3656`): given quadrature nodes `quad : Finset S` with weights `q : S → ℝ`,
validation configuration `xV`, training configuration `xT`, window `A`, conditional intensity
`lam`, weight estimate `Vhat`, and function `f : ℝ → ℝ` defining
$h(u; \mathbf{x}^T) = f(\widehat{V}(u) \lambda(u \mid \mathbf{x}^T))$,
$\sum_{x \in \mathbf{x}^V \cap A} f(\widehat{V}(x)\lambda(x \mid \mathbf{x}^T)) -
\sum_{v \in \mathbf{v}} q_v f(\widehat{V}(v)\lambda(v \mid \mathbf{x}^T))
\widehat{V}(v)\lambda(v \mid \mathbf{x}^T)$. -/
def bermanTurnerPredError (quad : Finset S) (q Vhat : S → ℝ) (lam : S → PointConfig S → ℝ)
    (f : ℝ → ℝ) (A : Set S) (xV xT : PointConfig S) : ℝ :=
  configWindowSum A xV (fun x ↦ f (Vhat x * lam x xT)) -
    ∑ v ∈ quad, q v * f (Vhat v * lam v xT) * (Vhat v * lam v xT)

/-- Defining equation for `bermanTurnerPredError`. -/
theorem bermanTurnerPredError_def (quad : Finset S) (q Vhat : S → ℝ)
    (lam : S → PointConfig S → ℝ) (f : ℝ → ℝ) (A : Set S) (xV xT : PointConfig S) :
    bermanTurnerPredError quad q Vhat lam f A xV xT =
      configWindowSum A xV (fun x ↦ f (Vhat x * lam x xT)) -
        ∑ v ∈ quad, q v * f (Vhat v * lam v xT) * (Vhat v * lam v xT) := (rfl)

/-- **Berman–Turner single-sum indicator rewrite** (Appendix B, `main.tex:3658-3678`): when the
quadrature nodes `quad ⊆ A` contain all validation points `xV.pts ∩ A`, `bermanTurnerPredError`
combines into
$\sum_{v \in \mathbf{v}} f(\widehat{V}(v)\lambda(v \mid \mathbf{x}^T))
(\mathbf{1}\{v \in \mathbf{x}^V\} - q_v \widehat{V}(v)\lambda(v \mid \mathbf{x}^T))$. -/
theorem bermanTurnerPredError_eq_sum {quad : Finset S} (q Vhat : S → ℝ)
    (lam : S → PointConfig S → ℝ) (f : ℝ → ℝ) {A : Set S} (hAb : IsBounded A)
    {xV : PointConfig S} (xT : PointConfig S) (hquadA : (quad : Set S) ⊆ A)
    (hsub : xV.pts ∩ A ⊆ (quad : Set S)) :
    bermanTurnerPredError quad q Vhat lam f A xV xT =
      ∑ v ∈ quad, f (Vhat v * lam v xT) *
        (xV.pts.indicator (fun _ ↦ (1 : ℝ)) v - q v * (Vhat v * lam v xT)) := by
  have hfinSub : xV.windowFinset hAb ⊆ quad := fun x hx ↦
    hsub ((PointConfig.mem_windowFinset xV hAb).mp hx)
  have hsum_eq : ∑ x ∈ xV.windowFinset hAb, f (Vhat x * lam x xT) =
      ∑ v ∈ quad, xV.pts.indicator (fun _ ↦ (1 : ℝ)) v * f (Vhat v * lam v xT) := by
    rw [← Finset.sum_subset hfinSub fun v hv hnot ↦ ?_]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [indicator_of_mem ((PointConfig.mem_windowFinset xV hAb).mp hv).1, one_mul]
    · have hv_not : v ∉ xV.pts := fun hmem ↦
        hnot ((PointConfig.mem_windowFinset xV hAb).mpr ⟨hmem, hquadA hv⟩)
      rw [indicator_of_notMem hv_not, zero_mul]
  rw [bermanTurnerPredError_def, configWindowSum_eq_sum_windowFinset hAb, hsum_eq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- **Stoyan–Grabarnik Berman–Turner identity** (Appendix B, `main.tex:3612`): on a bounded
finite-measure window $A$, when $f(t) = 1/t$, $\widehat{V}(v)\lambda(v \mid \mathbf{x}^T) \ne 0$
on `quad`, and $\sum_{v \in \mathbf{v}} q_v = \mu.\mathrm{real}(A)$, the quadrature weights sum to
the finite measure $\mu(A)$ and `bermanTurnerPredError` simplifies to the finite window sum
$\sum_{x \in \mathbf{x}^V \cap A} (\widehat{V}(x)\lambda(x \mid \mathbf{x}^T))^{-1} - |A|$. -/
theorem bermanTurnerPredError_stoyanGrabarnik [MeasurableSpace S] (μ : Measure S)
    {quad : Finset S} (q Vhat : S → ℝ) (lam : S → PointConfig S → ℝ) {A : Set S}
    (hAb : IsBounded A) (hAfin : μ A ≠ ⊤)
    (xV xT : PointConfig S) (hq : ∑ v ∈ quad, q v = μ.real A)
    (hne : ∀ v ∈ quad, Vhat v * lam v xT ≠ 0) :
    ENNReal.ofReal (∑ v ∈ quad, q v) = μ A ∧
      bermanTurnerPredError quad q Vhat lam (fun t ↦ 1 / t) A xV xT =
        (∑ x ∈ xV.windowFinset hAb, 1 / (Vhat x * lam x xT)) - μ.real A := by
  refine ⟨by rw [hq, measureReal_def, ENNReal.ofReal_toReal hAfin], ?_⟩
  rw [bermanTurnerPredError_def, configWindowSum_eq_sum_windowFinset hAb, ← hq]
  congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [mul_assoc, one_div_mul_cancel (hne v hv), mul_one]

end BermanTurnerImplementation

end WeightBoundsAndEstimation

end Papers.arxiv_2405_19523
