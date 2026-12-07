module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v2),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Probability.Moments.Tilted

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Bayesian Ambiguity Sets, Worst-Case Risks, and Tolerance Bounds

This module defines the canonical decision-theoretic and information-theoretic objects of
Distributionally Robust Optimisation with Bayesian Ambiguity Sets (`arXiv:2411.16829v2`) under
standard Lean axioms:

1. **Bayesian Ambiguity Sets and Worst-Case Expected Risks (Sections 2, 3.1, 3.2)**:
   - Kullback–Leibler ambiguity balls `klBall P ε`, posterior predictive distribution
     `posteriorPredictive P ρ = P ∘ₘ ρ`, Bayesian Risk Optimisation objective `bayesianRisk` with
     Fubini equivalence `bayesianRisk_eq_integral_posteriorPredictive`, and Bayesian DRO objective
     `bdroRisk`.
   - Posterior-predictive ambiguity sets `basPP P ρ ε`, posterior-expected KL divergence
     `expectedKL` and `expectedKLReal`, posterior-expectation ambiguity sets `basPE P ρ ε`, and
     worst-case expected risks `worstCaseRisk`, `basPPRisk`, and `basPERisk`.
   - Single-stage KL dual objective `klDualObj`, effective dual multiplier domain `klDualDomain`
     (requiring $0 < \gamma$ to guard against Lean's totalized $L(\xi)/0 = 0$, whereas Eq. 7,
     Eq. 12, and Eq. 14 in `dro_bas.tex` write $\inf_{\gamma \ge 0}$ with $\gamma = 0$
     evaluated as $\gamma \to 0^+$), two-stage upper-bound objective `basPEDualUpperObj`, and
     exponentially tilted worst-case distribution `worstCaseTilted`.
2. **Finite Moment-Generating Function Property and Orlicz–KL Integrability (Property 3.1)**:
   - `HasFiniteMGF P f`, equivalence with `integrableExpSet`, closure under boundedness, and
     Orlicz–Fenchel–Young integrability `integrable_of_klDiv_ne_top_of_integrable_exp_mul_abs`
     showing that exponential moment integrability under `P` automatically implies `L¹(Q)`
     integrability for every `Q` with `klDiv Q P ≠ ∞` (including lower-bounded losses satisfying
     Property 3.1).
3. **Subset Inclusion and Tolerance Level Ordering (Section 3.4 & Appendix D)**:
   - Markov-kernel mixture convexity `klDiv_posteriorPredictive_le_expectedKL`, inclusion
     `basPE_subset_basPP`, risk domination `basPERisk_le_basPPRisk`, optimal tolerance comparison
     `epsStarPP_le_epsStarPE`, and two-sided out-of-sample risk chain
     `trueDGP_risk_le_basPERisk_le_basPPRisk`.

## Main declarations

- `Papers.arxiv_2411_16829.klBall`, `Papers.arxiv_2411_16829.posteriorPredictive`,
  `Papers.arxiv_2411_16829.bayesianRisk`, `Papers.arxiv_2411_16829.bdroRisk`,
  `Papers.arxiv_2411_16829.basPP`, `Papers.arxiv_2411_16829.expectedKL`,
  `Papers.arxiv_2411_16829.expectedKLReal`, `Papers.arxiv_2411_16829.basPE`,
  `Papers.arxiv_2411_16829.worstCaseRisk`, `Papers.arxiv_2411_16829.basPPRisk`,
  `Papers.arxiv_2411_16829.basPERisk`.
- `Papers.arxiv_2411_16829.klDualObj`, `Papers.arxiv_2411_16829.klDualDomain`,
  `Papers.arxiv_2411_16829.basPEDualUpperObj`, `Papers.arxiv_2411_16829.worstCaseTilted`.
- `Papers.arxiv_2411_16829.HasFiniteMGF`,
  `Papers.arxiv_2411_16829.integrable_of_klDiv_ne_top_of_integrable_exp_mul_abs`,
  `Papers.arxiv_2411_16829.integrable_of_klDiv_ne_top_of_ae_le_of_integrable_exp`.
- `Papers.arxiv_2411_16829.klDiv_posteriorPredictive_le_expectedKL`,
  `Papers.arxiv_2411_16829.basPE_subset_basPP`,
  `Papers.arxiv_2411_16829.basPERisk_le_basPPRisk`,
  `Papers.arxiv_2411_16829.epsStarPP`, `Papers.arxiv_2411_16829.epsStarPE`,
  `Papers.arxiv_2411_16829.epsStarPP_le_epsStarPE`,
  `Papers.arxiv_2411_16829.trueDGP_risk_le_basPERisk_le_basPPRisk`.

## Source correspondence

- `\label{opt:bayes}` (Eq. 1) & `\label{eq:pp}` (Eq. 3): `bayesianRisk`, `posteriorPredictive`,
  `bayesianRisk_eq_integral_posteriorPredictive`.
- `\label{eq:bayesian-dro}` (Eq. 2): `bdroRisk`.
- `\label{eq:bas-pp}` (Eq. 4) & `\label{eq:worst-case-exp-pp}` (Eq. 5): `klBall`, `basPP`,
  `worstCaseRisk`, `basPPRisk`.
- `\label{ass:finite-mgf}` (Property 3.1) & `\label{eq:dual-pp}` (Eq. 7): `HasFiniteMGF`,
  `klDualObj`, `klDualDomain`.
- `\label{eq:bas}` (Eq. 9), `\label{eq:worst-case-exp}` (Eq. 10), & `\label{eq:kl-upper-bound}`
  (Eq. 12): `expectedKL`, `expectedKLReal`, `basPE`, `basPERisk`, `basPEDualUpperObj`.
- `\label{lem:subset}` (Lemma D.1) & Section 3.4:
  `klDiv_posteriorPredictive_le_expectedKL`, `basPE_subset_basPP`, `basPERisk_le_basPPRisk`,
  `epsStarPP`, `epsStarPE`, `epsStarPP_le_epsStarPE`, `trueDGP_risk_le_basPERisk_le_basPPRisk`.
- Section 3.6: `worstCaseTilted`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_16829

/-! ### 1. KL Ambiguity Balls, Posterior Predictive, and Worst-Case Risks -/

section AmbiguitySets

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- The **Kullback–Leibler ambiguity ball** $\mathcal{B}_\epsilon(P)$ centered at $P$ with radius
$\epsilon \in \mathbb{R}$, consisting of all probability measures $Q$ with
$d_{\mathrm{KL}}(Q \Vert P) \ne \infty$ and $(d_{\mathrm{KL}}(Q \Vert P)).\mathrm{toReal} \le
\epsilon$. -/
noncomputable def klBall (P : Measure Ξ) (ε : ℝ) : Set (Measure Ξ) :=
  {Q | IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧ (klDiv Q P).toReal ≤ ε}

/-- Definitional unfolding of `klBall`. -/
theorem klBall_def (P : Measure Ξ) (ε : ℝ) :
    klBall P ε = {Q | IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧ (klDiv Q P).toReal ≤ ε} := by rfl

@[simp, grind =]
theorem mem_klBall_iff {P Q : Measure Ξ} {ε : ℝ} :
    Q ∈ klBall P ε ↔ IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧ (klDiv Q P).toReal ≤ ε := by rfl

/-- For $\epsilon \ge 0$, membership in `klBall P ε` is equivalent to `IsProbabilityMeasure Q` and
`klDiv Q P ≤ ENNReal.ofReal ε`. -/
theorem mem_klBall_iff_klDiv_le_ofReal {P Q : Measure Ξ} {ε : ℝ} (hε : 0 ≤ ε) :
    Q ∈ klBall P ε ↔ IsProbabilityMeasure Q ∧ klDiv Q P ≤ ENNReal.ofReal ε := by
  rw [mem_klBall_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · exact ENNReal.ofReal_toReal hne ▸ ENNReal.ofReal_le_ofReal hle
  · refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
    simpa [ENNReal.toReal_ofReal hε] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Every measure in `klBall P ε` is absolutely continuous with respect to `P`. -/
theorem mem_klBall_absolutelyContinuous {P Q : Measure Ξ} {ε : ℝ} (hQ : Q ∈ klBall P ε) :
    Q ≪ P :=
  (klDiv_ne_top_iff.mp hQ.2.1).1

/-- A probability measure $P$ belongs to $\mathcal{B}_\epsilon(P)$ whenever $\epsilon \ge 0$. -/
theorem self_mem_klBall (P : Measure Ξ) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 ≤ ε) :
    P ∈ klBall P ε :=
  ⟨‹_›, by simp, by simp [hε]⟩

/-- For any probability measure $P$ and $\epsilon \ge 0$, `klBall P ε` is nonempty. -/
theorem klBall_nonempty (P : Measure Ξ) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 ≤ ε) :
    (klBall P ε).Nonempty :=
  ⟨P, self_mem_klBall P hε⟩

/-- When $\epsilon < 0$, the KL ambiguity ball $\mathcal{B}_\epsilon(P)$ is empty. -/
theorem klBall_empty_of_lt_zero (P : Measure Ξ) {ε : ℝ} (hε : ε < 0) :
    klBall P ε = ∅ := by
  ext Q
  simp only [mem_klBall_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _
  linarith [ENNReal.toReal_nonneg (a := klDiv Q P)]

/-- At radius $\epsilon = 0$, the KL ambiguity ball around a probability measure $P$ is $\{P\}$. -/
@[simp]
theorem klBall_zero (P : Measure Ξ) [IsProbabilityMeasure P] :
    klBall P 0 = {P} := by
  ext Q
  rw [mem_klBall_iff_klDiv_le_ofReal le_rfl, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    mem_singleton_iff]
  refine ⟨fun ⟨_, h0⟩ ↦ klDiv_eq_zero_iff.mp h0, ?_⟩
  rintro rfl
  exact ⟨‹_›, klDiv_self Q⟩

/-- Monotonicity of the KL ambiguity ball in the radius $\epsilon$. -/
theorem klBall_mono {P : Measure Ξ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    klBall P ε₁ ⊆ klBall P ε₂ :=
  fun _ ⟨hQ, hne, hle⟩ ↦ ⟨hQ, hne, hle.trans hε⟩

/-- The **posterior predictive distribution** $\mathbb{P}_n = P \circ_m \rho$ induced by Markov
kernel $P$ and posterior measure $\rho$. -/
noncomputable def posteriorPredictive (P : Kernel Θ Ξ) (ρ : Measure Θ) : Measure Ξ :=
  P ∘ₘ ρ

/-- Definitional unfolding of `posteriorPredictive`. -/
theorem posteriorPredictive_def (P : Kernel Θ Ξ) (ρ : Measure Θ) :
    posteriorPredictive P ρ = P ∘ₘ ρ := by rfl

/-- The posterior predictive distribution is a probability measure whenever $P$ is a Markov kernel
and $\rho$ is a probability measure. -/
instance isProbabilityMeasure_posteriorPredictive (P : Kernel Θ Ξ) (ρ : Measure Θ)
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (posteriorPredictive P ρ) :=
  inferInstanceAs (IsProbabilityMeasure (P ∘ₘ ρ))

/-- The **Bayesian Risk Optimisation (BRO) objective**
$\mathbb{E}_{\theta \sim \rho}[\mathbb{E}_{\xi \sim P_\theta}[L(\xi)]]$. -/
noncomputable def bayesianRisk (P : Kernel Θ Ξ) (ρ : Measure Θ) (L : Ξ → ℝ) : ℝ :=
  ∫ θ, (∫ ξ, L ξ ∂(P θ)) ∂ρ

/-- Definitional unfolding of `bayesianRisk`. -/
theorem bayesianRisk_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (L : Ξ → ℝ) :
    bayesianRisk P ρ L = ∫ θ, (∫ ξ, L ξ ∂(P θ)) ∂ρ := by rfl

/-- **Fubini equivalence for Bayesian Risk Optimisation**: the iterated posterior-model expectation
equals the expectation under $\mathbb{P}_n = P \circ_m \rho$. -/
theorem bayesianRisk_eq_integral_posteriorPredictive {P : Kernel Θ Ξ} {ρ : Measure Θ}
    {L : Ξ → ℝ} (hL : Integrable L (posteriorPredictive P ρ)) :
    bayesianRisk P ρ L = ∫ ξ, L ξ ∂(posteriorPredictive P ρ) := by
  rw [posteriorPredictive, Measure.comp_eq_comp_const_apply] at hL
  rw [bayesianRisk, posteriorPredictive, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp hL, Kernel.const_apply]

/-- The **worst-case expected risk** $\mathcal{R}_{\mathcal{A}}(L) = \sup_{Q \in \mathcal{A}}
\mathbb{E}_{\xi \sim Q}[L(\xi)]$. -/
noncomputable def worstCaseRisk (A : Set (Measure Ξ)) (L : Ξ → ℝ) : ℝ :=
  sSup ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' A)

/-- Definitional unfolding of `worstCaseRisk`. -/
theorem worstCaseRisk_def (A : Set (Measure Ξ)) (L : Ξ → ℝ) :
    worstCaseRisk A L = sSup ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' A) := by rfl

@[simp]
theorem worstCaseRisk_singleton (P : Measure Ξ) (L : Ξ → ℝ) :
    worstCaseRisk {P} L = ∫ ξ, L ξ ∂P := by
  simp [worstCaseRisk]

/-- At radius $\epsilon = 0$, the worst-case risk over $\mathcal{B}_0(P)$ equals $\int L\,dP$. -/
theorem worstCaseRisk_klBall_zero (P : Measure Ξ) [IsProbabilityMeasure P] (L : Ξ → ℝ) :
    worstCaseRisk (klBall P 0) L = ∫ ξ, L ξ ∂P := by
  rw [klBall_zero, worstCaseRisk_singleton]

/-- Any member $Q \in \mathcal{A}$ of a risk-bounded ambiguity set has expected risk at most
`worstCaseRisk A L`. -/
theorem le_worstCaseRisk {A : Set (Measure Ξ)} {Q : Measure Ξ} (L : Ξ → ℝ) (hQ : Q ∈ A)
    (hbdd : BddAbove ((fun R : Measure Ξ ↦ ∫ ξ, L ξ ∂R) '' A)) :
    ∫ ξ, L ξ ∂Q ≤ worstCaseRisk A L :=
  le_csSup hbdd (mem_image_of_mem _ hQ)

/-- Upper bound criterion for `worstCaseRisk A L` when $A$ is nonempty. -/
theorem worstCaseRisk_le_of_forall_le {A : Set (Measure Ξ)} {L : Ξ → ℝ} {c : ℝ}
    (hne : A.Nonempty) (h : ∀ Q ∈ A, ∫ ξ, L ξ ∂Q ≤ c) :
    worstCaseRisk A L ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact h Q hQ

/-- Monotonicity of `worstCaseRisk` with respect to inclusion of ambiguity sets. -/
theorem worstCaseRisk_mono {A₁ A₂ : Set (Measure Ξ)} {L : Ξ → ℝ}
    (hsub : A₁ ⊆ A₂) (hne : A₁.Nonempty)
    (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' A₂)) :
    worstCaseRisk A₁ L ≤ worstCaseRisk A₂ L :=
  csSup_le_csSup hbdd (hne.image _) (image_mono hsub)

/-- The **Bayesian DRO (BDRO) expected worst-case risk**
$\mathbb{E}_{\theta \sim \rho}[\sup_{Q \in \mathcal{B}_\epsilon(P_\theta)}
\mathbb{E}_{\xi \sim Q}[L(\xi)]]$. -/
noncomputable def bdroRisk (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) : ℝ :=
  ∫ θ, worstCaseRisk (klBall (P θ) ε) L ∂ρ

/-- Definitional unfolding of `bdroRisk`. -/
theorem bdroRisk_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) :
    bdroRisk P ρ ε L = ∫ θ, worstCaseRisk (klBall (P θ) ε) L ∂ρ := by rfl

/-- Explicit `sSup` form of `bdroRisk`. -/
theorem bdroRisk_eq_integral_sSup (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) :
    bdroRisk P ρ ε L = ∫ θ, sSup ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' klBall (P θ) ε) ∂ρ := by
  rfl

/-- The **Bayesian Ambiguity Set via Posterior Predictive ($\mathrm{BAS}_{\mathrm{PP}}$)**
$\mathcal{B}_\epsilon(\mathbb{P}_n)$. -/
noncomputable def basPP (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) : Set (Measure Ξ) :=
  klBall (posteriorPredictive P ρ) ε

/-- Definitional unfolding of `basPP`. -/
theorem basPP_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) :
    basPP P ρ ε = klBall (posteriorPredictive P ρ) ε := by rfl

@[simp, grind =]
theorem mem_basPP_iff {P : Kernel Θ Ξ} {ρ : Measure Θ} {ε : ℝ} {Q : Measure Ξ} :
    Q ∈ basPP P ρ ε ↔
      IsProbabilityMeasure Q ∧
        klDiv Q (posteriorPredictive P ρ) ≠ ∞ ∧
          (klDiv Q (posteriorPredictive P ρ)).toReal ≤ ε := by rfl

/-- The posterior predictive distribution $\mathbb{P}_n$ lies in $\mathrm{BAS}_{\mathrm{PP}}$ for
every $\epsilon \ge 0$. -/
theorem posteriorPredictive_mem_basPP (P : Kernel Θ Ξ) (ρ : Measure Θ)
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε : ℝ} (hε : 0 ≤ ε) :
    posteriorPredictive P ρ ∈ basPP P ρ ε :=
  self_mem_klBall _ hε

/-- Nonemptiness of `basPP P ρ ε` for $\epsilon \ge 0$. -/
theorem basPP_nonempty (P : Kernel Θ Ξ) (ρ : Measure Θ)
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε : ℝ} (hε : 0 ≤ ε) :
    (basPP P ρ ε).Nonempty :=
  ⟨posteriorPredictive P ρ, posteriorPredictive_mem_basPP P ρ hε⟩

/-- Monotonicity of `basPP P ρ ε` in the tolerance level $\epsilon$. -/
theorem basPP_mono {P : Kernel Θ Ξ} {ρ : Measure Θ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    basPP P ρ ε₁ ⊆ basPP P ρ ε₂ :=
  klBall_mono hε

/-- The **$\mathrm{BAS}_{\mathrm{PP}}$ worst-case risk**
$\mathcal{R}_{\mathcal{B}_\epsilon(\mathbb{P}_n)}(L)$. -/
noncomputable def basPPRisk (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) : ℝ :=
  worstCaseRisk (basPP P ρ ε) L

/-- Definitional unfolding of `basPPRisk`. -/
theorem basPPRisk_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) :
    basPPRisk P ρ ε L = worstCaseRisk (basPP P ρ ε) L := by rfl

/-- The **posterior-expected Kullback–Leibler divergence**
$\int_\Theta^- d_{\mathrm{KL}}(Q \Vert P_\theta)\,d\rho(\theta) \in [0, \infty]$. -/
noncomputable def expectedKL (P : Kernel Θ Ξ) (ρ : Measure Θ) (Q : Measure Ξ) : ℝ≥0∞ :=
  ∫⁻ θ, klDiv Q (P θ) ∂ρ

/-- Definitional unfolding of `expectedKL`. -/
theorem expectedKL_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (Q : Measure Ξ) :
    expectedKL P ρ Q = ∫⁻ θ, klDiv Q (P θ) ∂ρ := by rfl

/-- The real-valued **posterior-expected Kullback–Leibler divergence**
$(\int_\Theta^- d_{\mathrm{KL}}(Q \Vert P_\theta)\,d\rho(\theta)).\mathrm{toReal}$. -/
noncomputable def expectedKLReal (P : Kernel Θ Ξ) (ρ : Measure Θ) (Q : Measure Ξ) : ℝ :=
  (expectedKL P ρ Q).toReal

/-- Definitional unfolding of `expectedKLReal`. -/
theorem expectedKLReal_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (Q : Measure Ξ) :
    expectedKLReal P ρ Q = (expectedKL P ρ Q).toReal := by rfl

@[simp]
theorem expectedKLReal_nonneg (P : Kernel Θ Ξ) (ρ : Measure Θ) (Q : Measure Ξ) :
    0 ≤ expectedKLReal P ρ Q :=
  ENNReal.toReal_nonneg

/-- When $\theta \mapsto d_{\mathrm{KL}}(Q \Vert P_\theta)$ is $\rho$-a.e. measurable and has
finite posterior expectation, `expectedKLReal P ρ Q` equals the Bochner integral
$\int_\Theta (d_{\mathrm{KL}}(Q \Vert P_\theta)).\mathrm{toReal}\,d\rho(\theta)$. -/
theorem expectedKLReal_eq_integral_toReal {P : Kernel Θ Ξ} {ρ : Measure Θ} {Q : Measure Ξ}
    (hmeas : AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ) (hfin : expectedKL P ρ Q ≠ ∞) :
    expectedKLReal P ρ Q = ∫ θ, (klDiv Q (P θ)).toReal ∂ρ :=
  (integral_toReal hmeas (ae_lt_top' hmeas hfin)).symm

/-- Converse bridge: if $\theta \mapsto d_{\mathrm{KL}}(Q \Vert P_\theta)$ is $\rho$-a.e.
measurable, $\rho$-a.e. finite, and its real-valued version is $\rho$-integrable, then
`expectedKL P ρ Q ≠ ∞` and `expectedKLReal P ρ Q = ∫ θ, (klDiv Q (P θ)).toReal ∂ρ`. -/
theorem expectedKL_ne_top_and_eq_integral {P : Kernel Θ Ξ} {ρ : Measure Θ} {Q : Measure Ξ}
    (hmeas : AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ)
    (hfin_ae : ∀ᵐ θ ∂ρ, klDiv Q (P θ) ≠ ∞)
    (hint : Integrable (fun θ ↦ (klDiv Q (P θ)).toReal) ρ) :
    expectedKL P ρ Q ≠ ∞ ∧ expectedKLReal P ρ Q = ∫ θ, (klDiv Q (P θ)).toReal ∂ρ := by
  have hl : expectedKL P ρ Q = ∫⁻ θ, ENNReal.ofReal (klDiv Q (P θ)).toReal ∂ρ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin_ae] with θ hθ
    exact (ENNReal.ofReal_toReal hθ).symm
  have hof : ∫⁻ θ, ENNReal.ofReal (klDiv Q (P θ)).toReal ∂ρ =
      ENNReal.ofReal (∫ θ, (klDiv Q (P θ)).toReal ∂ρ) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).symm
  have hne : expectedKL P ρ Q ≠ ∞ := by
    rw [hl, hof]
    exact ENNReal.ofReal_ne_top
  exact ⟨hne, expectedKLReal_eq_integral_toReal hmeas hne⟩

/-- The **Bayesian Ambiguity Set via Posterior Expectation ($\mathrm{BAS}_{\mathrm{PE}}$)**
$\mathcal{A}_\epsilon(\rho)$. -/
noncomputable def basPE (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) : Set (Measure Ξ) :=
  {Q | IsProbabilityMeasure Q ∧ expectedKL P ρ Q ≠ ∞ ∧ expectedKLReal P ρ Q ≤ ε}

/-- Definitional unfolding of `basPE`. -/
theorem basPE_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) :
    basPE P ρ ε =
      {Q | IsProbabilityMeasure Q ∧ expectedKL P ρ Q ≠ ∞ ∧ expectedKLReal P ρ Q ≤ ε} := by rfl

@[simp, grind =]
theorem mem_basPE_iff {P : Kernel Θ Ξ} {ρ : Measure Θ} {ε : ℝ} {Q : Measure Ξ} :
    Q ∈ basPE P ρ ε ↔
      IsProbabilityMeasure Q ∧ expectedKL P ρ Q ≠ ∞ ∧ expectedKLReal P ρ Q ≤ ε := by rfl

/-- For $\epsilon \ge 0$, membership in `basPE P ρ ε` is equivalent to `IsProbabilityMeasure Q` and
`expectedKL P ρ Q ≤ ENNReal.ofReal ε`. -/
theorem mem_basPE_iff_expectedKL_le_ofReal {P : Kernel Θ Ξ} {ρ : Measure Θ} {ε : ℝ}
    {Q : Measure Ξ} (hε : 0 ≤ ε) :
    Q ∈ basPE P ρ ε ↔ IsProbabilityMeasure Q ∧ expectedKL P ρ Q ≤ ENNReal.ofReal ε := by
  rw [mem_basPE_iff, expectedKLReal]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · exact ENNReal.ofReal_toReal hne ▸ ENNReal.ofReal_le_ofReal hle
  · refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
    simpa [ENNReal.toReal_ofReal hε] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- When $\epsilon < 0$, $\mathcal{A}_\epsilon(\rho)$ is empty. -/
theorem basPE_empty_of_lt_zero (P : Kernel Θ Ξ) (ρ : Measure Θ) {ε : ℝ} (hε : ε < 0) :
    basPE P ρ ε = ∅ := by
  ext Q
  simp only [mem_basPE_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _
  linarith [expectedKLReal_nonneg P ρ Q]

/-- Monotonicity of `basPE P ρ ε` in the tolerance level $\epsilon$. -/
theorem basPE_mono {P : Kernel Θ Ξ} {ρ : Measure Θ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    basPE P ρ ε₁ ⊆ basPE P ρ ε₂ :=
  fun _ ⟨hQ, hne, hle⟩ ↦ ⟨hQ, hne, hle.trans hε⟩

/-- The **$\mathrm{BAS}_{\mathrm{PE}}$ worst-case risk**
$\mathcal{R}_{\mathcal{A}_\epsilon(\rho)}(L)$. -/
noncomputable def basPERisk (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) : ℝ :=
  worstCaseRisk (basPE P ρ ε) L

/-- Definitional unfolding of `basPERisk`. -/
theorem basPERisk_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) :
    basPERisk P ρ ε L = worstCaseRisk (basPE P ρ ε) L := by rfl

/-- Monotonicity of `basPERisk P ρ ε L` in the tolerance level $\epsilon$. -/
theorem basPERisk_mono {P : Kernel Θ Ξ} {ρ : Measure Θ} {ε₁ ε₂ : ℝ} {L : Ξ → ℝ}
    (hε : ε₁ ≤ ε₂) (hne : (basPE P ρ ε₁).Nonempty)
    (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' basPE P ρ ε₂)) :
    basPERisk P ρ ε₁ L ≤ basPERisk P ρ ε₂ L :=
  worstCaseRisk_mono (basPE_mono hε) hne hbdd

/-- The **single-stage KL-DRO dual objective**
$\gamma \epsilon + \gamma \ln \int_\Xi \exp(L(\xi)/\gamma)\,d\nu(\xi)$. -/
noncomputable def klDualObj (ν : Measure Ξ) (ε : ℝ) (L : Ξ → ℝ) : ℝ → ℝ :=
  fun γ ↦ γ * ε + γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂ν)

/-- Definitional unfolding of `klDualObj`. -/
theorem klDualObj_def (ν : Measure Ξ) (ε : ℝ) (L : Ξ → ℝ) :
    klDualObj ν ε L = fun γ ↦ γ * ε + γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂ν) := by rfl

@[simp, grind =]
theorem klDualObj_apply (ν : Measure Ξ) (ε : ℝ) (L : Ξ → ℝ) (γ : ℝ) :
    klDualObj ν ε L γ = γ * ε + γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂ν) := by rfl

/-- The **effective multiplier domain** of the single-stage KL-DRO dual objective, consisting of
all $\gamma > 0$ such that $\xi \mapsto \exp(L(\xi)/\gamma)$ is $\nu$-integrable. Requiring
$0 < \gamma$ avoids Lean's totalized $L(\xi)/0 = 0$ (which evaluates `klDualObj ν ε L 0 = 0`
regardless of $L$), whereas Equations (7), (12), and (14) in `dro_bas.tex` write
$\inf_{\gamma \ge 0}$ with the boundary case $\gamma = 0$ understood in the limit $\gamma \to 0^+$
(recovering $\mathrm{ess\,sup}\,L$ when $\epsilon = 0$ or via perspective limits). -/
def klDualDomain (ν : Measure Ξ) (L : Ξ → ℝ) : Set ℝ :=
  {γ : ℝ | 0 < γ ∧ Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν}

/-- Definitional unfolding of `klDualDomain`. -/
theorem klDualDomain_def (ν : Measure Ξ) (L : Ξ → ℝ) :
    klDualDomain ν L = {γ : ℝ | 0 < γ ∧ Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν} := by rfl

@[simp, grind =]
theorem mem_klDualDomain_iff {ν : Measure Ξ} {L : Ξ → ℝ} {γ : ℝ} :
    γ ∈ klDualDomain ν L ↔ 0 < γ ∧ Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν := by rfl

/-- The **$\mathrm{BAS}_{\mathrm{PE}}$ expected log-MGF upper-bound objective**
$\gamma \epsilon + \int_\Theta \gamma \ln \bigl(\int_\Xi \exp(L(\xi)/\gamma)\,dP_\theta(\xi)\bigr)
\,d\rho(\theta)$. -/
noncomputable def basPEDualUpperObj (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) :
    ℝ → ℝ :=
  fun γ ↦ γ * ε + ∫ θ, γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ)) ∂ρ

/-- Definitional unfolding of `basPEDualUpperObj`. -/
theorem basPEDualUpperObj_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) :
    basPEDualUpperObj P ρ ε L =
      fun γ ↦ γ * ε + ∫ θ, γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ)) ∂ρ := by rfl

@[simp, grind =]
theorem basPEDualUpperObj_apply (P : Kernel Θ Ξ) (ρ : Measure Θ) (ε : ℝ) (L : Ξ → ℝ) (γ : ℝ) :
    basPEDualUpperObj P ρ ε L γ =
      γ * ε + ∫ θ, γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ)) ∂ρ := by rfl

/-- The **worst-case exponentially tilted distribution**
$P^\star(\gamma) = \nu.\mathrm{tilted}(\xi \mapsto L(\xi)/\gamma)$. -/
noncomputable def worstCaseTilted (ν : Measure Ξ) (L : Ξ → ℝ) (γ : ℝ) : Measure Ξ :=
  ν.tilted (fun ξ ↦ L ξ / γ)

/-- Definitional unfolding of `worstCaseTilted`. -/
theorem worstCaseTilted_def (ν : Measure Ξ) (L : Ξ → ℝ) (γ : ℝ) :
    worstCaseTilted ν L γ = ν.tilted (fun ξ ↦ L ξ / γ) := by rfl

end AmbiguitySets

/-! ### 2. Finite Moment-Generating Function Property and Orlicz–KL Integrability -/

section FiniteMGF

variable {X Ξ : Type*} [MeasurableSpace Ξ]

/-- **Finite moment-generating function property**: for every decision $x \in \mathcal{X}$, there
exists $t > 0$ such that $\xi \mapsto \exp(t f(x, \xi))$ is $P$-integrable. -/
def HasFiniteMGF (P : Measure Ξ) (f : X → Ξ → ℝ) : Prop :=
  ∀ x : X, ∃ t > 0, Integrable (fun ξ ↦ Real.exp (t * f x ξ)) P

/-- Definitional unfolding of `HasFiniteMGF`. -/
theorem hasFiniteMGF_def (P : Measure Ξ) (f : X → Ξ → ℝ) :
    HasFiniteMGF P f = ∀ x : X, ∃ t > 0, Integrable (fun ξ ↦ Real.exp (t * f x ξ)) P := by rfl

/-- Characterization of `HasFiniteMGF` in terms of `ProbabilityTheory.integrableExpSet`. -/
@[simp, grind =]
theorem hasFiniteMGF_iff {P : Measure Ξ} {f : X → Ξ → ℝ} :
    HasFiniteMGF P f ↔ ∀ x : X, ∃ t > 0, t ∈ integrableExpSet (f x) P := by rfl

/-- If `HasFiniteMGF P f` holds, then `klDualDomain P (f x)` is nonempty for every decision $x$. -/
theorem klDualDomain_nonempty_of_hasFiniteMGF {P : Measure Ξ} {f : X → Ξ → ℝ}
    (hmgf : HasFiniteMGF P f) (x : X) :
    (klDualDomain P (f x)).Nonempty := by
  obtain ⟨t, ht_pos, ht_int⟩ := hmgf x
  refine ⟨t⁻¹, inv_pos.mpr ht_pos, ?_⟩
  simpa [div_inv_eq_mul, mul_comm] using ht_int

/-- Any family of $P$-a.e. bounded measurable objective functions under a finite measure $P$
satisfies `HasFiniteMGF P f`. -/
theorem hasFiniteMGF_of_ae_abs_le {P : Measure Ξ} [IsFiniteMeasure P] {f : X → Ξ → ℝ}
    (hmeas : ∀ x : X, AEMeasurable (f x) P)
    (hbound : ∀ x : X, ∃ M : ℝ, ∀ᵐ ξ ∂P, |f x ξ| ≤ M) :
    HasFiniteMGF P f := by
  intro x
  obtain ⟨M, hM⟩ := hbound x
  exact ⟨1, zero_lt_one, InformationTheory.integrable_exp_mul_of_ae_abs_le (hmeas x) hM 1⟩

/-- Any family of $P$-a.e. interval-bounded measurable objective functions under a finite measure
$P$ satisfies `HasFiniteMGF P f`. -/
theorem hasFiniteMGF_of_mem_Icc {P : Measure Ξ} [IsFiniteMeasure P] {f : X → Ξ → ℝ}
    (hmeas : ∀ x : X, AEMeasurable (f x) P)
    (hbound : ∀ x : X, ∃ a b : ℝ, ∀ᵐ ξ ∂P, f x ξ ∈ Set.Icc a b) :
    HasFiniteMGF P f := by
  intro x
  obtain ⟨a, b, hab⟩ := hbound x
  exact ⟨1, zero_lt_one, integrable_exp_mul_of_mem_Icc (hmeas x) hab⟩

/-- Constant objective functions satisfy `HasFiniteMGF` under any finite measure. -/
theorem hasFiniteMGF_const {P : Measure Ξ} [IsFiniteMeasure P] (c : X → ℝ) :
    HasFiniteMGF P (fun x _ ↦ c x) :=
  fun x ↦ ⟨1, zero_lt_one, integrable_const (Real.exp (1 * c x))⟩

/-- **Orlicz–KL integrability**: if $d_{\mathrm{KL}}(Q \Vert P) \ne \infty$ and
$\xi \mapsto \exp(\delta |g(\xi)|)$ is $P$-integrable for some $\delta > 0$ (with $g$
$P$-a.e. measurable), then $g$ is $Q$-integrable. -/
theorem integrable_of_klDiv_ne_top_of_integrable_exp_mul_abs
    {P Q : Measure Ξ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hkl : klDiv Q P ≠ ∞) {g : Ξ → ℝ} (hg_meas : AEMeasurable g P)
    {δ : ℝ} (hδ : 0 < δ) (hexp : Integrable (fun ξ ↦ Real.exp (δ * |g ξ|)) P) :
    Integrable g Q := by
  obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hkl_int : Integrable (fun ξ ↦ klFun (Q.rnDeriv P ξ).toReal) P :=
    (integrable_klFun_rnDeriv_iff hQP).mpr hllr
  have hdom : Integrable (fun ξ ↦ klFun (Q.rnDeriv P ξ).toReal + Real.exp (δ * |g ξ|)) P :=
    hkl_int.add hexp
  have hprod_meas : AEStronglyMeasurable
      (fun ξ ↦ (Q.rnDeriv P ξ).toReal * (δ * |g ξ|)) P :=
    ((Measure.measurable_rnDeriv Q P).ennreal_toReal.aestronglyMeasurable).mul
      (hg_meas.norm.const_mul δ).aestronglyMeasurable
  have hprod_int : Integrable (fun ξ ↦ (Q.rnDeriv P ξ).toReal * (δ * |g ξ|)) P := by
    refine hdom.mono' hprod_meas (ae_of_all _ fun ξ ↦ ?_)
    have hnn : 0 ≤ (Q.rnDeriv P ξ).toReal * (δ * |g ξ|) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
      (ENNReal.toReal_nonneg (a := Q.rnDeriv P ξ)) (δ * |g ξ|)
    linarith
  have habs_Q : Integrable (fun ξ ↦ δ * |g ξ|) Q :=
    (integrable_toReal_rnDeriv_mul_iff hQP).mp hprod_int
  have hnorm_Q : Integrable (fun ξ ↦ |g ξ|) Q := by
    simpa [inv_mul_cancel_left₀ hδ.ne'] using habs_Q.const_mul δ⁻¹
  exact (integrable_norm_iff (hg_meas.mono_ac hQP).aestronglyMeasurable).mp hnorm_Q

/-- **Two-sided MGF implies KL-ball integrability**: if $\exp(\delta g)$ and $\exp(-\delta g)$ are
$P$-integrable for some $\delta > 0$, then $g$ is $Q$-integrable for every finite measure $Q$ with
$d_{\mathrm{KL}}(Q \Vert P) \ne \infty$. -/
theorem integrable_of_klDiv_ne_top_of_integrable_exp_pos_neg
    {P Q : Measure Ξ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hkl : klDiv Q P ≠ ∞) {g : Ξ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpos : Integrable (fun ξ ↦ Real.exp (δ * g ξ)) P)
    (hneg : Integrable (fun ξ ↦ Real.exp (-δ * g ξ)) P) :
    Integrable g Q := by
  have hg_meas : AEMeasurable g P :=
    aemeasurable_of_aemeasurable_exp_mul hδ.ne' hpos.aemeasurable
  exact integrable_of_klDiv_ne_top_of_integrable_exp_mul_abs hkl hg_meas hδ
    (integrable_exp_mul_abs hpos hneg)

/-- **Lower-bounded finite-MGF implies KL-ball integrability**: if $g$ is bounded below $P$-almost
everywhere and $\exp(t g)$ is $P$-integrable for some $t > 0$, then $g$ is $Q$-integrable for every
finite measure $Q$ with $d_{\mathrm{KL}}(Q \Vert P) \ne \infty$. -/
theorem integrable_of_klDiv_ne_top_of_ae_le_of_integrable_exp
    {P Q : Measure Ξ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hkl : klDiv Q P ≠ ∞) {g : Ξ → ℝ} {c t : ℝ} (hc : ∀ᵐ ξ ∂P, c ≤ g ξ)
    (ht : 0 < t) (hexp : Integrable (fun ξ ↦ Real.exp (t * g ξ)) P) :
    Integrable g Q := by
  have hg_meas : AEMeasurable g P :=
    aemeasurable_of_aemeasurable_exp_mul ht.ne' hexp.aemeasurable
  have hneg : Integrable (fun ξ ↦ Real.exp (-t * g ξ)) P := by
    have hle : ∀ᵐ ξ ∂P, -g ξ ≤ -c := hc.mono fun _ h ↦ neg_le_neg h
    simpa [mul_neg, neg_mul] using integrable_exp_mul_of_le t (-c) ht.le hg_meas.neg hle
  exact integrable_of_klDiv_ne_top_of_integrable_exp_pos_neg hkl ht hexp hneg

end FiniteMGF

/-! ### 3. Subset Inclusion and Optimal Tolerance Levels -/

section SubsetAndToleranceLevels

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- **Jensen mixture inequality for posterior predictive relative entropy**:
$d_{\mathrm{KL}}(Q \Vert \mathbb{P}_n) \le
\int_\Theta^- d_{\mathrm{KL}}(Q \Vert P_\theta)\,d\rho(\theta)$. -/
theorem klDiv_posteriorPredictive_le_expectedKL
    [MeasurableSpace.CountableOrCountablyGenerated Θ Ξ]
    (P : Kernel Θ Ξ) (ρ : Measure Θ) (Q : Measure Ξ)
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q] :
    klDiv Q (posteriorPredictive P ρ) ≤ expectedKL P ρ Q := by
  have h := InformationTheory.klDiv_comp_same_le_lintegral
    (μ := ρ) (κ := Kernel.const Θ Q) (η := P)
  simpa [posteriorPredictive, expectedKL, Measure.const_comp] using h

/-- Real-valued form of `klDiv_posteriorPredictive_le_expectedKL` when `expectedKL P ρ Q ≠ ∞`. -/
theorem toReal_klDiv_posteriorPredictive_le_expectedKLReal
    [MeasurableSpace.CountableOrCountablyGenerated Θ Ξ]
    {P : Kernel Θ Ξ} {ρ : Measure Θ} {Q : Measure Ξ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q]
    (hfin : expectedKL P ρ Q ≠ ∞) :
    (klDiv Q (posteriorPredictive P ρ)).toReal ≤ expectedKLReal P ρ Q :=
  ENNReal.toReal_mono hfin (klDiv_posteriorPredictive_le_expectedKL P ρ Q)

/-- **Inclusion of $\mathrm{BAS}_{\mathrm{PE}}$ in $\mathrm{BAS}_{\mathrm{PP}}$**: for every
$\epsilon \in \mathbb{R}$, $\mathcal{A}_\epsilon(\rho) \subseteq
\mathcal{B}_\epsilon(\mathbb{P}_n)$. -/
theorem basPE_subset_basPP [MeasurableSpace.CountableOrCountablyGenerated Θ Ξ]
    (P : Kernel Θ Ξ) (ρ : Measure Θ) [IsMarkovKernel P] [IsProbabilityMeasure ρ] (ε : ℝ) :
    basPE P ρ ε ⊆ basPP P ρ ε := by
  rintro Q ⟨hQ, hfin, hle⟩
  have hkl_le := klDiv_posteriorPredictive_le_expectedKL P ρ Q
  exact ⟨hQ, ne_top_of_le_ne_top hfin hkl_le, (ENNReal.toReal_mono hfin hkl_le).trans hle⟩

/-- **Risk domination between $\mathrm{BAS}_{\mathrm{PE}}$ and $\mathrm{BAS}_{\mathrm{PP}}$**:
$\mathcal{R}_{\mathcal{A}_\epsilon(\rho)}(L) \le
\mathcal{R}_{\mathcal{B}_\epsilon(\mathbb{P}_n)}(L)$. -/
theorem basPERisk_le_basPPRisk [MeasurableSpace.CountableOrCountablyGenerated Θ Ξ]
    {P : Kernel Θ Ξ} {ρ : Measure Θ} [IsMarkovKernel P] [IsProbabilityMeasure ρ]
    {ε : ℝ} {L : Ξ → ℝ} (hne : (basPE P ρ ε).Nonempty)
    (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' basPP P ρ ε)) :
    basPERisk P ρ ε L ≤ basPPRisk P ρ ε L :=
  worstCaseRisk_mono (basPE_subset_basPP P ρ ε) hne hbdd

/-- The **optimal $\mathrm{BAS}_{\mathrm{PP}}$ tolerance level**
$\epsilon_{\mathrm{PP}}^\star(n) = (d_{\mathrm{KL}}(\mathbb{P}^\star \Vert
\mathbb{P}_n)).\mathrm{toReal}$. -/
noncomputable def epsStarPP (P : Kernel Θ Ξ) (ρ : Measure Θ) (Pstar : Measure Ξ) : ℝ :=
  (klDiv Pstar (posteriorPredictive P ρ)).toReal

/-- Definitional unfolding of `epsStarPP`. -/
theorem epsStarPP_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (Pstar : Measure Ξ) :
    epsStarPP P ρ Pstar = (klDiv Pstar (posteriorPredictive P ρ)).toReal := by rfl

@[simp]
theorem epsStarPP_nonneg (P : Kernel Θ Ξ) (ρ : Measure Θ) (Pstar : Measure Ξ) :
    0 ≤ epsStarPP P ρ Pstar :=
  ENNReal.toReal_nonneg

/-- The **optimal $\mathrm{BAS}_{\mathrm{PE}}$ tolerance level**
$\epsilon_{\mathrm{PE}}^\star(n) = \mathrm{expectedKLReal}\,P\,\rho\,\mathbb{P}^\star$. -/
noncomputable def epsStarPE (P : Kernel Θ Ξ) (ρ : Measure Θ) (Pstar : Measure Ξ) : ℝ :=
  expectedKLReal P ρ Pstar

/-- Definitional unfolding of `epsStarPE`. -/
theorem epsStarPE_def (P : Kernel Θ Ξ) (ρ : Measure Θ) (Pstar : Measure Ξ) :
    epsStarPE P ρ Pstar = expectedKLReal P ρ Pstar := by rfl

@[simp]
theorem epsStarPE_nonneg (P : Kernel Θ Ξ) (ρ : Measure Θ) (Pstar : Measure Ξ) :
    0 ≤ epsStarPE P ρ Pstar :=
  ENNReal.toReal_nonneg

/-- **Comparison of optimal tolerance levels**:
$\epsilon_{\mathrm{PP}}^\star(n) \le \epsilon_{\mathrm{PE}}^\star(n)$. -/
theorem epsStarPP_le_epsStarPE [MeasurableSpace.CountableOrCountablyGenerated Θ Ξ]
    {P : Kernel Θ Ξ} {ρ : Measure Θ} {Pstar : Measure Ξ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] [IsProbabilityMeasure Pstar]
    (hfin : expectedKL P ρ Pstar ≠ ∞) :
    epsStarPP P ρ Pstar ≤ epsStarPE P ρ Pstar :=
  toReal_klDiv_posteriorPredictive_le_expectedKLReal hfin

/-- $\mathbb{P}^\star \in \mathcal{B}_\epsilon(\mathbb{P}_n)$ whenever
$\epsilon \ge \epsilon_{\mathrm{PP}}^\star(n)$ and
$d_{\mathrm{KL}}(\mathbb{P}^\star \Vert \mathbb{P}_n) \ne \infty$. -/
theorem mem_basPP_of_epsStarPP_le {P : Kernel Θ Ξ} {ρ : Measure Θ} {Pstar : Measure Ξ}
    [IsProbabilityMeasure Pstar] {ε : ℝ}
    (hfin : klDiv Pstar (posteriorPredictive P ρ) ≠ ∞) (hε : epsStarPP P ρ Pstar ≤ ε) :
    Pstar ∈ basPP P ρ ε :=
  ⟨‹_›, hfin, hε⟩

/-- $\mathbb{P}^\star \in \mathcal{A}_\epsilon(\rho)$ whenever
$\epsilon \ge \epsilon_{\mathrm{PE}}^\star(n)$ and `expectedKL P ρ Pstar ≠ ∞`. -/
theorem mem_basPE_of_epsStarPE_le {P : Kernel Θ Ξ} {ρ : Measure Θ} {Pstar : Measure Ξ}
    [IsProbabilityMeasure Pstar] {ε : ℝ}
    (hfin : expectedKL P ρ Pstar ≠ ∞) (hε : epsStarPE P ρ Pstar ≤ ε) :
    Pstar ∈ basPE P ρ ε :=
  ⟨‹_›, hfin, hε⟩

/-- For $\epsilon \ge \epsilon_{\mathrm{PP}}^\star(n)$, the expected risk under the true DGP
$\mathbb{P}^\star$ is upper-bounded by `basPPRisk P ρ ε L`. -/
theorem integral_trueDGP_le_basPPRisk {P : Kernel Θ Ξ} {ρ : Measure Θ} {Pstar : Measure Ξ}
    [IsProbabilityMeasure Pstar] {ε : ℝ} {L : Ξ → ℝ}
    (hfin : klDiv Pstar (posteriorPredictive P ρ) ≠ ∞) (hε : epsStarPP P ρ Pstar ≤ ε)
    (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' basPP P ρ ε)) :
    ∫ ξ, L ξ ∂Pstar ≤ basPPRisk P ρ ε L :=
  le_worstCaseRisk L (mem_basPP_of_epsStarPP_le hfin hε) hbdd

/-- For $\epsilon \ge \epsilon_{\mathrm{PE}}^\star(n)$, the expected risk under the true DGP
$\mathbb{P}^\star$ is upper-bounded by `basPERisk P ρ ε L`. -/
theorem integral_trueDGP_le_basPERisk {P : Kernel Θ Ξ} {ρ : Measure Θ} {Pstar : Measure Ξ}
    [IsProbabilityMeasure Pstar] {ε : ℝ} {L : Ξ → ℝ}
    (hfin : expectedKL P ρ Pstar ≠ ∞) (hε : epsStarPE P ρ Pstar ≤ ε)
    (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' basPE P ρ ε)) :
    ∫ ξ, L ξ ∂Pstar ≤ basPERisk P ρ ε L :=
  le_worstCaseRisk L (mem_basPE_of_epsStarPE_le hfin hε) hbdd

/-- **Two-sided out-of-sample risk chain**: for $\epsilon \ge \epsilon_{\mathrm{PE}}^\star(n)$,
$\int_\Xi L\,d\mathbb{P}^\star \le \mathcal{R}_{\mathcal{A}_\epsilon(\rho)}(L) \le
\mathcal{R}_{\mathcal{B}_\epsilon(\mathbb{P}_n)}(L)$. -/
theorem trueDGP_risk_le_basPERisk_le_basPPRisk
    [MeasurableSpace.CountableOrCountablyGenerated Θ Ξ]
    {P : Kernel Θ Ξ} {ρ : Measure Θ} {Pstar : Measure Ξ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] [IsProbabilityMeasure Pstar]
    {ε : ℝ} {L : Ξ → ℝ} (hfin : expectedKL P ρ Pstar ≠ ∞) (hε : epsStarPE P ρ Pstar ≤ ε)
    (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' basPP P ρ ε)) :
    ∫ ξ, L ξ ∂Pstar ≤ basPERisk P ρ ε L ∧ basPERisk P ρ ε L ≤ basPPRisk P ρ ε L := by
  have hmem : Pstar ∈ basPE P ρ ε := mem_basPE_of_epsStarPE_le hfin hε
  have hbdd_pe : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' basPE P ρ ε) :=
    hbdd.mono (image_mono (basPE_subset_basPP P ρ ε))
  exact ⟨le_worstCaseRisk L hmem hbdd_pe, basPERisk_le_basPPRisk ⟨Pstar, hmem⟩ hbdd⟩

end SubsetAndToleranceLevels

end Papers.arxiv_2411_16829
