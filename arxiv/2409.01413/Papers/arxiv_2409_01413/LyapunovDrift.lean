module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.Algorithm
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Optimization.FirstOrder.HolderSmoothness
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Filtration, Probabilistic Accuracy, Bounded Smoothness, and Lyapunov Potential

This module formalizes the probabilistic and analytic infrastructure for Section 4 of
Bergamaschi–Cristofari–Kungurtsev–Rinaldi (`arXiv:2409.01413`) in Lean with standard axioms:

- **Two-stage filtration and four-event conditional drift** (`TwoStageFiltration`,
  `condExp_inter_indicator_ge`, `condExp_compl_inter_compl_indicator_le`,
  `condExp_drift_four_event_le`): formalizes the half-step filtration $\mathcal{F}_k \subseteq
  \mathcal{F}_{k+1/2} \subseteq \mathcal{F}_{k+1}$ and tower-law conditional bounds on
  $A_k \cap B_k$ and $A_k^c \cap B_k^c$.
- **Probabilistic accuracy and unified subspace accuracy** (`IsSubspaceFirstOrderAccurate`,
  `HasProbabilisticSubspaceAccuracy`, `HasProbabilisticFirstOrderAccuracy`,
  `measurableSet_isSubspaceFirstOrderAccurate`, `measurableSet_isFuncEstimateAccurate`): unifies
  literal Definition 4 (`IsModelAccurate`) and smooth-compatible `IsFirstOrderAccurate` on the
  support-preserving subspace-clipped step, together with measurability lemmas on
  `EuclideanSpace ℝ (Fin n)`.
- **Iterate set, tube neighborhood, and bounded smoothness** (`iterateSet`, `iterateNeighborhood`,
  `HasBoundedSmoothTrajectory`, `HasBoundedSmoothTrajectory.subspace_taylor_upper_bound`):
  Assumption 2 and its subspace Taylor upper bound on closed balls.
- **Lyapunov potential and single-step changes** (`lyapunovPotential`, `shiftedLyapunov`,
  `lyapunovPotential_sub_of_accepted`, `lyapunovPotential_sub_of_rejected`): `\eqref{eq:stochproc}`,
  `\eqref{eq:stochprocacc}`, and `\eqref{eq:stochprocnotacc}`.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 4
(`\label{sec:convergence}`, lines 564–571 and 847–912):
- Two-stage filtration (lines 565–566): `TwoStageFiltration`.
- Assumption 1 (`\label{as:probacc}`, lines 568–571): `HasProbabilisticFirstOrderAccuracy`,
  `HasProbabilisticSubspaceAccuracy`.
- `\eqref{eq:stochproc}`, `\eqref{eq:stochprocacc}`, `\eqref{eq:stochprocnotacc}`:
  `lyapunovPotential`, `shiftedLyapunov`, `lyapunovPotential_sub_of_accepted`,
  `lyapunovPotential_sub_of_rejected`.
- Assumption 2 (`\label{as:cont}`, lines 854–867): `iterateSet`, `iterateNeighborhood`,
  `HasBoundedSmoothTrajectory`.

## Implementation notes

- In `\eqref{eq:thmvarf}` (line 878), $\varepsilon_f \le \min\{\kappa_f, \eta_1 \eta_2\}$ omits
  the strict factor $1/2$ needed by Lemma 5 ($\varepsilon_f < \eta_1 \eta_2 / 2$); Theorem 3
  uses $\varepsilon_f \le \eta_1 \eta_2 / 4$ (so
  $\eta_1 \eta_2 - 2\varepsilon_f \ge \eta_1 \eta_2 / 2$).
- In Algorithm 1 line 1 (`\label{alg:iht}`, line 546), $\gamma > 1$ (rather than
  $\gamma \in (0, 1)$) ensures `\eqref{eq:stochprocnotacc}` has negative drift
  `(1 - ν) * (γ⁻¹ ^ 2 - 1) * δ ^ 2 < 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01413

/-! ### 1. Two-stage filtration and four-event conditional drift -/

section TwoStageFiltrationAndDrift

/-- A two-stage discrete-time filtration on $(\Omega, m_\Omega)$ recording the start-of-iteration
$\sigma$-algebra $\mathcal{F}_k$ (`start k`) and the intermediate $\sigma$-algebra
$\mathcal{F}_{k+1/2}$ (`mid k`) after sampling the gradient estimate $G_k$. -/
structure TwoStageFiltration {Ω : Type*} (mΩ : MeasurableSpace Ω) where
  /-- The start-of-iteration filtration $\mathcal{F}_k$. -/
  start : Filtration ℕ mΩ
  /-- The intermediate $\sigma$-algebra $\mathcal{F}_{k+1/2}$ after sampling the gradient model. -/
  mid : ℕ → MeasurableSpace Ω
  start_le_mid : ∀ k : ℕ, start k ≤ mid k
  mid_le_succ : ∀ k : ℕ, mid k ≤ start (k + 1)

lemma TwoStageFiltration.mid_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : TwoStageFiltration mΩ) (k : ℕ) : F.mid k ≤ mΩ :=
  (F.mid_le_succ k).trans (F.start.le (k + 1))

private lemma indicator_compl_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {s : Set Ω} (_hs : MeasurableSet s) :
    sᶜ.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] (fun ω ↦ 1 - s.indicator (fun _ ↦ (1 : ℝ)) ω) := by
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases hω : ω ∈ s
  · simp [hω]
  · simp [hω]

private lemma indicator_inter_eq_mul {Ω : Type*} (A B : Set Ω) :
    (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * B.indicator (fun _ ↦ (1 : ℝ)) ω := by
  ext ω
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

private lemma integrable_indicator_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator hs

/-- Tower-law probability lower bound for the joint accuracy event $A_k \cap B_k$:
if $\mathbb{P}(A_k \mid \mathcal{F}_k) \ge \theta$ and $\mathbb{P}(B_k \mid \mathcal{F}_{k+1/2})
\ge \beta$ almost surely, then $\mathbb{P}(A_k \cap B_k \mid \mathcal{F}_k) \ge \theta \beta$
almost surely. -/
theorem condExp_inter_indicator_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ) (k : ℕ)
    {A B : Set Ω} (hA : MeasurableSet[F.mid k] A) (hB : MeasurableSet[F.start (k + 1)] B)
    {θ β : ℝ} (hβ0 : 0 ≤ β)
    (hA_prob : (fun _ ↦ θ) ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | F.start k])
    (hB_prob : (fun _ ↦ β) ≤ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | F.mid k]) :
    (fun _ ↦ θ * β) ≤ᵐ[μ] μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | F.start k] := by
  have hAm : MeasurableSet A := F.mid_le k _ hA
  have hBm : MeasurableSet B := F.start.le (k + 1) _ hB
  have hABm : MeasurableSet (A ∩ B) := hAm.inter hBm
  have hindA_meas : StronglyMeasurable[F.mid k] (A.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hA
  have hindB_int : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ := integrable_indicator_one hBm
  have hindAB_int : Integrable ((A ∩ B).indicator (fun _ ↦ (1 : ℝ))) μ :=
    integrable_indicator_one hABm
  have hmul_eq : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * B.indicator (fun _ ↦ (1 : ℝ)) ω :=
    indicator_inter_eq_mul A B
  have hmul_int : Integrable
      (A.indicator (fun _ ↦ (1 : ℝ)) * B.indicator (fun _ ↦ (1 : ℝ))) μ := by
    change Integrable
      (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) μ
    rw [← hmul_eq]
    exact hindAB_int
  have hpull : μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | F.mid k] =ᵐ[μ]
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * μ[B.indicator (fun _ ↦ (1 : ℝ)) | F.mid k] ω := by
    rw [hmul_eq]
    exact condExp_mul_of_stronglyMeasurable_left hindA_meas hmul_int hindB_int
  have hmid_ge : (fun ω ↦ β * A.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | F.mid k] := by
    filter_upwards [hpull, hB_prob] with ω hω hBω
    rw [hω]
    have hA_nonneg : 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    calc β * A.indicator (fun _ ↦ (1 : ℝ)) ω
        = A.indicator (fun _ ↦ (1 : ℝ)) ω * β := mul_comm _ _
      _ ≤ A.indicator (fun _ ↦ (1 : ℝ)) ω * μ[B.indicator (fun _ ↦ (1 : ℝ)) | F.mid k] ω :=
          mul_le_mul_of_nonneg_left hBω hA_nonneg
  have htower : μ[μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | F.mid k] | F.start k] =ᵐ[μ]
      μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | F.start k] :=
    condExp_condExp_of_le (F.start_le_mid k) (F.mid_le k)
  have hβ_int : Integrable (fun ω ↦ β * A.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (integrable_indicator_one hAm).const_mul β
  have hmono := condExp_mono (m := F.start k) hβ_int integrable_condExp hmid_ge
  have hsmul : μ[fun ω ↦ β * A.indicator (fun _ ↦ (1 : ℝ)) ω | F.start k] =ᵐ[μ]
      fun ω ↦ β * μ[A.indicator (fun _ ↦ (1 : ℝ)) | F.start k] ω :=
    condExp_smul β (A.indicator (fun _ ↦ (1 : ℝ))) (F.start k)
  filter_upwards [hmono, htower, hsmul, hA_prob] with ω h1 h2 h3 h4
  rw [h2] at h1
  rw [h3] at h1
  calc θ * β = β * θ := mul_comm _ _
    _ ≤ β * μ[A.indicator (fun _ ↦ (1 : ℝ)) | F.start k] ω := mul_le_mul_of_nonneg_left h4 hβ0
    _ ≤ μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | F.start k] ω := h1

/-- Tower-law probability upper bound for the double-failure event $A_k^c \cap B_k^c$:
$\mathbb{P}(A_k^c \cap B_k^c \mid \mathcal{F}_k) \le (1 - \theta)(1 - \beta)$ almost surely. -/
theorem condExp_compl_inter_compl_indicator_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ) (k : ℕ)
    {A B : Set Ω} (hA : MeasurableSet[F.mid k] A) (hB : MeasurableSet[F.start (k + 1)] B)
    {θ β : ℝ} (hβ1 : β ≤ 1)
    (hA_prob : (fun _ ↦ θ) ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | F.start k])
    (hB_prob : (fun _ ↦ β) ≤ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | F.mid k]) :
    μ[(Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ)) | F.start k] ≤ᵐ[μ] fun _ ↦ (1 - θ) * (1 - β) := by
  have hAm : MeasurableSet A := F.mid_le k _ hA
  have hBm : MeasurableSet B := F.start.le (k + 1) _ hB
  have hAc : MeasurableSet[F.mid k] Aᶜ := hA.compl
  have hindA_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ := integrable_indicator_one hAm
  have hindB_int : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ := integrable_indicator_one hBm
  have hindAc_int : Integrable (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) μ :=
    integrable_indicator_one hAm.compl
  have hindBc_int : Integrable (Bᶜ.indicator (fun _ ↦ (1 : ℝ))) μ :=
    integrable_indicator_one hBm.compl
  have hind_mul : (Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) ω :=
    indicator_inter_eq_mul Aᶜ Bᶜ
  have hind_AcBc_int : Integrable ((Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ))) μ :=
    integrable_indicator_one (hAm.compl.inter hBm.compl)
  have hmul_c_int : Integrable
      (Aᶜ.indicator (fun _ ↦ (1 : ℝ)) * Bᶜ.indicator (fun _ ↦ (1 : ℝ))) μ := by
    change Integrable
      (fun ω ↦ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) μ
    rw [← hind_mul]
    exact hind_AcBc_int
  have hB_compl_prob : μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | F.mid k] ≤ᵐ[μ] fun _ ↦ 1 - β := by
    have heq : Bᶜ.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ]
        (fun _ ↦ (1 : ℝ)) - B.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [indicator_compl_ae_eq (μ := μ) hBm] with ω hω; exact hω
    have hce := condExp_congr_ae (m := F.mid k) heq
    have hsub := condExp_sub (m := F.mid k) (integrable_const (1 : ℝ)) hindB_int
    have hc := condExp_const (μ := μ) (F.mid_le k) (1 : ℝ)
    filter_upwards [hce, hsub, hB_prob] with ω h1 h2 h3
    rw [h1, h2, Pi.sub_apply, hc]
    linarith
  have hA_compl_prob : μ[Aᶜ.indicator (fun _ ↦ (1 : ℝ)) | F.start k] ≤ᵐ[μ] fun _ ↦ 1 - θ := by
    have heq : Aᶜ.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ]
        (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [indicator_compl_ae_eq (μ := μ) hAm] with ω hω; exact hω
    have hce := condExp_congr_ae (m := F.start k) heq
    have hsub := condExp_sub (m := F.start k) (integrable_const (1 : ℝ)) hindA_int
    have hc := condExp_const (μ := μ) (F.start.le k) (1 : ℝ)
    filter_upwards [hce, hsub, hA_prob] with ω h1 h2 h3
    rw [h1, h2, Pi.sub_apply, hc]
    linarith
  have hpull : μ[(Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ)) | F.mid k] =ᵐ[μ]
      fun ω ↦ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | F.mid k] ω := by
    rw [hind_mul]
    exact condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator hAc)
      hmul_c_int hindBc_int
  have hmid_le : μ[(Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ)) | F.mid k] ≤ᵐ[μ]
      fun ω ↦ (1 - β) * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hpull, hB_compl_prob] with ω hω hBω
    rw [hω]
    have hAc_nonneg : 0 ≤ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    calc Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | F.mid k] ω
        ≤ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * (1 - β) := mul_le_mul_of_nonneg_left hBω hAc_nonneg
      _ = (1 - β) * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := mul_comm _ _
  have htower : μ[μ[(Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ)) | F.mid k] | F.start k] =ᵐ[μ]
      μ[(Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ)) | F.start k] :=
    condExp_condExp_of_le (F.start_le_mid k) (F.mid_le k)
  have hmono :=
    condExp_mono (m := F.start k) integrable_condExp (hindAc_int.const_mul (1 - β)) hmid_le
  have hsmul : μ[fun ω ↦ (1 - β) * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω | F.start k] =ᵐ[μ]
      fun ω ↦ (1 - β) * μ[Aᶜ.indicator (fun _ ↦ (1 : ℝ)) | F.start k] ω :=
    condExp_smul (1 - β) (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) (F.start k)
  filter_upwards [hmono, htower, hsmul, hA_compl_prob] with ω h1 h2 h3 h4
  rw [h2] at h1
  rw [h3] at h1
  calc μ[(Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ)) | F.start k] ω
      ≤ (1 - β) * μ[Aᶜ.indicator (fun _ ↦ (1 : ℝ)) | F.start k] ω := h1
    _ ≤ (1 - β) * (1 - θ) := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hβ1)
    _ = (1 - θ) * (1 - β) := mul_comm _ _

/-- **Four-event conditional drift inequality**: combines pathwise bounds on $A_k \cap B_k$,
$(A_k \cap B_k^c) \cup (A_k^c \cap B_k)$, and $A_k^c \cap B_k^c$ with $\mathcal{F}_k$-measurable
nonnegative coefficients `dGood`, `dMid`, `dBad` (`dMid ≤ dGood`) into the conditional drift
upper bound
$\mathbb{E}[W \mid \mathcal{F}_k] \le -\theta \beta \, d_{\mathrm{good}} -
(\theta(1-\beta) + (1-\theta)\beta)\, d_{\mathrm{mid}} + (1-\theta)(1-\beta)\, d_{\mathrm{bad}}$.
-/
theorem condExp_drift_four_event_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ) (k : ℕ)
    {A B : Set Ω} (hA : MeasurableSet[F.mid k] A) (hB : MeasurableSet[F.start (k + 1)] B)
    {θ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hA_prob : (fun _ ↦ θ) ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | F.start k])
    (hB_prob : (fun _ ↦ β) ≤ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | F.mid k])
    {W dGood dMid dBad : Ω → ℝ}
    (hW_int : Integrable W μ)
    (hdG_meas : StronglyMeasurable[F.start k] dGood)
    (hdM_meas : StronglyMeasurable[F.start k] dMid)
    (hdB_meas : StronglyMeasurable[F.start k] dBad)
    (hdG_int : Integrable dGood μ) (hdM_int : Integrable dMid μ) (hdB_int : Integrable dBad μ)
    (hdM_nonneg : ∀ ω, 0 ≤ dMid ω) (hdM_le_hdG : ∀ ω, dMid ω ≤ dGood ω)
    (hdB_nonneg : ∀ ω, 0 ≤ dBad ω)
    (h_good : ∀ ω, ω ∈ A → ω ∈ B → W ω ≤ -dGood ω)
    (h_mid₁ : ∀ ω, ω ∈ A → ω ∉ B → W ω ≤ -dMid ω)
    (h_mid₂ : ∀ ω, ω ∉ A → ω ∈ B → W ω ≤ -dMid ω)
    (h_bad : ∀ ω, ω ∉ A → ω ∉ B → W ω ≤ dBad ω) :
    μ[W | F.start k] ≤ᵐ[μ] fun ω ↦
      -(θ * β) * dGood ω - (θ * (1 - β) + (1 - θ) * β) * dMid ω +
        (1 - θ) * (1 - β) * dBad ω := by
  have hAm : MeasurableSet A := F.mid_le k _ hA
  have hBm : MeasurableSet B := F.start.le (k + 1) _ hB
  have hABm : MeasurableSet (A ∩ B) := hAm.inter hBm
  have hAcBcm : MeasurableSet (Aᶜ ∩ Bᶜ) := hAm.compl.inter hBm.compl
  let iAB : Ω → ℝ := (A ∩ B).indicator (fun _ ↦ (1 : ℝ))
  let iBad : Ω → ℝ := (Aᶜ ∩ Bᶜ).indicator (fun _ ↦ (1 : ℝ))
  let g1 : Ω → ℝ := fun ω ↦ (dGood ω - dMid ω) * iAB ω
  let g2 : Ω → ℝ := fun ω ↦ (dBad ω + dMid ω) * iBad ω
  have h_pw : W ≤ᵐ[μ] fun ω ↦ -dMid ω - g1 ω + g2 ω := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hAω : ω ∈ A <;> by_cases hBω : ω ∈ B
    · have hi1 : iAB ω = 1 := by simp [iAB, hAω, hBω]
      have hi2 : iBad ω = 0 := by simp [iBad, hAω]
      have hg := h_good ω hAω hBω
      dsimp only [g1, g2]
      rw [hi1, hi2]
      linarith
    · have hi1 : iAB ω = 0 := by simp [iAB, hBω]
      have hi2 : iBad ω = 0 := by simp [iBad, hAω]
      have hm := h_mid₁ ω hAω hBω
      dsimp only [g1, g2]
      rw [hi1, hi2]
      linarith
    · have hi1 : iAB ω = 0 := by simp [iAB, hAω]
      have hi2 : iBad ω = 0 := by simp [iBad, hBω]
      have hm := h_mid₂ ω hAω hBω
      dsimp only [g1, g2]
      rw [hi1, hi2]
      linarith
    · have hi1 : iAB ω = 0 := by simp [iAB, hAω]
      have hi2 : iBad ω = 1 := by simp [iBad, hAω, hBω]
      have hb := h_bad ω hAω hBω
      dsimp only [g1, g2]
      rw [hi1, hi2]
      linarith
  have hg1_int : Integrable g1 μ := by
    have hmul : Integrable (fun ω ↦ iAB ω * (dGood - dMid) ω) μ :=
      (hdG_int.sub hdM_int).bdd_mul (c := (1 : ℝ))
        ((stronglyMeasurable_const.indicator hABm).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ A ∩ B <;> simp [iAB, hω])
    simpa only [g1, Pi.sub_apply, mul_comm] using hmul
  have hg2_int : Integrable g2 μ := by
    have hmul : Integrable (fun ω ↦ iBad ω * (dBad + dMid) ω) μ :=
      (hdB_int.add hdM_int).bdd_mul (c := (1 : ℝ))
        ((stronglyMeasurable_const.indicator hAcBcm).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ Aᶜ ∩ Bᶜ <;> simp [iBad, hω])
    simpa only [g2, Pi.add_apply, mul_comm] using hmul
  have hrhs_int : Integrable (fun ω ↦ -dMid ω - g1 ω + g2 ω) μ :=
    (hdM_int.neg.sub hg1_int).add hg2_int
  have hmono := condExp_mono (m := F.start k) hW_int hrhs_int h_pw
  have hadd := condExp_add (hdM_int.neg.sub hg1_int) hg2_int (F.start k)
  have hsub := condExp_sub hdM_int.neg hg1_int (F.start k)
  have hneg := condExp_neg (μ := μ) dMid (F.start k)
  have hmid_ce := condExp_of_stronglyMeasurable (F.start.le k) hdM_meas hdM_int
  have hpull1 : μ[g1 | F.start k] =ᵐ[μ] fun ω ↦ (dGood ω - dMid ω) * μ[iAB | F.start k] ω :=
    condExp_mul_of_stronglyMeasurable_left (hdG_meas.sub hdM_meas) hg1_int
      (integrable_indicator_one hABm)
  have hpull2 : μ[g2 | F.start k] =ᵐ[μ] fun ω ↦ (dBad ω + dMid ω) * μ[iBad | F.start k] ω :=
    condExp_mul_of_stronglyMeasurable_left (hdB_meas.add hdM_meas) hg2_int
      (integrable_indicator_one hAcBcm)
  have hAB_prob := condExp_inter_indicator_ge F k hA hB hβ0 hA_prob hB_prob
  have hBad_prob := condExp_compl_inter_compl_indicator_le F k hA hB hβ1 hA_prob hB_prob
  filter_upwards [hmono, hadd, hsub, hneg, hpull1, hpull2, hAB_prob, hBad_prob]
    with ω hWω ha hs hn hp1 hp2 hABω hBadω
  have hneg_ω : μ[-dMid | F.start k] ω = -dMid ω := by rw [hn, Pi.neg_apply, hmid_ce]
  have hce_eq : μ[fun ω ↦ -dMid ω - g1 ω + g2 ω | F.start k] ω =
      -dMid ω - (dGood ω - dMid ω) * μ[iAB | F.start k] ω +
        (dBad ω + dMid ω) * μ[iBad | F.start k] ω := by
    have hpi : (fun ω ↦ -dMid ω - g1 ω + g2 ω) = (-dMid - g1) + g2 := rfl
    rw [hpi, ha, Pi.add_apply, hs, Pi.sub_apply, hneg_ω, hp1, hp2]
  have h1 : (dGood ω - dMid ω) * (θ * β) ≤ (dGood ω - dMid ω) * μ[iAB | F.start k] ω :=
    mul_le_mul_of_nonneg_left hABω (sub_nonneg.mpr (hdM_le_hdG ω))
  have h2 : (dBad ω + dMid ω) * μ[iBad | F.start k] ω ≤
      (dBad ω + dMid ω) * ((1 - θ) * (1 - β)) :=
    mul_le_mul_of_nonneg_left hBadω (add_nonneg (hdB_nonneg ω) (hdM_nonneg ω))
  have hid : -dMid ω - (dGood ω - dMid ω) * (θ * β) +
      (dBad ω + dMid ω) * ((1 - θ) * (1 - β)) =
      -(θ * β) * dGood ω - (θ * (1 - β) + (1 - θ) * β) * dMid ω +
        (1 - θ) * (1 - β) * dBad ω := by ring
  linarith [hWω, hce_eq, h1, h2, hid]

end TwoStageFiltrationAndDrift

/-! ### 2. Unified subspace first-order accuracy and probabilistic accuracy (Assumption 1) -/

section AccuracyAndAssumption1

/-- Unified subspace first-order accuracy condition for the support-preserving subspace-clipped
step: $\|P_I(\nabla f(x) - g)\| \le \kappa_g \delta$ and, for all $y$ agreeing with $x$
outside $I$ with $\|y - x\| \le \delta$,
$|f(y) - f(x) - \langle g, y - x \rangle| \le \kappa_f' \|y - x\| \delta$. -/
def IsSubspaceFirstOrderAccurate {n : ℕ} (κf' κg δ : ℝ) (I : Finset (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x g : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖subspaceProj I (gradient f x - g)‖ ≤ κg * δ ∧
    ∀ y : EuclideanSpace ℝ (Fin n), (∀ i ∉ I, y i = x i) → ‖y - x‖ ≤ δ →
      |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf' * ‖y - x‖ * δ

lemma isSubspaceFirstOrderAccurate_def {n : ℕ} (κf' κg δ : ℝ) (I : Finset (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x g : EuclideanSpace ℝ (Fin n)) :
    IsSubspaceFirstOrderAccurate κf' κg δ I f x g =
      (‖subspaceProj I (gradient f x - g)‖ ≤ κg * δ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i ∉ I, y i = x i) → ‖y - x‖ ≤ δ →
          |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf' * ‖y - x‖ * δ) := by rfl

@[grind =]
lemma isSubspaceFirstOrderAccurate_iff {n : ℕ} {κf' κg δ : ℝ} {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)} :
    IsSubspaceFirstOrderAccurate κf' κg δ I f x g ↔
      ‖subspaceProj I (gradient f x - g)‖ ≤ κg * δ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i ∉ I, y i = x i) → ‖y - x‖ ≤ δ →
          |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf' * ‖y - x‖ * δ := by rfl

lemma isSubspaceFirstOrderAccurate_of_isModelAccurate {n : ℕ} {κf κg δ δmax : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 ≤ δ) (hδmax : δ ≤ δmax) (hκf : 0 ≤ κf)
    (hM : IsModelAccurate κf κg δ I f x g) :
    IsSubspaceFirstOrderAccurate (κf * δmax) κg δ I f x g := by
  refine ⟨?_, fun y _ hy ↦ ?_⟩
  · have hx0 : ‖subspaceProj I (x - x)‖ ≤ δ := by simpa using hδ
    exact norm_subspaceProj_gradient_sub_le_of_isModelAccurate hM hx0
  · have hyI : ‖subspaceProj I (y - x)‖ ≤ δ := (norm_subspaceProj_le I (y - x)).trans hy
    calc |f y - f x - ⟪g, y - x⟫_ℝ|
        ≤ κf * ‖y - x‖ * δ ^ 2 := (isModelAccurate_iff.mp hM y hyI).2
      _ = (κf * δ) * ‖y - x‖ * δ := by ring
      _ ≤ (κf * δmax) * ‖y - x‖ * δ := by gcongr

lemma isSubspaceFirstOrderAccurate_of_isFirstOrderAccurate {n : ℕ} {κf κg δ : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 ≤ δ) (hFO : IsFirstOrderAccurate κf κg δ f x g) :
    IsSubspaceFirstOrderAccurate κf κg δ I f x g := by
  refine ⟨?_, fun y _ hy ↦ (isFirstOrderAccurate_iff.mp hFO y (by linarith)).2⟩
  have h0 := (isFirstOrderAccurate_iff.mp hFO x (by simpa using mul_nonneg zero_le_two hδ)).1
  exact (norm_subspaceProj_le I _).trans h0

/-- Assumption 1 (unified subspace form): the indicator events of $\varepsilon_f$-accurate
function estimates and $(\kappa_f', \kappa_g)$-$\delta_k$ subspace first-order accuracy have
conditional probabilities at least $\beta$ and $\theta$ given $\mathcal{F}_{k+1/2}$ and
$\mathcal{F}_k$, respectively. -/
def HasProbabilisticSubspaceAccuracy {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (μ : Measure Ω) (F : TwoStageFiltration mΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (Δ : ℕ → Ω → ℝ)
    (I : ℕ → Ω → Finset (Fin n)) (F0 Fs : ℕ → Ω → ℝ)
    (α θ β εf κf' κg : ℝ) : Prop :=
  ∀ k : ℕ,
    MeasurableSet[F.mid k]
      {ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω) f (X k ω) (G k ω)} ∧
    MeasurableSet[F.start (k + 1)]
      {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
        (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)} ∧
    ((fun _ ↦ θ) ≤ᵐ[μ] μ[{ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω)
      f (X k ω) (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) | F.start k]) ∧
    ((fun _ ↦ β) ≤ᵐ[μ] μ[{ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
      (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)}.indicator
      (fun _ ↦ (1 : ℝ)) | F.mid k])

lemma hasProbabilisticSubspaceAccuracy_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (μ : Measure Ω) (F : TwoStageFiltration mΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (Δ : ℕ → Ω → ℝ)
    (I : ℕ → Ω → Finset (Fin n)) (F0 Fs : ℕ → Ω → ℝ)
    (α θ β εf κf' κg : ℝ) :
    HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg =
      ∀ k : ℕ,
        MeasurableSet[F.mid k]
          {ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω) f (X k ω) (G k ω)} ∧
        MeasurableSet[F.start (k + 1)]
          {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
            (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)} ∧
        ((fun _ ↦ θ) ≤ᵐ[μ] μ[{ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω)
          f (X k ω) (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) | F.start k]) ∧
        ((fun _ ↦ β) ≤ᵐ[μ] μ[{ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
          (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)}.indicator
          (fun _ ↦ (1 : ℝ)) | F.mid k]) := by rfl

/-- Assumption 1 (smooth-compatible first-order form): conditional probabilities $\theta$ for
`IsFirstOrderAccurate` and $\beta$ for `IsFuncEstimateAccurate`. -/
def HasProbabilisticFirstOrderAccuracy {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (μ : Measure Ω) (F : TwoStageFiltration mΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (Δ : ℕ → Ω → ℝ)
    (I : ℕ → Ω → Finset (Fin n)) (F0 Fs : ℕ → Ω → ℝ)
    (α θ β εf κf κg : ℝ) : Prop :=
  ∀ k : ℕ,
    MeasurableSet[F.mid k]
      {ω | IsFirstOrderAccurate κf κg (Δ k ω) f (X k ω) (G k ω)} ∧
    MeasurableSet[F.start (k + 1)]
      {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
        (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)} ∧
    ((fun _ ↦ θ) ≤ᵐ[μ] μ[{ω | IsFirstOrderAccurate κf κg (Δ k ω)
      f (X k ω) (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) | F.start k]) ∧
    ((fun _ ↦ β) ≤ᵐ[μ] μ[{ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
      (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)}.indicator
      (fun _ ↦ (1 : ℝ)) | F.mid k])

lemma hasProbabilisticFirstOrderAccuracy_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (μ : Measure Ω) (F : TwoStageFiltration mΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (Δ : ℕ → Ω → ℝ)
    (I : ℕ → Ω → Finset (Fin n)) (F0 Fs : ℕ → Ω → ℝ)
    (α θ β εf κf κg : ℝ) :
    HasProbabilisticFirstOrderAccuracy μ F f X G Δ I F0 Fs α θ β εf κf κg =
      ∀ k : ℕ,
        MeasurableSet[F.mid k]
          {ω | IsFirstOrderAccurate κf κg (Δ k ω) f (X k ω) (G k ω)} ∧
        MeasurableSet[F.start (k + 1)]
          {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
            (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)} ∧
        ((fun _ ↦ θ) ≤ᵐ[μ] μ[{ω | IsFirstOrderAccurate κf κg (Δ k ω)
          f (X k ω) (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) | F.start k]) ∧
        ((fun _ ↦ β) ≤ᵐ[μ] μ[{ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
          (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)}.indicator
          (fun _ ↦ (1 : ℝ)) | F.mid k]) := by rfl

/-- Measurable-set helper for the subspace first-order accuracy event under `F.mid k`. -/
lemma measurableSet_isSubspaceFirstOrderAccurate {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (F : TwoStageFiltration mΩ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → Ω → ℝ} {I : ℕ → Ω → Finset (Fin n)}
    {k : ℕ} (hX : StronglyMeasurable[F.start k] (X k))
    (hG : StronglyMeasurable[F.mid k] (G k))
    (hΔ : StronglyMeasurable[F.start k] (Δ k))
    (hI : Measurable[F.start k] (I k))
    (hf_cont : Continuous f) (hgrad_cont : Continuous (gradient f))
    (κf' κg : ℝ) :
    MeasurableSet[F.mid k]
      {ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω) f (X k ω) (G k ω)} := by
  let mMid := F.mid k
  have hX_m : Measurable[mMid] (X k) := hX.measurable.mono (F.start_le_mid k) le_rfl
  have hG_m : Measurable[mMid] (G k) := hG.measurable
  have hΔ_m : Measurable[mMid] (Δ k) := hΔ.measurable.mono (F.start_le_mid k) le_rfl
  have hI_m : Measurable[mMid] (I k) := hI.mono (F.start_le_mid k) le_rfl
  have hgrad_cond : MeasurableSet[mMid]
      {ω | ‖subspaceProj (I k ω) (gradient f (X k ω) - G k ω)‖ ≤ κg * Δ k ω} := by
    have hnorm_meas : Measurable[mMid]
        (fun ω ↦ ‖subspaceProj (I k ω) (gradient f (X k ω) - G k ω)‖) := by
      have hsub : ∀ ω, ‖subspaceProj (I k ω) (gradient f (X k ω) - G k ω)‖ =
          Real.sqrt (∑ i ∈ I k ω, (gradient f (X k ω) i - G k ω i) ^ 2) := by
        intro ω
        have hsq := norm_subspaceProj_sq (I k ω) (gradient f (X k ω) - G k ω)
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        simp [PiLp.sub_apply]
      simp_rw [hsub]
      refine Measurable.sqrt ?_
      have hfin : (fun ω ↦ ∑ i ∈ I k ω, (gradient f (X k ω) i - G k ω i) ^ 2) =
          fun ω ↦ ∑ i : Fin n, if i ∈ I k ω then (gradient f (X k ω) i - G k ω i) ^ 2 else 0 := by
        ext ω; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hfin]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hi_set : MeasurableSet[mMid] {ω | i ∈ I k ω} := by
        have : {ω | i ∈ I k ω} = (I k) ⁻¹' {S : Finset (Fin n) | i ∈ S} := rfl
        rw [this]
        exact hI_m (MeasurableSet.of_discrete)
      have hcoord : Measurable[mMid] (fun ω ↦ (gradient f (X k ω) i - G k ω i) ^ 2) := by
        have hg1 : Measurable[mMid] (fun ω ↦ gradient f (X k ω) i) :=
          (PiLp.continuous_apply 2 _ i).measurable.comp (hgrad_cont.measurable.comp hX_m)
        have hg2 : Measurable[mMid] (fun ω ↦ G k ω i) :=
          (PiLp.continuous_apply 2 _ i).measurable.comp hG_m
        exact (hg1.sub hg2).pow_const 2
      exact hcoord.ite hi_set measurable_const
    exact measurableSet_le hnorm_meas (measurable_const.mul hΔ_m)
  have htay_cond : MeasurableSet[mMid]
      {ω | ∀ y : EuclideanSpace ℝ (Fin n), (∀ i ∉ I k ω, y i = X k ω i) →
        ‖y - X k ω‖ ≤ Δ k ω → |f y - f (X k ω) - ⟪G k ω, y - X k ω⟫_ℝ| ≤
          κf' * ‖y - X k ω‖ * Δ k ω} := by
    have hset_eq :
        {ω | ∀ y : EuclideanSpace ℝ (Fin n), (∀ i ∉ I k ω, y i = X k ω i) →
          ‖y - X k ω‖ ≤ Δ k ω → |f y - f (X k ω) - ⟪G k ω, y - X k ω⟫_ℝ| ≤
            κf' * ‖y - X k ω‖ * Δ k ω} =
        ⋂ S : Finset (Fin n), {ω | I k ω = S}ᶜ ∪
          {ω | ∀ d : EuclideanSpace ℝ (Fin n), (∀ i ∉ S, d i = 0) →
            ‖d‖ ≤ Δ k ω → |f (X k ω + d) - f (X k ω) - ⟪G k ω, d⟫_ℝ| ≤
              κf' * ‖d‖ * Δ k ω} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro h S
        by_cases hIS : I k ω = S
        · right; intro d hd hnorm
          have hy := h (X k ω + d) (fun i hi ↦ by simp [hd i (hIS ▸ hi)]) (by simpa using hnorm)
          simpa using hy
        · left; exact hIS
      · intro h y hy hnorm
        have hS := (h (I k ω)).resolve_left (fun hc ↦ hc rfl)
        have hd := hS (y - X k ω) (fun i hi ↦ by simp [hy i hi]) hnorm
        simpa using hd
    rw [hset_eq]
    refine MeasurableSet.iInter fun S ↦ ?_
    refine (hI_m (measurableSet_singleton S)).compl.union ?_
    let B_S : Set (EuclideanSpace ℝ (Fin n)) := {v | (∀ i ∉ S, v i = 0) ∧ ‖v‖ ≤ 1}
    have hBS_closed : IsClosed B_S := by
      have hEq : B_S =
          (⋂ i ∈ Sᶜ, {v : EuclideanSpace ℝ (Fin n) | v i = 0}) ∩
            {v : EuclideanSpace ℝ (Fin n) | ‖v‖ ≤ 1} := by
        ext v; simp [B_S]
      rw [hEq]
      exact (isClosed_biInter fun i _ ↦
        isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).inter
        (isClosed_le continuous_norm continuous_const)
    have hBS_sep : TopologicalSpace.SeparableSpace B_S := inferInstance
    obtain ⟨U, hU_count, hU_dense⟩ := TopologicalSpace.exists_countable_dense B_S
    let ψ : Ω → EuclideanSpace ℝ (Fin n) → ℝ := fun ω v ↦
      |f (X k ω + Δ k ω • v) - f (X k ω) - ⟪G k ω, Δ k ω • v⟫_ℝ| - κf' * ‖Δ k ω • v‖ * Δ k ω
    have hψ_cont : ∀ ω, Continuous (ψ ω) := fun ω ↦ by
      have hsm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ Δ k ω • v) :=
        continuous_id.const_smul (Δ k ω)
      have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ X k ω + Δ k ω • v) :=
        continuous_const.add hsm
      have h2 : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
          |f (X k ω + Δ k ω • v) - f (X k ω) - ⟪G k ω, Δ k ω • v⟫_ℝ|) :=
        (((hf_cont.comp h1).sub continuous_const).sub
          (continuous_const.inner hsm)).abs
      exact h2.sub ((continuous_const.mul hsm.norm).mul continuous_const)
    have hdense_eq :
        {ω | ∀ d : EuclideanSpace ℝ (Fin n), (∀ i ∉ S, d i = 0) →
          ‖d‖ ≤ Δ k ω → |f (X k ω + d) - f (X k ω) - ⟪G k ω, d⟫_ℝ| ≤
            κf' * ‖d‖ * Δ k ω} =
        {ω | Δ k ω < 0} ∪
          ({ω | 0 ≤ Δ k ω} ∩ ⋂ u ∈ U, {ω | ψ ω (u : EuclideanSpace ℝ (Fin n)) ≤ 0}) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h
        rcases lt_or_ge (Δ k ω) 0 with hneg | hnonneg
        · exact Or.inl hneg
        · right
          refine ⟨hnonneg, fun u _ ↦ ?_⟩
          have huB : (u : EuclideanSpace ℝ (Fin n)) ∈ B_S := u.2
          have hd_supp : ∀ i ∉ S, (Δ k ω • (u : EuclideanSpace ℝ (Fin n))) i = 0 := fun i hi ↦ by
            simp [huB.1 i hi]
          have hd_norm : ‖Δ k ω • (u : EuclideanSpace ℝ (Fin n))‖ ≤ Δ k ω := by
            rw [norm_smul, Real.norm_of_nonneg hnonneg]
            exact mul_le_of_le_one_right hnonneg huB.2
          exact sub_nonpos.mpr (h (Δ k ω • (u : EuclideanSpace ℝ (Fin n))) hd_supp hd_norm)
      · rintro (hneg | ⟨hnonneg, huU⟩) d hd_supp hd_norm
        · exact absurd (le_trans (norm_nonneg d) hd_norm) (not_le.mpr hneg)
        · rcases hnonneg.eq_or_lt with hzero | hpos
          · have hd0 : d = 0 := norm_le_zero_iff.mp (hzero ▸ hd_norm)
            simp [hd0, ← hzero]
          · have hv_mem : (Δ k ω)⁻¹ • d ∈ B_S := by
              refine ⟨fun i hi ↦ by simp [hd_supp i hi], ?_⟩
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
              exact (inv_mul_le_one₀ hpos).mpr hd_norm
            have hclosed_sub : IsClosed {u : B_S | ψ ω (u : EuclideanSpace ℝ (Fin n)) ≤ 0} :=
              isClosed_le ((hψ_cont ω).comp continuous_subtype_val) continuous_const
            have h_all : ∀ u : B_S, ψ ω (u : EuclideanSpace ℝ (Fin n)) ≤ 0 := fun u ↦ by
              have hcl : U ⊆ {v : B_S | ψ ω (v : EuclideanSpace ℝ (Fin n)) ≤ 0} :=
                fun v hv ↦ huU v hv
              have hmem : u ∈ closure U := hU_dense.closure_eq ▸ Set.mem_univ u
              exact (hclosed_sub.closure_subset_iff.mpr hcl) hmem
            have hspec := h_all ⟨(Δ k ω)⁻¹ • d, hv_mem⟩
            have hsmul : Δ k ω • ((Δ k ω)⁻¹ • d) = d := by
              rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
            dsimp only [ψ] at hspec
            rw [hsmul] at hspec
            exact sub_nonpos.mp hspec
    rw [hdense_eq]
    refine (measurableSet_lt hΔ_m measurable_const).union ?_
    refine (measurableSet_le measurable_const hΔ_m).inter ?_
    refine MeasurableSet.biInter hU_count fun u _ ↦ ?_
    have hX_shift : Measurable[mMid] (fun ω ↦ X k ω + Δ k ω • (u : EuclideanSpace ℝ (Fin n))) :=
      hX_m.add (hΔ_m.smul_const (u : EuclideanSpace ℝ (Fin n)))
    have hinner_m : Measurable[mMid] (fun ω ↦ ⟪G k ω, Δ k ω • (u : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
      continuous_inner.measurable.comp
        (hG_m.prodMk (hΔ_m.smul_const (u : EuclideanSpace ℝ (Fin n))))
    have hnorm_m : Measurable[mMid] (fun ω ↦ ‖Δ k ω • (u : EuclideanSpace ℝ (Fin n))‖) :=
      continuous_norm.measurable.comp (hΔ_m.smul_const (u : EuclideanSpace ℝ (Fin n)))
    have hψ_m : Measurable[mMid] (fun ω ↦ ψ ω (u : EuclideanSpace ℝ (Fin n))) :=
      (continuous_abs.measurable.comp
        (((hf_cont.measurable.comp hX_shift).sub (hf_cont.measurable.comp hX_m)).sub
          hinner_m)).sub ((measurable_const.mul hnorm_m).mul hΔ_m)
    exact measurableSet_le hψ_m measurable_const
  exact hgrad_cond.inter htay_cond

/-- Measurable-set helper for the $\varepsilon_f$-accurate function-estimate event under
`F.start (k + 1)`. -/
lemma measurableSet_isFuncEstimateAccurate {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (F : TwoStageFiltration mΩ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {k : ℕ}
    (hX : StronglyMeasurable[F.start k] (X k))
    (hG : StronglyMeasurable[F.mid k] (G k))
    (hΔ : StronglyMeasurable[F.start k] (Δ k))
    (hI : Measurable[F.start k] (I k))
    (hF0 : StronglyMeasurable[F.start (k + 1)] (F0 k))
    (hFs : StronglyMeasurable[F.start (k + 1)] (Fs k))
    (hf_cont : Continuous f) (α εf : ℝ) :
    MeasurableSet[F.start (k + 1)]
      {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
        (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)} := by
  let mNext := F.start (k + 1)
  have hle : F.start k ≤ mNext := (F.start_le_mid k).trans (F.mid_le_succ k)
  have hX_m : Measurable[mNext] (X k) := hX.measurable.mono hle le_rfl
  have hG_m : Measurable[mNext] (G k) := hG.measurable.mono (F.mid_le_succ k) le_rfl
  have hΔ_m : Measurable[mNext] (Δ k) := hΔ.measurable.mono hle le_rfl
  have hI_m : Measurable[mNext] (I k) := hI.mono hle le_rfl
  have hsub_m : Measurable[mNext] (fun ω ↦ subspaceProj (I k ω) (G k ω)) := by
    have hcoord : Measurable[mNext]
        (fun ω (i : Fin n) ↦ if i ∈ I k ω then G k ω i else 0) := by
      rw [measurable_pi_iff]
      intro i
      have hi_set : MeasurableSet[mNext] {ω | i ∈ I k ω} :=
        hI_m (MeasurableSet.of_discrete (s := {S : Finset (Fin n) | i ∈ S}))
      have hGi : Measurable[mNext] (fun ω ↦ G k ω i) :=
        (PiLp.continuous_apply 2 _ i).measurable.comp hG_m
      exact hGi.ite hi_set measurable_const
    have heq : (fun ω ↦ subspaceProj (I k ω) (G k ω)) =
        fun ω ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
          (fun i : Fin n ↦ if i ∈ I k ω then G k ω i else 0) := by
      ext ω i; simp [subspaceProj_apply]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp hcoord
  have hscale_m : Measurable[mNext]
      (fun ω ↦ clippedStepScale α (Δ k ω) (subspaceProj (I k ω) (G k ω))) := by
    by_cases hα : 0 < α
    · let E : Set Ω := {ω | subspaceProj (I k ω) (G k ω) ≠ 0}
      have hE : MeasurableSet[mNext] E :=
        hsub_m (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl
      have heq : (fun ω ↦ clippedStepScale α (Δ k ω) (subspaceProj (I k ω) (G k ω))) =
          fun ω ↦ if ω ∈ E then α * min 1 (Δ k ω / (α * ‖subspaceProj (I k ω) (G k ω)‖))
            else α := by
        ext ω
        rw [clippedStepScale_def]
        by_cases hω : ω ∈ E
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hα, hω⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hω h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hω),
            ite_eq_left_iff.mpr (fun h ↦ absurd hα.le h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hω)]
      rw [heq]
      have hmain : Measurable[mNext]
          (fun ω ↦ α * min 1 (Δ k ω / (α * ‖subspaceProj (I k ω) (G k ω)‖))) :=
        measurable_const.mul (measurable_const.min
          (hΔ_m.div (measurable_const.mul (continuous_norm.measurable.comp hsub_m))))
      exact hmain.ite hE measurable_const
    · have heq : (fun ω ↦ clippedStepScale α (Δ k ω) (subspaceProj (I k ω) (G k ω))) =
          fun _ ↦ if 0 ≤ α then α else 0 := by
        ext ω
        rw [clippedStepScale_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hα)]
      rw [heq]
      exact measurable_const
  have hxHat_m : Measurable[mNext]
      (fun ω ↦ subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) := by
    have hcoord : Measurable[mNext] (fun ω (i : Fin n) ↦
        if i ∈ I k ω then
          X k ω i - clippedStepScale α (Δ k ω) (subspaceProj (I k ω) (G k ω)) * G k ω i
        else 0) := by
      rw [measurable_pi_iff]
      intro i
      have hi_set : MeasurableSet[mNext] {ω | i ∈ I k ω} :=
        hI_m (MeasurableSet.of_discrete (s := {S : Finset (Fin n) | i ∈ S}))
      have hXi : Measurable[mNext] (fun ω ↦ X k ω i) :=
        (PiLp.continuous_apply 2 _ i).measurable.comp hX_m
      have hGi : Measurable[mNext] (fun ω ↦ G k ω i) :=
        (PiLp.continuous_apply 2 _ i).measurable.comp hG_m
      exact (hXi.sub (hscale_m.mul hGi)).ite hi_set measurable_const
    have heq : (fun ω ↦ subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) =
        fun ω ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i : Fin n ↦
          if i ∈ I k ω then
            X k ω i - clippedStepScale α (Δ k ω) (subspaceProj (I k ω) (G k ω)) * G k ω i
          else 0) := by
      ext ω i; simp [subspaceClippedTrialPoint_apply]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp hcoord
  have hrhs_m : Measurable[mNext] (fun ω ↦ εf * (Δ k ω) ^ 2) :=
    measurable_const.mul (hΔ_m.pow_const 2)
  have hc1 : MeasurableSet[mNext] {ω | |F0 k ω - f (X k ω)| ≤ εf * (Δ k ω) ^ 2} :=
    measurableSet_le
      (continuous_abs.measurable.comp (hF0.measurable.sub (hf_cont.measurable.comp hX_m)))
      hrhs_m
  have hc2 : MeasurableSet[mNext]
      {ω | |Fs k ω - f (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω))| ≤
        εf * (Δ k ω) ^ 2} :=
    measurableSet_le
      (continuous_abs.measurable.comp (hFs.measurable.sub (hf_cont.measurable.comp hxHat_m)))
      hrhs_m
  simpa only [isFuncEstimateAccurate_iff, Set.ofPred_and] using hc1.inter hc2

end AccuracyAndAssumption1

/-! ### 3. Iterate trajectory set, neighborhood, and bounded smoothness (Assumption 2) -/

section BoundedSmoothness

/-- The set $\mathcal{L}(x_0, \delta_{\max})$ of all iterates visited across time and realizations.
-/
def iterateSet {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range (fun p : ℕ × Ω ↦ X p.1 p.2)

lemma mem_iterateSet {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    X k ω ∈ iterateSet X :=
  ⟨(k, ω), rfl⟩

/-- The union of closed $\delta_{\max}$-balls around all iterates:
$\bar{\mathcal{L}}(x_0, \delta_{\max}) = \bigcup_{x \in \mathcal{L}(x_0, \delta_{\max})}
B(x, \delta_{\max})$. -/
noncomputable def iterateNeighborhood {Ω : Type*} {n : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (δmax : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ x ∈ iterateSet X, Metric.closedBall x δmax

lemma closedBall_subset_iterateNeighborhood {Ω : Type*} {n : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (δmax : ℝ) (k : ℕ) (ω : Ω) :
    Metric.closedBall (X k ω) δmax ⊆ iterateNeighborhood X δmax :=
  Set.subset_biUnion_of_mem (u := fun x ↦ Metric.closedBall x δmax) (mem_iterateSet X k ω)

/-- Assumption 2: `f` and `∇ f` are globally continuous, `f` is bounded on
`iterateSet X`, `f` is differentiable with `gradient f` on `iterateNeighborhood X δmax`, and both
`f` and `gradient f` are `L`-Lipschitz continuous on `iterateNeighborhood X δmax`. -/
def HasBoundedSmoothTrajectory {Ω : Type*} {n : ℕ} (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (δmax : ℝ) : Prop :=
  0 < L ∧ Continuous f ∧ Continuous (gradient f) ∧
    (∃ fBound : ℝ, ∀ x ∈ iterateSet X, |f x| ≤ fBound) ∧
    (∀ y ∈ iterateNeighborhood X δmax, HasGradientAt f (gradient f y) y) ∧
    LipschitzOnWith (Real.toNNReal L) f (iterateNeighborhood X δmax) ∧
    LipschitzOnWith (Real.toNNReal L) (gradient f) (iterateNeighborhood X δmax)

lemma hasBoundedSmoothTrajectory_def {Ω : Type*} {n : ℕ} (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (δmax : ℝ) :
    HasBoundedSmoothTrajectory L f X δmax =
      (0 < L ∧ Continuous f ∧ Continuous (gradient f) ∧
        (∃ fBound : ℝ, ∀ x ∈ iterateSet X, |f x| ≤ fBound) ∧
        (∀ y ∈ iterateNeighborhood X δmax, HasGradientAt f (gradient f y) y) ∧
        LipschitzOnWith (Real.toNNReal L) f (iterateNeighborhood X δmax) ∧
        LipschitzOnWith (Real.toNNReal L) (gradient f) (iterateNeighborhood X δmax)) := by rfl

lemma HasBoundedSmoothTrajectory.L_pos {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) : 0 < L := h.1

lemma HasBoundedSmoothTrajectory.continuous {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) : Continuous f := h.2.1

lemma HasBoundedSmoothTrajectory.continuous_grad {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) : Continuous (gradient f) := h.2.2.1

lemma HasBoundedSmoothTrajectory.hasGradientAt {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ iterateNeighborhood X δmax) :
    HasGradientAt f (gradient f y) y :=
  h.2.2.2.2.1 y hy

lemma HasBoundedSmoothTrajectory.lipschitzOn_f {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) :
    LipschitzOnWith (Real.toNNReal L) f (iterateNeighborhood X δmax) :=
  h.2.2.2.2.2.1

lemma HasBoundedSmoothTrajectory.lipschitzOn_grad {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) :
    LipschitzOnWith (Real.toNNReal L) (gradient f) (iterateNeighborhood X δmax) :=
  h.2.2.2.2.2.2

lemma HasBoundedSmoothTrajectory.exists_bound {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) :
    ∃ fBound : ℝ, 0 ≤ fBound ∧ ∀ k ω, |f (X k ω)| ≤ fBound := by
  obtain ⟨B, hB⟩ := h.2.2.2.1
  rcases isEmpty_or_nonempty Ω with hEmp | hNE
  · exact ⟨0, le_rfl, fun _ ω ↦ hEmp.elim ω⟩
  · obtain ⟨ω₀⟩ := hNE
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (X 0 ω₀) (mem_iterateSet X 0 ω₀))
    exact ⟨B, hB0, fun k ω ↦ hB (X k ω) (mem_iterateSet X k ω)⟩

private lemma HasBoundedSmoothTrajectory.hasHolderGradOn_closedBall {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) (k : ℕ) (ω : Ω) :
    Optimization.HasHolderGradOn 1 L f (gradient f) (Metric.closedBall (X k ω) δmax) := by
  have hsub := closedBall_subset_iterateNeighborhood X δmax k ω
  refine ⟨zero_le_one, le_rfl, h.L_pos.le,
    fun y hy ↦ (h.2.2.2.2.1 y (hsub hy)).hasFDerivAt, fun u hu v hv ↦ ?_⟩
  have hlip := (h.2.2.2.2.2.2.mono hsub).dist_le_mul v hv u hu
  simpa [dist_eq_norm, Real.coe_toNNReal L h.L_pos.le] using hlip

/-- Quadratic Taylor upper bound on the closed $\delta_{\max}$-ball around any iterate `X k ω`
under `HasBoundedSmoothTrajectory`. -/
theorem HasBoundedSmoothTrajectory.taylor_upper_bound {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) (hδmax : 0 ≤ δmax) (k : ℕ) (ω : Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y - X k ω‖ ≤ δmax) :
    f y ≤ f (X k ω) + ⟪gradient f (X k ω), y - X k ω⟫_ℝ + (L / 2) * ‖y - X k ω‖ ^ 2 := by
  have hx_mem : X k ω ∈ Metric.closedBall (X k ω) δmax := Metric.mem_closedBall_self hδmax
  have hy_mem : y ∈ Metric.closedBall (X k ω) δmax := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hcurv := ((h.hasHolderGradOn_closedBall k ω).hasHolderCurvatureOn
    (convex_closedBall (X k ω) δmax)).apply_le hx_mem hy_mem
  have hrpow : ‖X k ω - y‖ ^ (1 + (1 : ℝ)) = ‖y - X k ω‖ ^ 2 := by
    rw [norm_sub_rev, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow] at hcurv
  linarith

/-- Subspace Taylor upper bound for a support-preserving step `y` agreeing with `X k ω` outside `I`
with `‖y - X k ω‖ ≤ δ ≤ δmax`:
$f(y) - f(X_k(\omega)) \le \|P_I(\nabla f(X_k(\omega)))\| \delta + \frac{L}{2} \delta^2$. -/
theorem HasBoundedSmoothTrajectory.subspace_taylor_upper_bound {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) {δ : ℝ} (hδ : 0 ≤ δ) (hδmax : δ ≤ δmax)
    (k : ℕ) (ω : Ω) (I : Finset (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hout : ∀ i ∉ I, y i = X k ω i) (hy : ‖y - X k ω‖ ≤ δ) :
    f y - f (X k ω) ≤
      ‖subspaceProj I (gradient f (X k ω))‖ * δ + (L / 2) * δ ^ 2 := by
  have hquad := h.taylor_upper_bound (hδ.trans hδmax) k ω (hy.trans hδmax)
  have hproj_eq : subspaceProj I (y - X k ω) = y - X k ω := by
    ext i; by_cases hi : i ∈ I <;> simp [hi, hout i]
  have hinner_eq : ⟪gradient f (X k ω), y - X k ω⟫_ℝ =
      ⟪subspaceProj I (gradient f (X k ω)), y - X k ω⟫_ℝ := by
    calc ⟪gradient f (X k ω), y - X k ω⟫_ℝ
        = ⟪gradient f (X k ω), subspaceProj I (y - X k ω)⟫_ℝ := by rw [hproj_eq]
      _ = ⟪subspaceProj I (gradient f (X k ω)), y - X k ω⟫_ℝ := by
          rw [inner_subspaceProj_right, inner_subspaceProj_left]
  have hlin : ⟪gradient f (X k ω), y - X k ω⟫_ℝ ≤
      ‖subspaceProj I (gradient f (X k ω))‖ * δ := by
    rw [hinner_eq]
    calc ⟪subspaceProj I (gradient f (X k ω)), y - X k ω⟫_ℝ
        ≤ ‖subspaceProj I (gradient f (X k ω))‖ * ‖y - X k ω‖ := real_inner_le_norm _ _
      _ ≤ ‖subspaceProj I (gradient f (X k ω))‖ * δ :=
          mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hquad_le : (L / 2) * ‖y - X k ω‖ ^ 2 ≤ (L / 2) * δ ^ 2 := by
    have hsq : ‖y - X k ω‖ ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hδ).mpr hy
    exact mul_le_mul_of_nonneg_left hsq (by linarith [h.L_pos])
  linarith

end BoundedSmoothness

/-! ### 4. Lyapunov potential and single-step drift inequalities -/

section LyapunovPotential

/-- Lyapunov potential $\Phi_k = \nu f(x_k) + (1 - \nu) \delta_k^2$ (`\eqref{eq:stochproc}`). -/
noncomputable def lyapunovPotential {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  ν * f x + (1 - ν) * δ ^ 2

lemma lyapunovPotential_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    lyapunovPotential f ν x δ = ν * f x + (1 - ν) * δ ^ 2 := by rfl

/-- Lower-bounded shifted Lyapunov potential $\nu (f(x) - f_{\mathrm{low}}) + (1 - \nu) \delta^2$,
which is nonnegative while having identical one-step differences to `lyapunovPotential`. -/
noncomputable def shiftedLyapunov {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  ν * (f x - fLow) + (1 - ν) * δ ^ 2

lemma shiftedLyapunov_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    shiftedLyapunov f fLow ν x δ = ν * (f x - fLow) + (1 - ν) * δ ^ 2 := by rfl

lemma shiftedLyapunov_sub_shiftedLyapunov {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fLow ν : ℝ) (x' x : EuclideanSpace ℝ (Fin n)) (δ' δ : ℝ) :
    shiftedLyapunov f fLow ν x' δ' - shiftedLyapunov f fLow ν x δ =
      lyapunovPotential f ν x' δ' - lyapunovPotential f ν x δ := by
  rw [shiftedLyapunov_def, shiftedLyapunov_def, lyapunovPotential_def, lyapunovPotential_def]
  ring

lemma shiftedLyapunov_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {fLow ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) {x : EuclideanSpace ℝ (Fin n)} (hx : fLow ≤ f x) (δ : ℝ) :
    0 ≤ shiftedLyapunov f fLow ν x δ := by
  rw [shiftedLyapunov_def]
  exact add_nonneg (mul_nonneg hν0 (sub_nonneg.mpr hx))
    (mul_nonneg (sub_nonneg.mpr hν1) (sq_nonneg δ))

/-- One-step potential difference on an accepted iteration (`\eqref{eq:stochprocacc}`):
$\Phi_{k+1} - \Phi_k \le \nu (f(\hat{x}) - f(x)) + (1 - \nu)(\gamma^2 - 1) \delta^2$. -/
theorem lyapunovPotential_sub_of_accepted {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {ν γ δ δmax : ℝ} (hν1 : ν ≤ 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδmax : 0 ≤ δmax)
    (x xHat : EuclideanSpace ℝ (Fin n)) :
    lyapunovPotential f ν (nextIterate x xHat true) (nextRadius γ δmax δ true) -
        lyapunovPotential f ν x δ ≤
      ν * (f xHat - f x) + (1 - ν) * (γ ^ 2 - 1) * δ ^ 2 := by
  rw [lyapunovPotential_def, lyapunovPotential_def, nextIterate_true, nextRadius_true]
  have hmin_nn : 0 ≤ min (γ * δ) δmax := le_min (mul_nonneg hγ hδ) hδmax
  have hmin_sq : min (γ * δ) δmax ^ 2 ≤ (γ * δ) ^ 2 :=
    (sq_le_sq₀ hmin_nn (mul_nonneg hγ hδ)).mpr (min_le_left _ _)
  have hmul : (1 - ν) * min (γ * δ) δmax ^ 2 ≤ (1 - ν) * (γ * δ) ^ 2 :=
    mul_le_mul_of_nonneg_left hmin_sq (sub_nonneg.mpr hν1)
  linarith

/-- One-step potential difference on a rejected iteration (`\eqref{eq:stochprocnotacc}`):
$\Phi_{k+1} - \Phi_k = (1 - \nu) (\gamma^{-2} - 1) \delta^2$. -/
theorem lyapunovPotential_sub_of_rejected {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ν γ δ δmax : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) :
    lyapunovPotential f ν (nextIterate x xHat false) (nextRadius γ δmax δ false) -
        lyapunovPotential f ν x δ =
      (1 - ν) * (γ⁻¹ ^ 2 - 1) * δ ^ 2 := by
  rw [lyapunovPotential_def, lyapunovPotential_def, nextIterate_false, nextRadius_false]
  ring

/-- Strict negativity of the one-step potential difference on a rejected iteration when
$\nu < 1$, $\gamma > 1$, and $\delta > 0$. -/
theorem lyapunovPotential_sub_of_rejected_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {ν γ δ δmax : ℝ} (hν1 : ν < 1) (hγ : 1 < γ) (hδ : 0 < δ)
    (x xHat : EuclideanSpace ℝ (Fin n)) :
    lyapunovPotential f ν (nextIterate x xHat false) (nextRadius γ δmax δ false) -
        lyapunovPotential f ν x δ < 0 := by
  rw [lyapunovPotential_sub_of_rejected]
  have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr (zero_lt_one.trans hγ)
  have hγ_inv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hneg : γ⁻¹ ^ 2 - 1 < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hν1) hneg) (sq_pos_of_pos hδ)

end LyapunovPotential

end Papers.arxiv_2409_01413
