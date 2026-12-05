module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_15930.HigherOrderExtensions
public import «Papers».arxiv_2411_15930.LocalizedGronwall

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.Stopping

/-!
# Multi-Channel Component Itô Process Calculus and Unlocalized Coupled Grönwall Engine

Provides the algebraic, stopping-time, and unlocalized $L^p$ running-supremum Grönwall calculus for
finite coordinate families of `IsComponentMultiItoProcess` processes driven by $m$ filtered
Brownian channels (`SDE_analysis.tex:478-490`) in Michael B. Giles, *Strong convergence of path
sensitivities* (`arXiv:2411.15930v1`):
1. Projections, initial-value evaluation, subtraction, increment representations, and stopped
   indistinguishability for `IsComponentMultiItoProcess`.
2. Finite-sum measurability, integrability, and $L^p$-convexity helpers across arbitrary finite
   index types `ι`.
3. Unlocalized coupled $m$-channel $L^p$ running-supremum Grönwall inequality
   `unlocalized_multiItoSystem_rpow_sSup_sub_le`.

## Main declarations

* `Papers.«arxiv-2411.15930».IsComponentMultiItoProcess.zero_ae_eq`,
  `Papers.«arxiv-2411.15930».IsComponentMultiItoProcess.sub`,
  `Papers.«arxiv-2411.15930».IsComponentMultiItoProcess.sub_ae_eq`.
* `Papers.«arxiv-2411.15930».multiGronwallBound`,
  `Papers.«arxiv-2411.15930».multiGronwallBound_nonneg`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.1 (`SDE_analysis.tex:478-490`): coupled $d$-dimensional state, $d \times r$ Jacobian
    sensitivity, and $d \times r \times r$ Hessian sensitivity multi-channel Itô calculus.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Finite-sum induction helpers -/

section FinsetHelpers

theorem continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integrable_sum_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integral_sum_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem lintegral_sum_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem aemeasurable_sum_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem memLp_sum_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {q : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun ω : Ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = fun _ ↦ (0 : ℝ) := by ext; simp
    rw [hz]; exact memLp_const (0 : ℝ)
  | insert a s ha ih =>
    have hhead := hf a (Finset.mem_insert_self a s)
    have htail := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert hhead.add htail using 1
    ext ω; simp [Finset.sum_insert ha]

theorem rpow_fintype_sum_le {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ α : ι, 0 ≤ f α) {p : ℝ} (hp : 1 ≤ p) :
    (∑ α : ι, f α) ^ p ≤ (max 1 (Fintype.card ι : ℝ)) ^ (p - 1) * ∑ α : ι, f α ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, Real.zero_rpow hp0.ne']
  · have h1 := rpow_sum_le (Finset.univ : Finset ι) hne (fun α _ ↦ hf α) hp
    have hcard_ge : (1 : ℝ) ≤ ((Finset.univ : Finset ι).card : ℝ) := by
      exact_mod_cast hne.card_pos
    rw [Finset.card_univ] at h1 hcard_ge
    rwa [max_eq_right hcard_ge]

end FinsetHelpers

/-! ### Multi-channel component Itô process calculus and stopping-time indistinguishability -/

section MultiItoCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Initial $\mathcal{F}_0$-strong measurability of an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.stronglyMeasurable_init {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) : StronglyMeasurable[ℱ 0] X₀ := hX.1

/-- Initial $L^2(P)$ integrability of an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.memLp_init {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) : MemLp X₀ 2 P := hX.2.1

/-- `BrownianIntegrable` drift of an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.brownianIntegrable_drift {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) : BrownianIntegrable ℱ P a := hX.2.2.1

/-- Channelwise `BrownianIntegrable` diffusion of an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.brownianIntegrable_diffusion {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) (l : Fin m) :
    BrownianIntegrable ℱ P (b l) := hX.2.2.2.1 l

/-- Strong $\mathcal{F}$-adaptedness of an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.stronglyAdapted {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) : StronglyAdapted ℱ X := hX.2.2.2.2.1

/-- Almost-sure sample-path continuity of an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.ae_continuous {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.2.2.2.2.2.1

/-- Pointwise-in-time `P`-a.e. integral equation of an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.ae_eq {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) (t : ℝ≥0) :
    X t =ᵐ[P] fun ω ↦
      X₀ ω + (∫ s, a s ω ∂(timeMeasure t)) + ∑ l : Fin m, (hW l).itoIntegral (b l) t ω :=
  hX.2.2.2.2.2.2 t

/-- Explicit canonical version of a scalar Itô process driven by $m$ Brownian channels,
$X_t(\omega) = X_0(\omega) + \int_0^t a_s(\omega)\,ds +
\sum_{l=1}^m \int_0^t b_l(s,\omega)\,dW_l(s)$. -/
def multiItoProcess {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (X₀ : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : Fin m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ ω + (∫ s, a s ω ∂(timeMeasure t)) + ∑ l : Fin m, (hW l).itoIntegral (b l) t ω

theorem isComponentMultiItoProcess_multiItoProcess [IsProbabilityMeasure P]
    {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P)
    (ha : BrownianIntegrable ℱ P a) (hb : ∀ l : Fin m, BrownianIntegrable ℱ P (b l)) :
    IsComponentMultiItoProcess hW X₀ a b (multiItoProcess hW X₀ a b) := by
  have hadap : StronglyAdapted ℱ (multiItoProcess hW X₀ a b) := by
    intro t
    have h1 : StronglyMeasurable[ℱ t] X₀ := hX₀.mono (ℱ.mono bot_le)
    have h2 : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s, a s ω ∂(timeMeasure t)) := by
      have heq : (fun ω ↦ ∫ s, a s ω ∂(timeMeasure t)) =
          fun ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume := by
        ext ω; rw [timeMeasure_def, nnvolume_def]
      rw [heq]
      exact (isStronglyPredictable_integral_Ioc ha.isStronglyPredictable).stronglyAdapted t
    have h3 : StronglyMeasurable[ℱ t]
        (fun ω ↦ ∑ l : Fin m, (hW l).itoIntegral (b l) t ω) := by
      have hsum := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin m)) fun l _ ↦
        ((hW l).isStronglyPredictable_itoIntegral (hc l) (hb l)).stronglyAdapted t
      have heq : (∑ l ∈ (Finset.univ : Finset (Fin m)), fun ω ↦ (hW l).itoIntegral (b l) t ω) =
          fun ω ↦ ∑ l : Fin m, (hW l).itoIntegral (b l) t ω := by ext ω; simp
      change StronglyMeasurable[ℱ t] _; rw [← heq]; exact hsum
    exact (h1.add h2).add h3
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiItoProcess hW X₀ a b t ω) := by
    filter_upwards [ha.locallyBrownianIntegrable.ae_integrableOn,
      ae_all_iff.mpr fun l : Fin m ↦ (hW l).ae_continuous_itoIntegral (hc l) (hb l)] with
      ω haω hcI
    have hdr : Continuous (fun t : ℝ≥0 ↦ ∫ s, a s ω ∂(timeMeasure t)) := by
      have heq : (fun t : ℝ≥0 ↦ ∫ s, a s ω ∂(timeMeasure t)) =
          fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume := by
        ext t; rw [timeMeasure_def, nnvolume_def]
      rw [heq]; exact continuous_integral_Ioc_of_forall_integrable haω
    exact (continuous_const.add hdr).add (continuous_sum_finset Finset.univ fun l _ ↦ hcI l)
  exact ⟨hX₀, hX₀₂, ha, hb, hadap, hcont, fun _ ↦ .of_forall fun _ ↦ rfl⟩

private lemma indist_of_ae_continuous_and_ae_eq {X Y : ℝ≥0 → Ω → ℝ}
    (hcX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hcY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (heq : ∀ t : ℝ≥0, X t =ᵐ[P] Y t) : X ≡ᵐ[P] Y := by
  filter_upwards [hcX, hcY, ae_all_iff.mpr fun q : ℚ ↦ heq (Real.toNNReal q)] with
    ω hXω hYω hq t
  by_contra hne
  have hpos : 0 < |X t ω - Y t ω| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((hXω.sub hYω).continuousAt (x := t)) (|X t ω - Y t ω| / 2) (half_pos hpos)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
  have hq_nn : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg t).trans hq1.le
  have hdist : dist (Real.toNNReal q) t < δ := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_nonneg (by linarith)]
    linarith
  have hclose := hδ hdist
  rw [Real.dist_eq] at hclose
  simp only [Pi.sub_apply, hq q, sub_self, zero_sub, abs_neg] at hclose
  linarith

private lemma IsComponentMultiItoProcess.indist_multiItoProcess [IsProbabilityMeasure P]
    {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) :
    X ≡ᵐ[P] multiItoProcess hW X₀ a b :=
  indist_of_ae_continuous_and_ae_eq hX.ae_continuous
    (isComponentMultiItoProcess_multiItoProcess hW hc hX.stronglyMeasurable_init hX.memLp_init
      hX.brownianIntegrable_drift hX.brownianIntegrable_diffusion).ae_continuous
    hX.ae_eq

/-- Initial-time evaluation `X 0 =ᵐ[P] X₀` for an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.zero_ae_eq
    {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) : X 0 =ᵐ[P] X₀ := by
  filter_upwards [hX.ae_eq 0, ae_all_iff.mpr fun l : Fin m ↦
    (hW l).itoIntegral_zero_ae_eq (hc l) (hX.brownianIntegrable_diffusion l)] with ω h0 hI
  have htm0 : timeMeasure 0 = 0 := by simp [timeMeasure_def]
  rw [h0, htm0, integral_zero_measure, add_zero]
  simp [hI]

/-- Subtraction of two `IsComponentMultiItoProcess` processes over the same Brownian channels. -/
theorem IsComponentMultiItoProcess.sub [IsProbabilityMeasure P]
    {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ Y₀ : Ω → ℝ} {a₁ a₂ : ℝ≥0 → Ω → ℝ} {b₁ b₂ : Fin m → ℝ≥0 → Ω → ℝ}
    {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a₁ b₁ X)
    (hY : IsComponentMultiItoProcess hW Y₀ a₂ b₂ Y) :
    IsComponentMultiItoProcess hW (X₀ - Y₀) (a₁ - a₂) (fun l ↦ b₁ l - b₂ l) (X - Y) := by
  refine ⟨hX.stronglyMeasurable_init.sub hY.stronglyMeasurable_init,
    hX.memLp_init.sub hY.memLp_init,
    hX.brownianIntegrable_drift.sub hY.brownianIntegrable_drift,
    fun l ↦ (hX.brownianIntegrable_diffusion l).sub (hY.brownianIntegrable_diffusion l),
    fun t ↦ (hX.stronglyAdapted t).sub (hY.stronglyAdapted t),
    (hX.ae_continuous.and hY.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2,
    fun t ↦ ?_⟩
  filter_upwards [hX.ae_eq t, hY.ae_eq t,
    ((hX.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ((hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ae_all_iff.mpr fun l : Fin m ↦
      ((hW l).itoIntegral_sub_indist (hc l) (hX.brownianIntegrable_diffusion l)
        (hY.brownianIntegrable_diffusion l)).ae_eq_eval t] with ω hXt hYt ha₁ ha₂ hI
  simp only [Pi.sub_apply] at hXt hYt ⊢
  have hint : (∫ s, (a₁ s ω - a₂ s ω) ∂(timeMeasure t)) =
      (∫ s, a₁ s ω ∂(timeMeasure t)) - ∫ s, a₂ s ω ∂(timeMeasure t) :=
    integral_sub ha₁ ha₂
  have hsum : (∑ l : Fin m, (hW l).itoIntegral (b₁ l - b₂ l) t ω) =
      (∑ l : Fin m, (hW l).itoIntegral (b₁ l) t ω) -
        ∑ l : Fin m, (hW l).itoIntegral (b₂ l) t ω := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ hI l
  rw [hXt, hYt, hint, hsum]
  ring

/-- Increment representation on $[t_0, s]$ for an `IsComponentMultiItoProcess`. -/
theorem IsComponentMultiItoProcess.sub_ae_eq [IsProbabilityMeasure P]
    {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    {hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X) {t₀ s : ℝ≥0} (hts : t₀ ≤ s) :
    X s - X t₀ =ᵐ[P] fun ω ↦
      (∫ u in Set.Ioc t₀ s, a u ω ∂nnvolume) +
        ∑ l : Fin m, ((hW l).itoIntegral (b l) s ω - (hW l).itoIntegral (b l) t₀ ω) := by
  filter_upwards [hX.ae_eq s, hX.ae_eq t₀,
    ((hX.brownianIntegrable_drift.memLp_timeMeasure s).integrable one_le_two).prod_left_ae] with
    ω hXs hXt₀ ha_int
  have ha_nn : IntegrableOn (fun u ↦ a u ω) (Set.Ioc 0 s) nnvolume := by
    rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
  have hdr : (∫ u, a u ω ∂(timeMeasure s)) - ∫ u, a u ω ∂(timeMeasure t₀) =
      ∫ u in Set.Ioc t₀ s, a u ω ∂nnvolume := by
    rw [timeMeasure_def, timeMeasure_def, ← nnvolume_def,
      ← Set.Ioc_union_Ioc_eq_Ioc zero_le hts,
      setIntegral_union
        (disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 t₀) (h2 : _ ∈ Set.Ioc t₀ s) ↦
          h1.2.not_gt h2.1)
        measurableSet_Ioc
        (ha_nn.mono_set (Set.Ioc_subset_Ioc_right hts))
        (ha_nn.mono_set (Set.Ioc_subset_Ioc zero_le le_rfl)),
      add_sub_cancel_left]
  have hsum : (∑ l : Fin m, (hW l).itoIntegral (b l) s ω) -
      (∑ l : Fin m, (hW l).itoIntegral (b l) t₀ ω) =
      ∑ l : Fin m, ((hW l).itoIntegral (b l) s ω - (hW l).itoIntegral (b l) t₀ ω) := by
    rw [Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]
  rw [hXs, hXt₀, ← hdr, ← hsum]
  ring

private lemma stopped_itoIntegral_indist
    {W_l : ℝ≥0 → Ω → ℝ} (hWl : IsFilteredPreBrownianReal ℱ W_l P)
    (hcl : ∀ᵐ ω ∂P, Continuous (fun t ↦ W_l t ω))
    {σ : ℝ≥0 → Ω → ℝ} (hσ : BrownianIntegrable ℱ P σ)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) :
    hWl.itoIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then σ s ω else 0) ≡ᵐ[P]
      MeasureTheory.stoppedProcess (hWl.itoIntegral σ) ρ := by
  have := (hWl.hasLaw_eval 0).isProbabilityMeasure
  let z0 : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  have hz0_sp : IsStronglyPredictable ℱ z0 := stronglyMeasurable_const
  have hz0_bi : BrownianIntegrable ℱ P z0 := ⟨hz0_sp, fun S ↦ by
    have : IsFiniteMeasure ((timeMeasure S).prod P) := by
      have : IsFiniteMeasure (timeMeasure S) := by
        rw [timeMeasure_def]; exact ⟨by
          rw [Measure.restrict_apply_univ, ← nnvolume_def, nnvolume_Ioc]
          exact ENNReal.coe_lt_top⟩
      infer_instance
    exact memLp_const (0 : ℝ)⟩
  have hI_ito : IsItoProcess ℱ W_l P (hWl.itoIntegral σ) z0 σ :=
    ⟨hWl, hcl, hWl.isStronglyPredictable_itoIntegral hcl hσ,
      hWl.ae_continuous_itoIntegral hcl hσ, hz0_sp,
      hz0_bi.locallyBrownianIntegrable.ae_integrableOn, hσ.locallyBrownianIntegrable,
      (hWl.itoIntegral_zero_ae_eq hcl hσ).and
        (hWl.localItoIntegral_eq_itoIntegral_indist hcl hσ) |>.mono fun ω ⟨h0, hloc⟩ t ↦ by
        simp [z0, h0, hloc t]⟩
  let σ_ρ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then σ s ω else 0
  have hσ_ρ : BrownianIntegrable ℱ P σ_ρ := hσ.ite_le hρ
  have hstop := hI_ito.stoppedProcess hρ
  filter_upwards [hstop.eq_indist, hWl.itoIntegral_zero_ae_eq hcl hσ,
    hWl.localItoIntegral_eq_itoIntegral_indist hcl hσ_ρ] with ω h1 h0 hloc t
  have h0' : MeasureTheory.stoppedProcess (hWl.itoIntegral σ) ρ 0 ω = 0 := by
    rw [MeasureTheory.stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
    exact h0
  have h1t := h1 t
  rw [h0', hloc t] at h1t
  simp only [z0, ite_self, integral_zero, zero_add] at h1t
  exact h1t.symm

theorem stopped_multiItoProcess_indist [IsProbabilityMeasure P]
    {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsComponentMultiItoProcess hW X₀ a b X)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) :
    multiItoProcess hW X₀
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then a s ω else 0)
        (fun l s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then b l s ω else 0) ≡ᵐ[P]
      MeasureTheory.stoppedProcess X ρ := by
  filter_upwards [hX.indist_multiItoProcess hc,
    ae_all_iff.mpr fun l : Fin m ↦
      stopped_itoIntegral_indist (hW l) (hc l) (hX.brownianIntegrable_diffusion l) hρ] with
    ω hind hI_stop t
  have hstop_X : MeasureTheory.stoppedProcess X ρ t ω =
      MeasureTheory.stoppedProcess (multiItoProcess hW X₀ a b) ρ t ω := by
    simp only [MeasureTheory.stoppedProcess]; exact hind _
  rw [hstop_X]
  dsimp only [multiItoProcess]
  have hdr_stop : (∫ s, (if (s : WithTop ℝ≥0) ≤ ρ ω then a s ω else 0) ∂(timeMeasure t)) =
      MeasureTheory.stoppedProcess (fun u ω' ↦ ∫ s, a s ω' ∂(timeMeasure u)) ρ t ω := by
    by_cases ht_le : (t : WithTop ℝ≥0) ≤ ρ ω
    · rw [MeasureTheory.stoppedProcess_eq_of_le ht_le]
      simp only [timeMeasure_def, ← nnvolume_def]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      exact ite_eq_left_iff.mpr fun hnot ↦
        absurd ((WithTop.coe_le_coe.mpr hs.2).trans ht_le) hnot
    · push Not at ht_le
      cases hρw : ρ ω with
      | top => exact absurd (hρw ▸ le_top) ht_le.not_ge
      | coe u =>
        have hut : u ≤ t := (WithTop.coe_lt_coe.mp (hρw ▸ ht_le)).le
        have hsp_u :
            MeasureTheory.stoppedProcess (fun r ω' ↦ ∫ s, a s ω' ∂(timeMeasure r)) ρ t ω =
              ∫ s, a s ω ∂(timeMeasure u) := by
          rw [MeasureTheory.stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hut),
            show (ρ ω).untopA = u by rw [hρw]; rfl]
        rw [hsp_u]
        simp only [timeMeasure_def, ← nnvolume_def]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        congr 1 with s
        by_cases hs : s ∈ Set.Ioc 0 t
        · rw [Set.indicator_of_mem hs]
          by_cases hsu : s ≤ u
          · have hsu' : (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hsu
            have hsu_mem : s ∈ Set.Ioc 0 u := ⟨hs.1, hsu⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsu' hn, Set.indicator_of_mem hsu_mem]
          · have hsu' : ¬ ((s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)) :=
              fun hle ↦ hsu (WithTop.coe_le_coe.mp hle)
            rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hsu',
              Set.indicator_of_notMem fun (hm : s ∈ Set.Ioc 0 u) ↦ hsu hm.2]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
            fun (hm : s ∈ Set.Ioc 0 u) ↦ hs ⟨hm.1, hm.2.trans hut⟩]
  rw [hdr_stop]
  have hsum_stop : (∑ l : Fin m,
      (hW l).itoIntegral (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ ρ ω' then b l s ω' else 0) t ω) =
      ∑ l : Fin m, MeasureTheory.stoppedProcess ((hW l).itoIntegral (b l)) ρ t ω :=
    Finset.sum_congr rfl fun l _ ↦ hI_stop l t
  rw [hsum_stop]
  simp only [MeasureTheory.stoppedProcess, multiItoProcess]

end MultiItoCalculus

/-! ### Unlocalized coupled multi-channel linear Itô Grönwall bound -/

section UnlocalizedMultiGronwall

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Rational grid point clamped to the compact interval $[t_0, t] \subseteq \mathbb{R}_{\ge 0}$. -/
def clampedRatVec (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

lemma clampedRatVec_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatVec t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

lemma exists_clampedRatVec_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatVec t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatVec t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatVec]
    rw [NNReal.coe_max, NNReal.coe_min, Real.coe_toNNReal']
    rcases le_total (q : ℝ) 0 with hq0 | hq0
    · have ht0 : (0 : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_nonneg t₀
      have ht' : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      rw [max_eq_right hq0, min_eq_right ht', min_eq_right (hq0.trans ht'),
        max_eq_left ht0, max_eq_left (hq0.trans ht0)]
    · rw [max_eq_left hq0]
  have hs_ge : (t₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1
  have hs_le : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
  rw [hr_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 : (s : ℝ) - δ < min (t : ℝ) (q : ℝ) := lt_min (by linarith) hq_gt
    linarith [le_max_right (t₀ : ℝ) (min (t : ℝ) (q : ℝ))]
  · have h2 : max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) < (s : ℝ) + δ :=
      max_lt (by linarith) ((min_le_right _ _).trans_lt hq_lt)
    linarith

lemma aestronglyMeasurable_sSup_Icc_vec {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_meas : ∀ s ∈ Set.Icc t₀ t, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) P := by
  have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) =ᵐ[P]
      fun ω ↦ ⨆ q : ℚ, Z (clampedRatVec t₀ t q) ω := by
    filter_upwards [hZ_cont] with ω hω
    have hbdd_q : BddAbove (Set.range fun q' : ℚ ↦ Z (clampedRatVec t₀ t q') ω) := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.image hω).bddAbove
      exact ⟨C, by rintro _ ⟨q', rfl⟩; exact hC ⟨_, clampedRatVec_mem_Icc ht q', rfl⟩⟩
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatVec_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      linarith [le_ciSup hbdd_q q]
    · exact ciSup_le fun q ↦ le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨clampedRatVec t₀ t q, clampedRatVec_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_meas (clampedRatVec t₀ t q) (clampedRatVec_mem_Icc ht q)).mono (ℱ.le _)).measurable

private lemma isFiniteMeasure_Ioc_vec (t₀ t : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩

private lemma brownianIntegrable_ite_Ioc_vec {Z : ℝ≥0 → Ω → ℝ}
    (hZ : BrownianIntegrable ℱ P Z) (t₀ t : ℝ≥0) :
    BrownianIntegrable ℱ P (fun s ω ↦ if t₀ < s ∧ s ≤ t then Z s ω else 0) := by
  have hp : IsStronglyPredictable ℱ (fun s ω ↦ if t₀ < s ∧ s ≤ t then Z s ω else 0) := by
    simpa only [Function.const_apply, WithTop.coe_lt_coe, WithTop.coe_le_coe] using
      hZ.isStronglyPredictable.ite_Ioc (isStoppingTime_const ℱ t₀) (isStoppingTime_const ℱ t)
  refine ⟨hp, fun S ↦ ((hZ.memLp S).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_))⟩
  dsimp [Function.uncurry]; split_ifs <;> simp

/-- Explicit Grönwall upper-bound function for a coupled $N$-coordinate, $m$-channel linear Itô
system (`SDE_analysis.tex:478-490`). -/
def multiGronwallBound (N m : ℕ) (p K_μ K_σ : ℝ) (t₀ T t : ℝ≥0) (c_μ c_σ : ℝ) : ℝ :=
  (4 : ℝ) ^ (p - 1) *
    (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * c_μ +
      (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
        ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * c_σ) *
    Real.exp ((4 : ℝ) ^ (p - 1) * (N : ℝ) * (max 1 (N : ℝ)) ^ (p - 1) *
      (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
        (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
          ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
      ((t : ℝ) - (t₀ : ℝ)))

theorem multiGronwallBound_nonneg {N m : ℕ} {p K_μ K_σ : ℝ} (hp : 2 ≤ p)
    (_hK_μ : 0 ≤ K_μ) (_hK_σ : 0 ≤ K_σ) {t₀ T t : ℝ≥0} (_ht₀T : t₀ ≤ T) (ht₀t : t₀ ≤ t)
    {c_μ c_σ : ℝ} (hc_μ : 0 ≤ c_μ) (hc_σ : 0 ≤ c_σ) :
    0 ≤ multiGronwallBound N m p K_μ K_σ t₀ T t c_μ c_σ := by
  dsimp [multiGronwallBound]
  have hbdg : 0 < brownianBdgConst p := brownianBdgConst_pos (one_lt_two.trans_le hp)
  have hdt : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀t)
  have hm1 : 0 < max 1 (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

theorem unlocalized_multiItoSystem_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : ι → Ω → ℝ} {μ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ α : ι, IsComponentMultiItoProcess hW (X₀ α) (μ α) (σ α) (X α))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    (hX_sup_lp : ∀ α : ι,
      MemLp (fun ω ↦ sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ T))
        (ENNReal.ofReal p) P)
    {A : ι → ℝ≥0 → Ω → ℝ} {B : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hA_int : ∀ α : ι,
      Integrable (fun z : ℝ≥0 × Ω ↦ |A α z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hB_int : ∀ (α : ι) (l : Fin m),
      Integrable (fun z : ℝ≥0 × Ω ↦ |B α l z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hμ_bound : ∀ α : ι, ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ α s ω| ≤ A α s ω + K_μ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ (α : ι) (l : Fin m), ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ α l s ω| ≤ B α l s ω +
        K_σ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s))
    {C_μ C_σ : ℝ≥0 → ℝ} (hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T))
    (hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T))
    (hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t) (hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t)
    (hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∑ α : ι, ∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t)
    (hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∑ α : ι, ∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t) :
    ∀ t ∈ Set.Icc t₀ T,
      ∑ α : ι, ∫ ω, (sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        multiGronwallBound (Fintype.card ι) m p K_μ K_σ t₀ T t (C_μ t) (C_σ t) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp2_ge : 1 ≤ p / 2 := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hbdg_pos : 0 < brownianBdgConst p := brownianBdgConst_pos (one_lt_two.trans_le hp)
  have hm1_pos : 0 < max 1 (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN1_pos : 0 < max 1 (Fintype.card ι : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M (α : ι) (t : ℝ≥0) (ω : Ω) : ℝ := sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ t)
  let φ (t : ℝ≥0) : ℝ := ∑ α : ι, ∫ ω, M α t ω ^ p ∂P
  have hM_nn (α : ι) : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc t₀ T, 0 ≤ M α t ω :=
    (hX α).ae_continuous.mono fun ω hω t ht ↦
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hM_mono (α : ι) : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ M α t ω) (Set.Icc t₀ T) :=
    (hX α).ae_continuous.mono fun ω hω t₁ ht₁ t₂ ht₂ h12 ↦
      csSup_le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨|X α t₀ ω - X α t₀ ω|, ⟨t₀, ⟨le_rfl, ht₁.1⟩, rfl⟩⟩
        (Set.image_mono (Set.Icc_subset_Icc_right h12))
  have hM_meas (α : ι) : ∀ t ∈ Set.Icc t₀ T, AEStronglyMeasurable (M α t) P := fun t ht ↦
    aestronglyMeasurable_sSup_Icc_vec ht.1
      (fun s hs ↦ (((hX α).stronglyAdapted s).sub
        (((hX α).stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      ((hX α).ae_continuous.mono fun _ hω ↦ (hω.sub continuous_const).abs)
  choose Xpred hXpred hind_X using fun α : ι ↦
    (hX α).stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hX α).ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  have hM_pred_meas (α : ι) : AEStronglyMeasurable
      (Function.uncurry (fun u ω ↦ M α (max t₀ u) ω ^ p)) ((timeMeasure T).prod P) := by
    have hXpred_m : Measurable (Function.uncurry (Xpred α)) :=
      ((hXpred α).mono ℱ.predictable_le_prod).measurable
    have heq_prod : Function.uncurry (fun u ω ↦ M α (max t₀ u) ω ^ p) =ᵐ[(timeMeasure T).prod P]
        fun z : ℝ≥0 × Ω ↦
          (⨆ q : ℚ, |Xpred α (clampedRatVec t₀ (max t₀ z.1) q) z.2 - Xpred α t₀ z.2|) ^ p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
          rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc :
          ∀ᵐ u ∂(timeMeasure T), u ∈ Set.Ioc 0 T),
        Measure.quasiMeasurePreserving_snd.ae (((hX α).ae_continuous).and (hind_X α))] with
        ⟨u, ω⟩ _ ⟨hω, hindω⟩
      dsimp only at hω hindω
      have hbdd_q : BddAbove
          (Set.range fun q' : ℚ ↦ |X α (clampedRatVec t₀ (max t₀ u) q') ω - X α t₀ ω|) := by
        obtain ⟨C, hC⟩ := (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        exact ⟨C, by rintro _ ⟨q', rfl⟩; exact hC ⟨_, clampedRatVec_mem_Icc (le_max_left _ _) q',
          rfl⟩⟩
      dsimp [Function.uncurry, M]; congr 1
      apply le_antisymm
      · refine csSup_le ⟨|X α t₀ ω - X α t₀ ω|, ⟨t₀, ⟨le_rfl, le_max_left _ _⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
          ((hω.sub (continuous_const (y := X α t₀ ω))).norm.continuousAt (x := s)) ε hε
        obtain ⟨q, hdist⟩ := exists_clampedRatVec_dist_lt hs hδ_pos
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        simp only [Pi.sub_apply, Real.norm_eq_abs] at hnear
        have hle_sup : |Xpred α (clampedRatVec t₀ (max t₀ u) q) ω - Xpred α t₀ ω| ≤
            ⨆ q' : ℚ, |Xpred α (clampedRatVec t₀ (max t₀ u) q') ω - Xpred α t₀ ω| := by
          simp_rw [hindω]; exact le_ciSup hbdd_q q
        simp_rw [hindω] at hle_sup ⊢; linarith
      · refine ciSup_le fun q ↦ ?_
        simp_rw [hindω]
        exact le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
          ⟨_, clampedRatVec_mem_Icc (le_max_left _ _) q, rfl⟩
    refine ((Measurable.iSup fun q : ℚ ↦ ?_).pow_const p).aestronglyMeasurable.congr heq_prod.symm
    have hm1 : Measurable (fun z : ℝ≥0 × Ω ↦ (clampedRatVec t₀ (max t₀ z.1) q, z.2)) :=
      Measurable.prodMk
        (measurable_const.max ((measurable_const.max measurable_fst).min measurable_const))
        measurable_snd
    have hm2 : Measurable (fun z : ℝ≥0 × Ω ↦ (t₀, z.2)) :=
      Measurable.prodMk measurable_const measurable_snd
    exact ((hXpred_m.comp hm1).sub (hXpred_m.comp hm2)).norm
  have hMT_pow_int (α : ι) : Integrable (fun ω ↦ M α T ω ^ p) P := by
    refine ((hX_sup_lp α).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [hM_nn α] with ω hω
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hω T ⟨ht₀T, le_rfl⟩)]
  have hMt_pow_int (α : ι) : ∀ t ∈ Set.Icc t₀ T, Integrable (fun ω ↦ M α t ω ^ p) P := by
    intro t ht
    refine (hMT_pow_int α).mono' (((hM_meas α t ht).aemeasurable.pow_const p).aestronglyMeasurable)
      ?_
    filter_upwards [hM_nn α, hM_mono α] with ω hnn hmono
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn t ht) p)]
    exact Real.rpow_le_rpow (hnn t ht) (hmono ht ⟨ht₀T, le_rfl⟩ ht.2) hp0.le
  have hφ_mono : MonotoneOn φ (Set.Icc t₀ T) := by
    intro t₁ ht₁ t₂ ht₂ h12
    refine Finset.sum_le_sum fun α _ ↦ integral_mono_ae (hMt_pow_int α t₁ ht₁)
      (hMt_pow_int α t₂ ht₂) ?_
    filter_upwards [hM_nn α, hM_mono α] with ω hnn hmono
    exact Real.rpow_le_rpow (hnn t₁ ht₁) (hmono ht₁ ht₂ h12) hp0.le
  have hsum_fubini {t : ℝ≥0} (htT : t ∈ Set.Icc t₀ T) :
      let M₀ : ι → ℝ≥0 → Ω → ℝ := fun β u ω ↦ max 0 (M β u ω)
      Integrable (Function.uncurry fun u ω ↦ ∑ β : ι, M₀ β u ω ^ p)
        ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) ∧
      (∫ ω, (∫ u in Set.Ioc t₀ t, (∑ β : ι, M₀ β u ω ^ p) ∂nnvolume) ∂P) ≤
        ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
    intro M₀
    have hfin_Ioc : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
      isFiniteMeasure_Ioc_vec t₀ t
    have hsub_m : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure T).prod P := by
      refine Measure.prod_mono ?_ le_rfl
      rw [timeMeasure_def]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le htT.2) (by rw [nnvolume_def])
    have hM₀_eq (β : ι) : ∀ᵐ ω ∂P, ∀ u ∈ Set.Icc t₀ T, M₀ β u ω = M β u ω :=
      (hM_nn β).mono fun ω hnn u hu ↦ max_eq_right (hnn u hu)
    have hβ_meas (β : ι) : AEStronglyMeasurable (Function.uncurry fun u ω ↦ M₀ β u ω ^ p)
        ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
      refine ((hM_pred_meas β).mono_measure hsub_m).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Ioc : ∀ᵐ u ∂(nnvolume.restrict (Set.Ioc t₀ t)),
            u ∈ Set.Ioc t₀ t),
        Measure.quasiMeasurePreserving_snd.ae (hM₀_eq β)] with ⟨u, ω⟩ hu heqω
      dsimp [Function.uncurry]
      rw [max_eq_right hu.1.le, heqω u ⟨hu.1.le, hu.2.trans htT.2⟩]
    have hsum_meas : AEStronglyMeasurable (Function.uncurry fun u ω ↦ ∑ β : ι, M₀ β u ω ^ p)
        ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
      have hm := Finset.aestronglyMeasurable_sum (Finset.univ : Finset ι) fun β _ ↦ hβ_meas β
      refine hm.congr (.of_forall fun ⟨u, ω⟩ ↦ ?_)
      simp [Function.uncurry]
    have hφ_int : IntegrableOn φ (Set.Ioc t₀ t) nnvolume := by
      have hφ_m : AEStronglyMeasurable φ (nnvolume.restrict (Set.Ioc t₀ t)) :=
        (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
          (hφ_mono.mono (Set.Ioc_subset_Icc_self.trans
            (Set.Icc_subset_Icc_right htT.2)))).aestronglyMeasurable
      refine Integrable.of_bound hφ_m (φ t) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
      have huT : u ∈ Set.Icc t₀ T := ⟨hu.1.le, hu.2.trans htT.2⟩
      have hφu_nn : 0 ≤ φ u := Finset.sum_nonneg fun β _ ↦
        integral_nonneg_of_ae ((hM_nn β).mono fun _ hnn ↦ Real.rpow_nonneg (hnn u huT) _)
      rw [Real.norm_of_nonneg hφu_nn]
      exact hφ_mono huT htT hu.2
    have hslice_int : ∀ u ∈ Set.Ioc t₀ t, Integrable (fun ω ↦ ∑ β : ι, M₀ β u ω ^ p) P := by
      intro u hu
      have huT : u ∈ Set.Icc t₀ T := ⟨hu.1.le, hu.2.trans htT.2⟩
      exact integrable_sum_finset Finset.univ fun β _ ↦
        (hMt_pow_int β u huT).congr ((hM₀_eq β).mono fun ω heq ↦ by simp [heq u huT])
    have hslice_eq : ∀ u ∈ Set.Ioc t₀ t, (∫ ω, (∑ β : ι, M₀ β u ω ^ p) ∂P) = φ u := by
      intro u hu
      have huT : u ∈ Set.Icc t₀ T := ⟨hu.1.le, hu.2.trans htT.2⟩
      rw [integral_sum_finset Finset.univ fun β _ ↦
        (hMt_pow_int β u huT).congr ((hM₀_eq β).mono fun ω heq ↦ by simp [heq u huT])]
      exact Finset.sum_congr rfl fun β _ ↦ integral_congr_ae
        ((hM₀_eq β).mono fun ω heq ↦ by simp [heq u huT])
    have hprod : Integrable (Function.uncurry fun u ω ↦ ∑ β : ι, M₀ β u ω ^ p)
        ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
      rw [integrable_prod_iff hsum_meas]
      refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hslice_int u hu, ?_⟩
      refine hφ_int.norm.mono' (hsum_meas.norm.integral_prod_right')
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
      have hnn_f : ∀ ω, 0 ≤ ∑ β : ι, M₀ β u ω ^ p := fun ω ↦
        Finset.sum_nonneg fun β _ ↦ Real.rpow_nonneg (le_max_left 0 _) _
      have hnorm_eq : (fun ω ↦ ‖(Function.uncurry fun r ω' ↦ ∑ β : ι, M₀ β r ω' ^ p) (u, ω)‖) =
          fun ω ↦ ∑ β : ι, M₀ β u ω ^ p := by
        ext ω; simp [Function.uncurry, Real.norm_of_nonneg (hnn_f ω)]
      rw [hnorm_eq, Real.norm_of_nonneg (integral_nonneg hnn_f), hslice_eq u hu]
      exact Real.le_norm_self (φ u)
    refine ⟨hprod, ?_⟩
    rw [← integral_integral_swap hprod]
    exact setIntegral_mono_ae_restrict hprod.integral_prod_left hφ_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ (hslice_eq u hu).le)
  intro t_target ht_target
  let N_card := Fintype.card ι
  let δ_target : ℝ := (4 : ℝ) ^ (p - 1) *
    (((t_target : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t_target +
      (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
        ((t_target : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t_target)
  let K_gron : ℝ := (4 : ℝ) ^ (p - 1) * (N_card : ℝ) * (max 1 (N_card : ℝ)) ^ (p - 1) *
    (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
      (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
        ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p)
  have hδ_nn : 0 ≤ δ_target := by
    dsimp [δ_target]
    have hdt : 0 ≤ (t_target : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_target.1)
    have h1 := hC_μ_nn t_target ht_target
    have h2 := hC_σ_nn t_target ht_target
    positivity
  have hK_nn : 0 ≤ K_gron := by
    dsimp [K_gron]
    have hdT : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
    positivity
  have hfour_eq : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) = (4 : ℝ) ^ (p - 1) := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  have hgron_step : ∀ t ∈ Set.Icc t₀ t_target,
      φ t ≤ δ_target + K_gron * ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
    intro t ht
    have htT : t ∈ Set.Icc t₀ T := ⟨ht.1, ht.2.trans ht_target.2⟩
    have hdt_nn : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
    have hdT_nn : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
    have hdt_le_dT : (t : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) - (t₀ : ℝ) :=
      sub_le_sub_right (NNReal.coe_le_coe.mpr htT.2) _
    have hdt_le_tt : (t : ℝ) - (t₀ : ℝ) ≤ (t_target : ℝ) - (t₀ : ℝ) :=
      sub_le_sub_right (NNReal.coe_le_coe.mpr ht.2) _
    let M₀ : ι → ℝ≥0 → Ω → ℝ := fun β u ω ↦ max 0 (M β u ω)
    have hM₀_eq (β : ι) : ∀ᵐ ω ∂P, ∀ u ∈ Set.Icc t₀ T, M₀ β u ω = M β u ω :=
      (hM_nn β).mono fun ω hnn u hu ↦ max_eq_right (hnn u hu)
    obtain ⟨hfub_int, hfub_le⟩ := hsum_fubini htT
    have hcoord_bound (α : ι) : ∫ ω, M α t ω ^ p ∂P ≤
        (4 : ℝ) ^ (p - 1) * ((t_target : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
          (∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P) +
        (4 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
          ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p * (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) +
        (4 : ℝ) ^ (p - 1) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
          ((t_target : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
          (∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
        (4 : ℝ) ^ (p - 1) * (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) *
          (max 1 (N_card : ℝ)) ^ (p - 1) * brownianBdgConst p *
          ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
          (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by
      let σ_loc (l : Fin m) : ℝ≥0 → Ω → ℝ :=
        fun s ω ↦ if t₀ < s ∧ s ≤ t then σ α l s ω else 0
      have hσ_loc_bi (l : Fin m) : BrownianIntegrable ℱ P (σ_loc l) :=
        brownianIntegrable_ite_Ioc_vec ((hX α).brownianIntegrable_diffusion l) t₀ t
      let D_α (ω : Ω) : ℝ := ∫ u in Set.Ioc t₀ t, |μ α u ω| ∂nnvolume
      let J_α (l : Fin m) (ω : Ω) : ℝ :=
        sSup ((fun r ↦ |(hW l).itoIntegral (σ_loc l) r ω|) '' Set.Icc 0 t)
      have hQ_dense : ∀ s ∈ Set.Icc t₀ t,
          X α s - X α t₀ =ᵐ[P] fun ω ↦
            (∫ u in Set.Ioc t₀ s, μ α u ω ∂nnvolume) +
              ∑ l : Fin m, (hW l).itoIntegral (σ_loc l) s ω := by
        intro s hs
        have hito_l (l : Fin m) : ∀ᵐ ω ∂P,
            (hW l).itoIntegral (σ_loc l) s ω =
              (hW l).itoIntegral (σ α l) s ω - (hW l).itoIntegral (σ α l) t₀ ω := by
          have hσ_t : BrownianIntegrable ℱ P (fun r ω ↦ if r ≤ t then σ α l r ω else 0) := by
            simpa only [Function.const_apply, WithTop.coe_le_coe] using
              ((hX α).brownianIntegrable_diffusion l).ite_le (isStoppingTime_const ℱ t)
          have hσ_t₀ : BrownianIntegrable ℱ P (fun r ω ↦ if r ≤ t₀ then σ α l r ω else 0) := by
            simpa only [Function.const_apply, WithTop.coe_le_coe] using
              ((hX α).brownianIntegrable_diffusion l).ite_le (isStoppingTime_const ℱ t₀)
          have hloc_eq : σ_loc l = (fun r ω ↦ if r ≤ t then σ α l r ω else 0) -
              (fun r ω ↦ if r ≤ t₀ then σ α l r ω else 0) := by
            ext r ω; dsimp [σ_loc, Pi.sub_apply]
            by_cases h0 : r ≤ t₀
            · simp [h0, h0.trans ht.1]
            · by_cases h1 : r ≤ t
              · simp [h0, h1, lt_of_not_ge h0]
              · simp [h0, h1]
          filter_upwards [((hW l).itoIntegral_sub_indist (hc l) hσ_t hσ_t₀).ae_eq_eval s,
            ((hW l).itoIntegral_indicator_Iic_indist (hc l)
              ((hX α).brownianIntegrable_diffusion l) t).ae_eq_eval s,
            ((hW l).itoIntegral_indicator_Iic_indist (hc l)
              ((hX α).brownianIntegrable_diffusion l) t₀).ae_eq_eval s] with ω hsub hit hit0
          have h1 : (hW l).itoIntegral (σ_loc l) s ω =
              (hW l).itoIntegral (fun r ω' ↦ if r ≤ t then σ α l r ω' else 0) s ω -
                (hW l).itoIntegral (fun r ω' ↦ if r ≤ t₀ then σ α l r ω' else 0) s ω := by
            rw [hloc_eq]; exact hsub
          have h2 : (hW l).itoIntegral (fun r ω' ↦ if r ≤ t then σ α l r ω' else 0) s ω =
              (hW l).itoIntegral (σ α l) s ω := by
            have h2' : _ = (hW l).itoIntegral (σ α l) (min s t) ω := hit
            rwa [min_eq_left hs.2] at h2'
          have h3 : (hW l).itoIntegral (fun r ω' ↦ if r ≤ t₀ then σ α l r ω' else 0) s ω =
              (hW l).itoIntegral (σ α l) t₀ ω := by
            have h3' : _ = (hW l).itoIntegral (σ α l) (min s t₀) ω := hit0
            rwa [min_eq_right hs.1] at h3'
          rw [h1, h2, h3]
        filter_upwards [(hX α).sub_ae_eq hs.1, ae_all_iff.mpr hito_l] with ω hsub hIl
        change X α s ω - X α t₀ ω = _
        have hsub' : X α s ω - X α t₀ ω = _ := hsub
        rw [hsub']
        congr 1
        exact Finset.sum_congr rfl fun l _ ↦ (hIl l).symm
      have hae_M_le : ∀ᵐ ω ∂P, 0 ≤ M α t ω ∧ M α t ω ≤ D_α ω + ∑ l : Fin m, J_α l ω := by
        filter_upwards [ae_all_iff.mpr fun q : ℚ ↦
            hQ_dense (clampedRatVec t₀ t q) (clampedRatVec_mem_Icc ht.1 q),
          (hX α).ae_continuous,
          ae_all_iff.mpr fun l : Fin m ↦ (hW l).ae_continuous_itoIntegral (hc l) (hσ_loc_bi l),
          (((hX α).brownianIntegrable_drift.memLp_timeMeasure t).integrable
            one_le_two).prod_left_ae,
          hM_nn α] with ω hQω hcX hcI hμ_intω hnnω
        refine ⟨hnnω t htT, csSup_le ⟨|X α t₀ ω - X α t₀ ω|, ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
          ((hcX.sub (continuous_const (y := X α t₀ ω))).norm.continuousAt (x := s)) ε hε
        obtain ⟨q, hdist⟩ := exists_clampedRatVec_dist_lt hs hδ_pos
        let r := clampedRatVec t₀ t q
        have hr_mem : r ∈ Set.Icc t₀ t := clampedRatVec_mem_Icc ht.1 q
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        simp only [Pi.sub_apply, Real.norm_eq_abs] at hnear
        have hμ_abs : IntegrableOn (fun u ↦ |μ α u ω|) (Set.Ioc t₀ t) nnvolume := by
          have h1 : IntegrableOn (fun u ↦ μ α u ω) (Set.Ioc 0 t) nnvolume := by
            rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
          exact (h1.mono_set (Set.Ioc_subset_Ioc_left zero_le)).norm.congr
            (.of_forall fun _ ↦ Real.norm_eq_abs _)
        have hdr_le : |∫ u in Set.Ioc t₀ r, μ α u ω ∂nnvolume| ≤ D_α ω := by
          calc |∫ u in Set.Ioc t₀ r, μ α u ω ∂nnvolume|
              ≤ ∫ u in Set.Ioc t₀ r, |μ α u ω| ∂nnvolume := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ μ α u ω)
            _ ≤ D_α ω := setIntegral_mono_set hμ_abs (.of_forall fun _ ↦ abs_nonneg _)
                (.of_forall fun _ hu ↦ Set.Ioc_subset_Ioc_right hr_mem.2 hu)
        have hdiff_le : |∑ l : Fin m, (hW l).itoIntegral (σ_loc l) r ω| ≤
            ∑ l : Fin m, J_α l ω :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦
            le_csSup (isCompact_Icc.image (hcI l).abs).bddAbove ⟨r, ⟨zero_le, hr_mem.2⟩, rfl⟩
        have hXr_le : |X α r ω - X α t₀ ω| ≤ D_α ω + ∑ l : Fin m, J_α l ω := by
          have hQr : X α r ω - X α t₀ ω = _ := hQω q
          rw [hQr]
          exact (abs_add_le _ _).trans (add_le_add hdr_le hdiff_le)
        linarith
      have hsub_m : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure T).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le htT.2) (by rw [nnvolume_def])
      have hD_bound : Integrable (fun ω ↦ D_α ω ^ p) P ∧
          ∫ ω, D_α ω ^ p ∂P ≤
            (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
              (∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P) +
            (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
              ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p *
              (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by
        have hD_meas : AEStronglyMeasurable D_α P := by
          have hμ_meas : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ |μ α z.1 z.2|)
              ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
            have hsub_t : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure t).prod P := by
              refine Measure.prod_mono ?_ le_rfl
              rw [timeMeasure_def]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) (by rw [nnvolume_def])
            exact (((hX α).brownianIntegrable_drift.memLp_timeMeasure t).aestronglyMeasurable.norm
              |>.mono_measure hsub_t).congr (.of_forall fun _ ↦ Real.norm_eq_abs _)
          exact hμ_meas.prod_swap.integral_prod_right'
        let R_D (ω : Ω) : ℝ :=
          (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
            (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) +
          (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
            ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p *
            (∫ s in Set.Ioc t₀ t, (∑ β : ι, M₀ β s ω ^ p) ∂nnvolume)
        have hRD_int : Integrable R_D P :=
          (((hA_int α).mono_measure hsub_m).integral_prod_right.const_mul _).add
            (hfub_int.integral_prod_right.const_mul _)
        have hpt_D : ∀ᵐ ω ∂P, D_α ω ^ p ≤ R_D ω := by
          filter_upwards [(((hX α).brownianIntegrable_drift.memLp_timeMeasure t).integrable
              one_le_two).prod_left_ae,
            (hA_int α).prod_left_ae, hfub_int.prod_left_ae, hμ_bound α,
            ae_all_iff.mpr hM_nn, ae_all_iff.mpr hM₀_eq] with
            ω hμω hAω hMsumω hμ_bω hnnω heqω
          have hμ_Ioc : IntegrableOn (fun s ↦ |μ α s ω|) (Set.Ioc t₀ t) nnvolume := by
            have h1 : IntegrableOn (fun s ↦ μ α s ω) (Set.Ioc 0 t) nnvolume := by
              rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
            exact (h1.mono_set (Set.Ioc_subset_Ioc_left zero_le)).norm.congr
              (.of_forall fun _ ↦ Real.norm_eq_abs _)
          have hA_Ioc : IntegrableOn (fun s ↦ |A α s ω| ^ p) (Set.Ioc t₀ t) nnvolume := by
            have h1 : IntegrableOn (fun s ↦ |A α s ω| ^ p) (Set.Ioc 0 T) nnvolume := by
              rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
            exact h1.mono_set (Set.Ioc_subset_Ioc zero_le htT.2)
          have hMsum_Ioc : IntegrableOn (fun s ↦ ∑ β : ι, M₀ β s ω ^ p)
              (Set.Ioc t₀ t) nnvolume := hMsumω
          let env (s : ℝ≥0) : ℝ :=
            (2 : ℝ) ^ (p - 1) * |A α s ω| ^ p +
              (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) * K_μ ^ p *
                ∑ β : ι, M₀ β s ω ^ p
          have henv_Ioc : IntegrableOn env (Set.Ioc t₀ t) nnvolume :=
            (hA_Ioc.const_mul _).add (hMsum_Ioc.const_mul _)
          have hpt_s : ∀ s ∈ Set.Ioc t₀ t, |μ α s ω| ^ p ≤ env s := by
            intro s hs
            have hsT : s ∈ Set.Ioc t₀ T := ⟨hs.1, hs.2.trans htT.2⟩
            have hs_icc : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans htT.2⟩
            have hsum_nn : 0 ≤ ∑ β : ι, M β s ω :=
              Finset.sum_nonneg fun β _ ↦ hnnω β s hs_icc
            have h1 : |μ α s ω| ≤ |A α s ω| + K_μ * ∑ β : ι, M β s ω :=
              (hμ_bω s hsT).trans (add_le_add_left (le_abs_self _) _)
            have h2 := (Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le).trans
              (rpow_add2_le (abs_nonneg _) (mul_nonneg hK_μ hsum_nn) hp1)
            rw [Real.mul_rpow hK_μ hsum_nn] at h2
            have h3 := rpow_fintype_sum_le (fun β ↦ hnnω β s hs_icc) hp1
            have h4 : (∑ β : ι, M β s ω ^ p) = ∑ β : ι, M₀ β s ω ^ p :=
              Finset.sum_congr rfl fun β _ ↦ by rw [heqω β s hs_icc]
            rw [h4] at h3
            dsimp [env, N_card]
            have hc2 : 0 ≤ (2 : ℝ) ^ (p - 1) * K_μ ^ p := by positivity
            linarith [mul_le_mul_of_nonneg_left h3 hc2]
          have hμp_Ioc : IntegrableOn (fun s ↦ |μ α s ω| ^ p) (Set.Ioc t₀ t) nnvolume := by
            refine henv_Ioc.mono'
              ((hμ_Ioc.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact hpt_s s hs
          have hj := rpow_integral_Ioc_le ht.1 hp1 hμ_Ioc.aestronglyMeasurable
            (by simpa only [IntegrableOn, abs_abs] using hμp_Ioc)
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hj
          simp only [abs_abs] at hj
          have hmono_int := setIntegral_mono_on hμp_Ioc henv_Ioc measurableSet_Ioc hpt_s
          have hint_env : ∫ s in Set.Ioc t₀ t, env s ∂nnvolume =
              (2 : ℝ) ^ (p - 1) * (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) +
              (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) * K_μ ^ p *
                (∫ s in Set.Ioc t₀ t, (∑ β : ι, M₀ β s ω ^ p) ∂nnvolume) := by
            dsimp [env]
            rw [integral_add (hA_Ioc.const_mul _) (hMsum_Ioc.const_mul _),
              integral_const_mul, integral_const_mul]
          dsimp [D_α, R_D]
          calc (∫ u in Set.Ioc t₀ t, |μ α u ω| ∂nnvolume) ^ p
              ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ∫ s in Set.Ioc t₀ t, env s ∂nnvolume :=
                hj.trans (mul_le_mul_of_nonneg_left hmono_int (Real.rpow_nonneg hdt_nn _))
            _ = R_D ω := by rw [hint_env]; ring
        have hD_int : Integrable (fun ω ↦ D_α ω ^ p) P := by
          refine hRD_int.mono' ((hD_meas.aemeasurable.pow_const p).aestronglyMeasurable) ?_
          filter_upwards [hpt_D] with ω hω
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)]
          exact hω
        refine ⟨hD_int, (integral_mono_ae hD_int hRD_int hpt_D).trans ?_⟩
        have hA_int_ω : Integrable (fun ω ↦ ∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) P :=
          ((hA_int α).mono_measure hsub_m).integral_prod_right
        have hM_int_ω :
            Integrable (fun ω ↦ ∫ s in Set.Ioc t₀ t, (∑ β : ι, M₀ β s ω ^ p) ∂nnvolume) P :=
          hfub_int.integral_prod_right
        dsimp [R_D]
        rw [integral_add (hA_int_ω.const_mul _) (hM_int_ω.const_mul _),
          integral_const_mul, integral_const_mul]
        refine add_le_add le_rfl ?_
        have hdt_pow : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) ≤ ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) :=
          Real.rpow_le_rpow hdt_nn hdt_le_dT (sub_nonneg.mpr hp1)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdt_pow (by positivity)) (Real.rpow_nonneg hK_μ _))
          hfub_le
          (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
            Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_left 0 _) _)
          (by positivity)
      have hJ_bound (l : Fin m) : Integrable (fun ω ↦ J_α l ω ^ p) P ∧
          ∫ ω, J_α l ω ^ p ∂P ≤
            brownianBdgConst p * (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
              (∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
            brownianBdgConst p * (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
              ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
              (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by
        let Q (ω : Ω) : ℝ := (∫ s in Set.Ioc 0 t, (σ_loc l s ω) ^ 2 ∂nnvolume) ^ (p / 2)
        have hQ_meas : AEStronglyMeasurable Q P := by
          have hsq_m := (((hσ_loc_bi l).memLp_timeMeasure t).integrable_sq.integral_prod_right)
            |>.aestronglyMeasurable
          have hsq_eq : ∀ ω, (∫ s in Set.Ioc 0 t, (σ_loc l s ω) ^ 2 ∂nnvolume) =
              ∫ s, (σ_loc l s ω) ^ 2 ∂(timeMeasure t) := fun _ ↦ by
            rw [timeMeasure_def, nnvolume_def]
          dsimp [Q]; simp_rw [hsq_eq]
          exact (hsq_m.aemeasurable.pow_const (p / 2)).aestronglyMeasurable
        let R_Q (ω : Ω) : ℝ :=
          (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
            (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) +
          (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
            (∫ s in Set.Ioc t₀ t, (∑ β : ι, M₀ β s ω ^ p) ∂nnvolume)
        have hRQ_int : Integrable R_Q P :=
          (((hB_int α l).mono_measure hsub_m).integral_prod_right.const_mul _).add
            (hfub_int.integral_prod_right.const_mul _)
        have hpt_Q : ∀ᵐ ω ∂P, Q ω ≤ R_Q ω := by
          filter_upwards [((hσ_loc_bi l).memLp_timeMeasure t).integrable_sq.prod_left_ae,
            (hB_int α l).prod_left_ae, hfub_int.prod_left_ae, hσ_bound α l,
            ae_all_iff.mpr hM_nn, ae_all_iff.mpr hM₀_eq] with
            ω hσ_sqω hBω hMsumω hσ_bω hnnω heqω
          have hσ_Ioc : IntegrableOn (fun s ↦ (σ_loc l s ω) ^ 2) (Set.Ioc t₀ t) nnvolume := by
            have h1 : IntegrableOn (fun s ↦ (σ_loc l s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
              rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
            exact h1.mono_set (Set.Ioc_subset_Ioc_left zero_le)
          have hIoc_eq : (∫ s in Set.Ioc 0 t, (σ_loc l s ω) ^ 2 ∂nnvolume) =
              ∫ s in Set.Ioc t₀ t, (σ_loc l s ω) ^ 2 ∂nnvolume := by
            rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
            congr 1 with s; dsimp [σ_loc]
            by_cases hs : s ∈ Set.Ioc t₀ t
            · have hs0 : s ∈ Set.Ioc 0 t := ⟨zero_le.trans_lt hs.1, hs.2⟩
              rw [Set.indicator_of_mem hs0, Set.indicator_of_mem hs]
            · rw [Set.indicator_of_notMem hs]
              by_cases hs0 : s ∈ Set.Ioc 0 t
              · rw [Set.indicator_of_mem hs0]; simp [show ¬ (t₀ < s ∧ s ≤ t) from hs]
              · rw [Set.indicator_of_notMem hs0]
          have hB_Ioc : IntegrableOn (fun s ↦ |B α l s ω| ^ p) (Set.Ioc t₀ t) nnvolume := by
            have h1 : IntegrableOn (fun s ↦ |B α l s ω| ^ p) (Set.Ioc 0 T) nnvolume := by
              rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
            exact h1.mono_set (Set.Ioc_subset_Ioc zero_le htT.2)
          have hMsum_Ioc : IntegrableOn (fun s ↦ ∑ β : ι, M₀ β s ω ^ p)
              (Set.Ioc t₀ t) nnvolume := hMsumω
          let env (s : ℝ≥0) : ℝ :=
            (2 : ℝ) ^ (p - 1) * |B α l s ω| ^ p +
              (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) * K_σ ^ p *
                ∑ β : ι, M₀ β s ω ^ p
          have henv_Ioc : IntegrableOn env (Set.Ioc t₀ t) nnvolume :=
            (hB_Ioc.const_mul _).add (hMsum_Ioc.const_mul _)
          have hpt_s : ∀ s ∈ Set.Ioc t₀ t, |(σ_loc l s ω) ^ 2| ^ (p / 2) ≤ env s := by
            intro s hs
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |σ_loc l s ω| 2,
              Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
            have hloc_s : σ_loc l s ω = σ α l s ω := by dsimp [σ_loc]; simp [hs.1, hs.2]
            rw [hloc_s]
            have hsT : s ∈ Set.Ioc t₀ T := ⟨hs.1, hs.2.trans htT.2⟩
            have hs_icc : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans htT.2⟩
            have hsum_nn : 0 ≤ ∑ β : ι, M β s ω :=
              Finset.sum_nonneg fun β _ ↦ hnnω β s hs_icc
            have h1 : |σ α l s ω| ≤ |B α l s ω| + K_σ * ∑ β : ι, M β s ω :=
              (hσ_bω s hsT).trans (add_le_add_left (le_abs_self _) _)
            have h2 := (Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le).trans
              (rpow_add2_le (abs_nonneg _) (mul_nonneg hK_σ hsum_nn) hp1)
            rw [Real.mul_rpow hK_σ hsum_nn] at h2
            have h3 := rpow_fintype_sum_le (fun β ↦ hnnω β s hs_icc) hp1
            have h4 : (∑ β : ι, M β s ω ^ p) = ∑ β : ι, M₀ β s ω ^ p :=
              Finset.sum_congr rfl fun β _ ↦ by rw [heqω β s hs_icc]
            rw [h4] at h3
            dsimp [env, N_card]
            have hc2 : 0 ≤ (2 : ℝ) ^ (p - 1) * K_σ ^ p := by positivity
            linarith [mul_le_mul_of_nonneg_left h3 hc2]
          have hσp_Ioc : IntegrableOn (fun s ↦ |(σ_loc l s ω) ^ 2| ^ (p / 2))
              (Set.Ioc t₀ t) nnvolume := by
            refine henv_Ioc.mono'
              (((hσ_Ioc.aestronglyMeasurable.norm.congr
                (.of_forall fun _ ↦ Real.norm_eq_abs _)).aemeasurable.pow_const
                (p / 2)).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact hpt_s s hs
          have hj := rpow_integral_Ioc_le ht.1 hp2_ge hσ_Ioc.aestronglyMeasurable
            (by simpa only [IntegrableOn] using hσp_Ioc)
          have hmono_int := setIntegral_mono_on hσp_Ioc henv_Ioc measurableSet_Ioc hpt_s
          have hint_env : ∫ s in Set.Ioc t₀ t, env s ∂nnvolume =
              (2 : ℝ) ^ (p - 1) * (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) +
              (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) * K_σ ^ p *
                (∫ s in Set.Ioc t₀ t, (∑ β : ι, M₀ β s ω ^ p) ∂nnvolume) := by
            dsimp [env]
            rw [integral_add (hB_Ioc.const_mul _) (hMsum_Ioc.const_mul _),
              integral_const_mul, integral_const_mul]
          calc Q ω = |∫ s in Set.Ioc t₀ t, (σ_loc l s ω) ^ 2 ∂nnvolume| ^ (p / 2) := by
                dsimp [Q]; rw [hIoc_eq, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            _ ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ∫ s in Set.Ioc t₀ t, env s ∂nnvolume :=
                hj.trans (mul_le_mul_of_nonneg_left hmono_int (Real.rpow_nonneg hdt_nn _))
            _ = R_Q ω := by dsimp [R_Q]; rw [hint_env]; ring
        have hQ_int : Integrable Q P := by
          refine hRQ_int.mono' hQ_meas ?_
          filter_upwards [hpt_Q] with ω hω
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
          exact hω
        have hJ_lp := (hW l).memLp_sSup_abs_itoIntegral_ofReal (hc l) (hσ_loc_bi l) t hp hQ_int
        have hJ_int : Integrable (fun ω ↦ J_α l ω ^ p) P := by
          refine (hJ_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr ?_
          filter_upwards [(hW l).ae_continuous_itoIntegral (hc l) (hσ_loc_bi l)] with ω hcI
          have hnn : 0 ≤ J_α l ω :=
            (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcI.abs).bddAbove
              ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
          rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hnn]
        refine ⟨hJ_int, ?_⟩
        calc ∫ ω, J_α l ω ^ p ∂P
            ≤ brownianBdgConst p * ∫ ω, Q ω ∂P :=
              (hW l).integral_rpow_sSup_abs_itoIntegral_le (hc l) (hσ_loc_bi l) t hp hQ_int
          _ ≤ brownianBdgConst p * ∫ ω, R_Q ω ∂P :=
              mul_le_mul_of_nonneg_left (integral_mono_ae hQ_int hRQ_int hpt_Q) hbdg_pos.le
          _ ≤ brownianBdgConst p * (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                (∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
              brownianBdgConst p * (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
                ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
                (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by
              have hB_int_ω :
                  Integrable (fun ω ↦ ∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) P :=
                ((hB_int α l).mono_measure hsub_m).integral_prod_right
              have hM_int_ω :
                  Integrable
                    (fun ω ↦ ∫ s in Set.Ioc t₀ t, (∑ β : ι, M₀ β s ω ^ p) ∂nnvolume) P :=
                hfub_int.integral_prod_right
              dsimp [R_Q]
              rw [integral_add (hB_int_ω.const_mul _) (hM_int_ω.const_mul _),
                integral_const_mul, integral_const_mul, mul_add]
              refine add_le_add (by ring_nf; rfl) ?_
              have hdt_pow : ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) ≤
                  ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) :=
                Real.rpow_le_rpow hdt_nn hdt_le_dT (sub_nonneg.mpr hp2_ge)
              calc brownianBdgConst p *
                    ((2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
                      ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
                      ∫ ω, (∫ s in Set.Ioc t₀ t, (∑ β : ι, M₀ β s ω ^ p) ∂nnvolume) ∂P)
                  ≤ brownianBdgConst p *
                      ((2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
                        ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
                        ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul
                        (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hdt_pow (by positivity))
                          (Real.rpow_nonneg hK_σ _))
                        hfub_le
                        (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
                          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_left 0 _) _)
                        (by positivity))
                      hbdg_pos.le
                _ = brownianBdgConst p * (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
                      ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
                      (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by ring
      have hpt_M : ∀ᵐ ω ∂P, M α t ω ^ p ≤
          (2 : ℝ) ^ (p - 1) * D_α ω ^ p +
            (2 : ℝ) ^ (p - 1) * (max 1 (m : ℝ)) ^ (p - 1) * ∑ l : Fin m, J_α l ω ^ p := by
        filter_upwards [hae_M_le,
          ae_all_iff.mpr fun l : Fin m ↦
            (hW l).ae_continuous_itoIntegral (hc l) (hσ_loc_bi l)] with ω ⟨hMnn, hMle⟩ hcI
        have hD_nn : 0 ≤ D_α ω := integral_nonneg fun _ ↦ abs_nonneg _
        have hJ_nn : ∀ l : Fin m, 0 ≤ J_α l ω := fun l ↦
          (abs_nonneg _).trans (le_csSup (isCompact_Icc.image (hcI l).abs).bddAbove
            ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
        have h1 := (Real.rpow_le_rpow hMnn hMle hp0.le).trans
          (rpow_add2_le hD_nn (Finset.sum_nonneg fun l _ ↦ hJ_nn l) hp1)
        have h2 := rpow_fintype_sum_le hJ_nn hp1
        rw [Fintype.card_fin] at h2
        have hc2 : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
        linarith [mul_le_mul_of_nonneg_left h2 hc2]
      have hJsum_int : Integrable (fun ω ↦ ∑ l : Fin m, J_α l ω ^ p) P :=
        integrable_sum_finset Finset.univ fun l _ ↦ (hJ_bound l).1
      have hdom_int : Integrable (fun ω ↦
          (2 : ℝ) ^ (p - 1) * D_α ω ^ p +
            (2 : ℝ) ^ (p - 1) * (max 1 (m : ℝ)) ^ (p - 1) * ∑ l : Fin m, J_α l ω ^ p) P :=
        (hD_bound.1.const_mul _).add (hJsum_int.const_mul _)
      have hint_M := integral_mono_ae (hMt_pow_int α t htT) hdom_int hpt_M
      rw [integral_add (hD_bound.1.const_mul _) (hJsum_int.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_sum_finset Finset.univ fun l _ ↦ (hJ_bound l).1] at hint_M
      have hJsum_le : (∑ l : Fin m, ∫ ω, J_α l ω ^ p ∂P) ≤
          brownianBdgConst p * (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
            (∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
          (m : ℝ) * (brownianBdgConst p * (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
            ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
            (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume)) := by
        calc (∑ l : Fin m, ∫ ω, J_α l ω ^ p ∂P)
            ≤ ∑ l : Fin m,
                (brownianBdgConst p * (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                  (∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
                brownianBdgConst p * (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
                  ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
                  (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume)) :=
              Finset.sum_le_sum fun l _ ↦ (hJ_bound l).2
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hA_nn_int : 0 ≤ ∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P :=
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hB_nn_sum : 0 ≤ ∑ l : Fin m,
          ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _
      have hdt_tt1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) ≤ ((t_target : ℝ) - (t₀ : ℝ)) ^ (p - 1) :=
        Real.rpow_le_rpow hdt_nn hdt_le_tt (sub_nonneg.mpr hp1)
      have hdt_tt2 : ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) ≤
          ((t_target : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow hdt_nn hdt_le_tt (sub_nonneg.mpr hp2_ge)
      have hstep1 := mul_le_mul_of_nonneg_left hD_bound.2 (show (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) by
        positivity)
      have hstep2 := mul_le_mul_of_nonneg_left hJsum_le
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) * (max 1 (m : ℝ)) ^ (p - 1) by positivity)
      have hcomb : ∫ ω, M α t ω ^ p ∂P ≤
          (4 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
            (∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P) +
          (4 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
            ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p * (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) +
          (4 : ℝ) ^ (p - 1) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
            (∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
          (4 : ℝ) ^ (p - 1) * (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) *
            (max 1 (N_card : ℝ)) ^ (p - 1) * brownianBdgConst p *
            ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
            (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by
        have hlin : (2 : ℝ) ^ (p - 1) *
              ((2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
                (∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P) +
              (2 : ℝ) ^ (p - 1) * (max 1 (N_card : ℝ)) ^ (p - 1) *
                ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p * (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume)) +
            (2 : ℝ) ^ (p - 1) * (max 1 (m : ℝ)) ^ (p - 1) *
              (brownianBdgConst p * (2 : ℝ) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                (∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
              (m : ℝ) * (brownianBdgConst p * (2 : ℝ) ^ (p - 1) *
                (max 1 (N_card : ℝ)) ^ (p - 1) *
                ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
                (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume))) =
            ((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1)) * ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
              (∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P) +
            ((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1)) * (max 1 (N_card : ℝ)) ^ (p - 1) *
              ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p * (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) +
            ((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1)) * (max 1 (m : ℝ)) ^ (p - 1) *
              brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
              (∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P) +
            ((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1)) * (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) *
              (max 1 (N_card : ℝ)) ^ (p - 1) * brownianBdgConst p *
              ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
              (∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by ring
        rw [hfour_eq] at hlin
        linarith
      refine hcomb.trans ?_
      refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) le_rfl
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdt_tt1 (by positivity)) hA_nn_int
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdt_tt2 (by positivity)) hB_nn_sum
    have hsum_α := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun α _ ↦ hcoord_bound α
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum_α
    have hC1 : ∑ x : ι, ∫ ω, (∫ s in Set.Ioc t₀ t, |A x s ω| ^ p ∂nnvolume) ∂P ≤
        C_μ t_target := (hC_μ_bound t htT).trans (hC_μ_mono htT ht_target ht.2)
    have hC2 : ∑ x : ι, ∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B x l s ω| ^ p ∂nnvolume) ∂P ≤
        C_σ t_target := (hC_σ_bound t htT).trans (hC_σ_mono htT ht_target ht.2)
    have h1_le := mul_le_mul_of_nonneg_left hC1
      (show (0 : ℝ) ≤ (4 : ℝ) ^ (p - 1) * ((t_target : ℝ) - (t₀ : ℝ)) ^ (p - 1) by
        have : 0 ≤ (t_target : ℝ) - (t₀ : ℝ) :=
          sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_target.1)
        positivity)
    have h2_le := mul_le_mul_of_nonneg_left hC2
      (show (0 : ℝ) ≤ (4 : ℝ) ^ (p - 1) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
          ((t_target : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) by
        have : 0 ≤ (t_target : ℝ) - (t₀ : ℝ) :=
          sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_target.1)
        positivity)
    dsimp [φ] at hsum_α ⊢
    dsimp [δ_target, K_gron, N_card]
    linarith
  have hgron := integral_Ioc_le_mul_exp_of_monotoneOn (δ := ⟨δ_target, hδ_nn⟩)
    (K := ⟨K_gron, hK_nn⟩) ht_target.1 hδ_nn hK_nn
    (hφ_mono.mono (Set.Icc_subset_Icc_right ht_target.2))
    hgron_step t_target ⟨ht_target.1, le_rfl⟩
  exact hgron.trans_eq rfl

end UnlocalizedMultiGronwall

end Papers.arxiv_2411_15930

end
end
