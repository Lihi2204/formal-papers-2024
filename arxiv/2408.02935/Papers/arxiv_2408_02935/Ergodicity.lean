module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Liu, "Numerical Ergodicity of
   Stochastic Allen--Cahn Equation driven by Multiplicative White Noise", arXiv:2408.02935,
   https://arxiv.org/abs/2408.02935, DOI: https://doi.org/10.4208/cmr.2024-0042. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02935.Solvability
public import Papers.arxiv_2408_02935.Lyapunov
public import PaperLib.Probability.MarkovChain.KernelConvergence
public import TauCeti.Probability.Distributions.Gaussian.Continuity
public import TauCeti.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.MutuallySingular

import PaperLib.Probability.MarkovChain.KrylovBogolyubov

/-!
# Regularity Property and Unique Ergodicity of the DIEG Scheme (`arXiv:2408.02935`, Secs. 3.2–4)

Formalizes Section 3.2 (Proposition 3.3 `\label{prop-uni}`, Theorem 3.4 `\label{tm-spde}`,
Remark 2.1, and Theorem 3.5 `\label{tm-ac}`) and the Section 4 concrete benchmark verification of
Zhihui Liu, *"Numerical Ergodicity of Stochastic Allen--Cahn Equation driven by Multiplicative
White Noise"* (`arXiv:2408.02935`):

1. **Proposition 3.3 (`\label{prop-uni}`, eq. (3.5) `\label{pxa+}`)**:
   - Equivalence of measures `MeasureEquivalent` ($\mu \ll \nu \wedge \nu \ll \mu$) and regularity
     of a Markov transition kernel `IsRegularKernel` (equivalence of all transition probabilities
     $P(x, \cdot)$ and $P(y, \cdot)$).
   - Equivalence of every non-degenerate one-step Gaussian distribution `diegStepGaussian g τ x`
     with Lebesgue measure on $V_N$, mutual equivalence of all `diegStepGaussian g τ x` and
     `diegStepGaussian g τ y`, and strict positivity $P(x, A) > 0$ on every non-empty open set
     $A \subseteq V_N$ (topological irreducibility of $\{X^N_n\}_{n \in \mathbb{N}}$).
   - Regularity of the DIEG transition kernel `isRegularKernel_diegTransitionKernel` and Doob's
     uniqueness theorem `eq_of_isInvariantProbMeasure_of_isRegularKernel` /
     `atMostOne_invariant_probMeasure_diegTransitionKernel` establishing that $P$ admits at most one
     invariant probability measure.
2. **Theorem 3.4**:
   - Feller property of the DIEG transition kernel `isFellerKernel_diegTransitionKernel`
     (via `continuous_diegTransitionKernel_toProbabilityMeasure` and
     `continuous_diegMarkovSemigroup_one_bcf`).
   - One-step and $n$-step Lyapunov second-moment bounds for `diegTransitionKernel`, tightness of
     `ProbabilityTheory.cesaroProbMeasure`, existence of an invariant probability measure via
     Prokhorov's theorem and `invariant_of_mapClusterPt_cesaroProbMeasure`, and unique ergodicity
     `dieg_uniquely_ergodic`.
3. **Remark 2.1, Theorem 3.5, and Section 4 Benchmark Verification**:
   - Stochastic Allen–Cahn cubic drift $f_\epsilon(\xi) = \epsilon^{-2}(\xi - \xi^3)$
     (`allenCahnDrift`), verification of Assumption 2.1 with $K_1 = \epsilon^{-2}$,
     $K_2 < 0 < \lambda_1$, $K_4 = 2\epsilon^{-2}$, $K_5 = \epsilon^{-2}$, and $q = 3$
     (`driftAssumption_allenCahnDrift`), and unique ergodicity of the DIEG scheme for the 1D
     stochastic Allen–Cahn equation (`allenCahn_dieg_uniquely_ergodic`, Theorem 3.5).
   - Concrete Section 4 benchmark ($\epsilon = 1 / 2$, $g(\xi) = 2 + \sin(\xi^2)$, $\tau = 1 / 20$,
     $N = 10$) witnessing joint satisfaction of all hypotheses of Theorems 3.4 and 3.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2408_02935

/-! ### 1. Proposition 3.3: Regularity of $P$ and Doob Uniqueness -/

/-- Two measures $\mu$ and $\nu$ on a measurable space $\alpha$ are **mutually equivalent** if
$\mu \ll \nu$ and $\nu \ll \mu$ (Section 3.2, lines 549, 583). -/
def MeasureEquivalent {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : Prop :=
  μ ≪ ν ∧ ν ≪ μ

theorem measureEquivalent_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    MeasureEquivalent μ ν = (μ ≪ ν ∧ ν ≪ μ) := by rfl

@[simp]
theorem measureEquivalent_iff {α : Type*} [MeasurableSpace α] {μ ν : Measure α} :
    MeasureEquivalent μ ν ↔ μ ≪ ν ∧ ν ≪ μ := by rfl

theorem MeasureEquivalent.refl {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    MeasureEquivalent μ μ :=
  ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

theorem MeasureEquivalent.symm {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : MeasureEquivalent μ ν) : MeasureEquivalent ν μ :=
  ⟨h.2, h.1⟩

theorem MeasureEquivalent.trans {α : Type*} [MeasurableSpace α] {μ₁ μ₂ μ₃ : Measure α}
    (h12 : MeasureEquivalent μ₁ μ₂) (h23 : MeasureEquivalent μ₂ μ₃) :
    MeasureEquivalent μ₁ μ₃ :=
  ⟨h12.1.trans h23.1, h23.2.trans h12.2⟩

theorem MeasureEquivalent.map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} (h : MeasureEquivalent μ ν) {f : α → β} (hf : Measurable f) :
    MeasureEquivalent (μ.map f) (ν.map f) :=
  ⟨h.1.map hf, h.2.map hf⟩

/-- A Markov transition kernel $\kappa : \mathrm{Kernel}\,\alpha\,\alpha$ is **regular** if all of
its transition probability measures $\kappa(x, \cdot)$ and $\kappa(y, \cdot)$ are mutually
equivalent (Section 3.2, line 549). -/
def IsRegularKernel {α : Type*} [MeasurableSpace α] (κ : Kernel α α) : Prop :=
  ∀ x y : α, MeasureEquivalent (κ x) (κ y)

theorem isRegularKernel_def {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    IsRegularKernel κ = ∀ x y : α, MeasureEquivalent (κ x) (κ y) := by rfl

@[simp]
theorem isRegularKernel_iff {α : Type*} [MeasurableSpace α] {κ : Kernel α α} :
    IsRegularKernel κ ↔ ∀ x y : α, MeasureEquivalent (κ x) (κ y) := by rfl

/-- Under Assumption 2.2 (`DiffusionAssumption g K₆`) and $\tau > 0$, the one-step Gaussian
measure `diegStepGaussian g τ x` is mutually equivalent to Lebesgue measure `volume` on $V_N$. -/
theorem measureEquivalent_diegStepGaussian_volume {g : ℝ → ℝ} {K₆ : ℝ}
    (hg : DiffusionAssumption g K₆) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (x : GalerkinSpace N) :
    MeasureEquivalent (diegStepGaussian g τ x) volume := by
  have hposDef : (τ • galerkinDiffusionCov g x).PosDef :=
    posDef_smul_galerkinDiffusionCov hg hτ x
  have hdens : diegStepGaussian g τ x =
      volume.withDensity
        (TauCeti.Probability.multivariateGaussianPDF x (τ • galerkinDiffusionCov g x)) := by
    rw [diegStepGaussian_def]
    exact TauCeti.Probability.multivariateGaussian_eq_withDensity hposDef x
  rw [measureEquivalent_iff, hdens]
  refine ⟨withDensity_absolutelyContinuous volume _,
    withDensity_absolutelyContinuous'
      (TauCeti.Probability.measurable_multivariateGaussianPDF x
        (τ • galerkinDiffusionCov g x)).aemeasurable
      ( Eventually.of_forall fun y ↦
        (TauCeti.Probability.multivariateGaussianPDF_pos hposDef.det_pos x y).ne' )⟩

/-- Equivalence of all non-degenerate one-step Gaussian distributions on $V_N$ (Proposition 3.3,
line 583: *"all non-degenerate Gaussian measures are equivalent in the finite-dimensional case"*).
-/
theorem measureEquivalent_diegStepGaussian {g : ℝ → ℝ} {K₆ : ℝ}
    (hg : DiffusionAssumption g K₆) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (x y : GalerkinSpace N) :
    MeasureEquivalent (diegStepGaussian g τ x) (diegStepGaussian g τ y) :=
  (measureEquivalent_diegStepGaussian_volume hg hτ x).trans
    (measureEquivalent_diegStepGaussian_volume hg hτ y).symm

/-- Every non-empty open set $U \subseteq V_N$ has strictly positive measure under
`diegStepGaussian g τ x` (Proposition 3.3, line 582). -/
theorem diegStepGaussian_open_pos {g : ℝ → ℝ} {K₆ : ℝ} (hg : DiffusionAssumption g K₆)
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (x : GalerkinSpace N)
    {U : Set (GalerkinSpace N)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < diegStepGaussian g τ x U :=
  (measureEquivalent_diegStepGaussian_volume hg hτ x).2.pos_mono (hU.measure_pos volume hne)

/-- **Topological irreducibility of the DIEG Markov chain** (Proposition 3.3, lines 560–582):
under Assumption 2.2 (`DiffusionAssumption g K₆`), one-sided Lipschitz drift, $\tau > 0$, and
$(K_1 - \lambda_1)\tau < 1$, for every state $x \in V_N$ and every non-empty open set
$A \subseteq V_N$, $P(x, A) > 0$. -/
theorem diegTransitionKernel_open_pos {f : ℝ → ℝ} (hf : Continuous f) {g : ℝ → ℝ} {K₆ : ℝ}
    (hg : DiffusionAssumption g K₆) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁)
    {τ : ℝ} (hτ : 0 < τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (x : GalerkinSpace N) {A : Set (GalerkinSpace N)} (hA : IsOpen A) (hne : A.Nonempty) :
    0 < diegTransitionKernel hf g hg.continuous_g hmon hτ.le hstep N x A := by
  rw [diegTransitionKernel_apply_measurableSet hf g hg.continuous_g hmon hτ.le hstep N x
    hA.measurableSet]
  exact diegStepGaussian_open_pos hg hτ x
    (isOpenMap_implicitDriftOp hf hmon hτ.le hstep N A hA) (hne.image _)

/-- **Proposition 3.3 (Part 1: Regularity of $P$)** (`\label{prop-uni}`, lines 552–584):
under Assumptions 2.1 and 2.2 (specifically continuous drift $f$ satisfying (2.5) `\label{f-mon}`
and diffusion $g$ satisfying Assumption 2.2 `\label{ap-g}`), for any $N \in \mathbb{N}$ and
$\tau > 0$ with $(K_1 - \lambda_1)\tau < 1$, the DIEG transition kernel $P$ is regular. -/
theorem isRegularKernel_diegTransitionKernel {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} {K₆ : ℝ} (hg : DiffusionAssumption g K₆)
    {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 < τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    IsRegularKernel (diegTransitionKernel hf g hg.continuous_g hmon hτ.le hstep N) := by
  intro x y
  simp only [diegTransitionKernel_apply]
  exact (measureEquivalent_diegStepGaussian hg hτ x y).map
    (implicitDriftHomeomorph hf hmon hτ.le hstep N).symm.continuous.measurable

private lemma min_add_tsub_left (a b : ℝ≥0∞) : min a b + (a - b) = a := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, tsub_eq_zero_of_le hab, add_zero]
  · rw [min_eq_right hba, add_tsub_cancel_of_le hba]

private lemma min_add_tsub_right (a b : ℝ≥0∞) : min a b + (b - a) = b := by
  rw [min_comm]
  exact min_add_tsub_left b a

private lemma bind_add_apply {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (μ₁ μ₂ : Measure α) {B : Set α} (hB : MeasurableSet B) :
    ((μ₁ + μ₂).bind κ) B = (μ₁.bind κ) B + (μ₂.bind κ) B := by
  rw [Measure.bind_apply hB (Kernel.aemeasurable κ),
    Measure.bind_apply hB (Kernel.aemeasurable κ),
    Measure.bind_apply hB (Kernel.aemeasurable κ), lintegral_add_measure]

private lemma bind_univ_eq {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]
    (ν : Measure α) : (ν.bind κ) Set.univ = ν Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable κ)]
  simp only [measure_univ, lintegral_const, one_mul]

/-- **Doob's uniqueness theorem for regular Markov kernels** (Proposition 3.3, line 584:
*"Thus, $P$ is regular, and by Doob theorem, it possesses at most one invariant measure"*):
if a Markov kernel $\kappa : \mathrm{Kernel}\,\alpha\,\alpha$ is regular, then any two invariant
probability measures $\mu_1$ and $\mu_2$ of $\kappa$ are equal. -/
theorem eq_of_isInvariantProbMeasure_of_isRegularKernel {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] (hreg : IsRegularKernel κ)
    {μ₁ μ₂ : Measure α} (hμ₁ : IsInvariantProbMeasure κ μ₁)
    (hμ₂ : IsInvariantProbMeasure κ μ₂) :
    μ₁ = μ₂ := by
  have : IsProbabilityMeasure μ₁ := hμ₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hμ₂.isProbabilityMeasure
  let μ : Measure α := μ₁ + μ₂
  have hμ₁_ac : μ₁ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hμ₂_ac : μ₂ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  let f₁ : α → ℝ≥0∞ := μ₁.rnDeriv μ
  let f₂ : α → ℝ≥0∞ := μ₂.rnDeriv μ
  have hf₁ : Measurable f₁ := Measure.measurable_rnDeriv μ₁ μ
  have hf₂ : Measurable f₂ := Measure.measurable_rnDeriv μ₂ μ
  have hμ₁_eq : μ.withDensity f₁ = μ₁ := Measure.withDensity_rnDeriv_eq μ₁ μ hμ₁_ac
  have hμ₂_eq : μ.withDensity f₂ = μ₂ := Measure.withDensity_rnDeriv_eq μ₂ μ hμ₂_ac
  let S : Set α := {x | f₂ x ≤ f₁ x}
  have hS : MeasurableSet S := measurableSet_le hf₂ hf₁
  let η : Measure α := μ.withDensity (fun x ↦ min (f₁ x) (f₂ x))
  let ν₁ : Measure α := μ.withDensity (fun x ↦ f₁ x - f₂ x)
  let ν₂ : Measure α := μ.withDensity (fun x ↦ f₂ x - f₁ x)
  have hη_ν₁ : η + ν₁ = μ₁ := by
    dsimp [η, ν₁]
    rw [← withDensity_add_left (hf₁.min hf₂),
      show (fun x ↦ min (f₁ x) (f₂ x)) + (fun x ↦ f₁ x - f₂ x) = f₁ by
        ext x; exact min_add_tsub_left (f₁ x) (f₂ x),
      hμ₁_eq]
  have hη_ν₂ : η + ν₂ = μ₂ := by
    dsimp [η, ν₂]
    rw [← withDensity_add_left (hf₁.min hf₂),
      show (fun x ↦ min (f₁ x) (f₂ x)) + (fun x ↦ f₂ x - f₁ x) = f₂ by
        ext x; exact min_add_tsub_right (f₁ x) (f₂ x),
      hμ₂_eq]
  have hν₁_Sc : ν₁ Sᶜ = 0 := by
    dsimp [ν₁]
    rw [withDensity_apply _ hS.compl, ← lintegral_indicator hS.compl]
    have h0 : Sᶜ.indicator (fun x ↦ f₁ x - f₂ x) = 0 := by
      ext x
      by_cases hx : x ∈ Sᶜ
      · simp only [Set.indicator_of_mem hx, Pi.zero_apply]
        have hlt : f₁ x < f₂ x := not_le.mp hx
        exact tsub_eq_zero_of_le hlt.le
      · simp [Set.indicator_of_notMem hx]
    simp [h0]
  have hν₂_S : ν₂ S = 0 := by
    dsimp [ν₂]
    rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    have h0 : S.indicator (fun x ↦ f₂ x - f₁ x) = 0 := by
      ext x
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, Pi.zero_apply]
        exact tsub_eq_zero_of_le hx
      · simp [Set.indicator_of_notMem hx]
    simp [h0]
  have hν₁_univ : ν₁ Set.univ = ν₁ S := by
    rw [← measure_add_measure_compl hS, hν₁_Sc, add_zero]
  have hbind₁_S : (η.bind κ) S + (ν₁.bind κ) S = η S + ν₁ S := by
    rw [← bind_add_apply κ η ν₁ hS, hη_ν₁, hμ₁.invariant.def, ← hη_ν₁, add_apply]
  have hbind₂_S : (η.bind κ) S + (ν₂.bind κ) S = η S := by
    have h := bind_add_apply κ η ν₂ hS
    rw [hη_ν₂, hμ₂.invariant.def, ← hη_ν₂, add_apply, hν₂_S, add_zero] at h
    exact h.symm
  have hν₁_bind_tot : (ν₁.bind κ) S + (ν₁.bind κ) Sᶜ = ν₁ S := by
    rw [measure_add_measure_compl hS, bind_univ_eq, hν₁_univ]
  have hflux_zero : (ν₂.bind κ) S + (ν₁.bind κ) Sᶜ = 0 := by
    have h1 : ((η.bind κ) S + (ν₁.bind κ) S) + ((ν₂.bind κ) S + (ν₁.bind κ) Sᶜ) =
        ((η.bind κ) S + (ν₁.bind κ) S) + 0 := by
      calc ((η.bind κ) S + (ν₁.bind κ) S) + ((ν₂.bind κ) S + (ν₁.bind κ) Sᶜ)
          = ((η.bind κ) S + (ν₂.bind κ) S) + ((ν₁.bind κ) S + (ν₁.bind κ) Sᶜ) := by abel
        _ = η S + ν₁ S := by rw [hbind₂_S, hν₁_bind_tot]
        _ = ((η.bind κ) S + (ν₁.bind κ) S) + 0 := by rw [← hbind₁_S, add_zero]
    have hfin : (η.bind κ) S + (ν₁.bind κ) S ≠ ⊤ := by
      rw [hbind₁_S, ← add_apply, hη_ν₁]
      exact measure_ne_top μ₁ S
    exact (ENNReal.add_right_inj hfin).mp h1
  have hν₂_bind_S : (ν₂.bind κ) S = 0 := add_eq_zero.mp hflux_zero |>.1
  have hν₁_bind_Sc : (ν₁.bind κ) Sᶜ = 0 := add_eq_zero.mp hflux_zero |>.2
  have hmass_eq : ν₁ Set.univ = ν₂ Set.univ := by
    have hm1 : η Set.univ + ν₁ Set.univ = 1 := by
      rw [← add_apply, hη_ν₁, measure_univ]
    have hm2 : η Set.univ + ν₂ Set.univ = 1 := by
      rw [← add_apply, hη_ν₂, measure_univ]
    have hη_fin : η Set.univ ≠ ⊤ := by
      have hle : η Set.univ ≤ 1 := by rw [← hm1]; exact le_self_add
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    exact (ENNReal.add_right_inj hη_fin).mp (hm1.trans hm2.symm)
  have hν₁_zero : ν₁ Set.univ = 0 := by
    by_contra hne
    have hν₂_ne : ν₂ Set.univ ≠ 0 := by rwa [← hmass_eq]
    have hae₁ : ∀ᵐ x ∂ν₁, κ x Sᶜ = 0 := by
      rw [Measure.bind_apply hS.compl (Kernel.aemeasurable κ),
        lintegral_eq_zero_iff (Kernel.measurable_coe κ hS.compl)] at hν₁_bind_Sc
      exact hν₁_bind_Sc
    have hae₂ : ∀ᵐ x ∂ν₂, κ x S = 0 := by
      rw [Measure.bind_apply hS (Kernel.aemeasurable κ),
        lintegral_eq_zero_iff (Kernel.measurable_coe κ hS)] at hν₂_bind_S
      exact hν₂_bind_S
    have : NeBot (ae ν₁) := ae_neBot.mpr (Measure.measure_univ_eq_zero.not.mp hne)
    have : NeBot (ae ν₂) := ae_neBot.mpr (Measure.measure_univ_eq_zero.not.mp hν₂_ne)
    obtain ⟨x₁, hx₁⟩ := hae₁.exists
    obtain ⟨x₂, hx₂⟩ := hae₂.exists
    have hx₁_S : κ x₁ S = 0 := (hreg x₁ x₂).1.null_mono hx₂
    have huniv : κ x₁ Set.univ = 0 := by
      rw [← measure_add_measure_compl hS, hx₁_S, hx₁, add_zero]
    have hone : κ x₁ Set.univ = 1 := measure_univ
    exact one_ne_zero (hone.symm.trans huniv)
  have hν₂_zero : ν₂ Set.univ = 0 := hmass_eq.symm.trans hν₁_zero
  have hν₁_eq_zero : ν₁ = 0 := Measure.measure_univ_eq_zero.mp hν₁_zero
  have hν₂_eq_zero : ν₂ = 0 := Measure.measure_univ_eq_zero.mp hν₂_zero
  rw [← hη_ν₁, ← hη_ν₂, hν₁_eq_zero, hν₂_eq_zero]

/-- **Proposition 3.3 (Part 2: Uniqueness of Invariant Measure)** (`\label{prop-uni}`,
lines 555, 584): under Assumptions 2.1 and 2.2, for any $N \in \mathbb{N}$ and $\tau > 0$ with
$(K_1 - \lambda_1)\tau < 1$, there exists at most one invariant probability measure of the DIEG
transition kernel $P$ on $V_N$. -/
theorem atMostOne_invariant_probMeasure_diegTransitionKernel {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} {K₆ : ℝ} (hg : DiffusionAssumption g K₆)
    {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 < τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ)
    {μ₁ μ₂ : Measure (GalerkinSpace N)}
    (hμ₁ : IsInvariantProbMeasure
      (diegTransitionKernel hf g hg.continuous_g hmon hτ.le hstep N) μ₁)
    (hμ₂ : IsInvariantProbMeasure
      (diegTransitionKernel hf g hg.continuous_g hmon hτ.le hstep N) μ₂) :
    μ₁ = μ₂ :=
  eq_of_isInvariantProbMeasure_of_isRegularKernel
    (isRegularKernel_diegTransitionKernel hf hg hmon hτ hstep N) hμ₁ hμ₂

/-! ### 2. Theorem 3.4: Feller Property, Tightness, and Unique Ergodicity -/

/-- Continuity of the state-dependent one-step Gaussian distribution
`x ↦ (diegStepGaussian g τ x).toProbabilityMeasure` in the weak topology on
`ProbabilityMeasure (GalerkinSpace N)`. -/
theorem continuous_diegStepGaussian_toProbabilityMeasure {g : ℝ → ℝ} (hg : Continuous g)
    {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) :
    Continuous (fun x : GalerkinSpace N ↦ (diegStepGaussian g τ x).toProbabilityMeasure) := by
  simp_rw [diegStepGaussian_def]
  exact Continuous.multivariateGaussian continuous_id
    ((continuous_galerkinDiffusionCov hg N).const_smul τ)
    (fun x ↦ posSemidef_smul_galerkinDiffusionCov hg hτ x)

/-- **Feller continuity of the DIEG transition kernel** in the weak topology on
`ProbabilityMeasure (GalerkinSpace N)` (Theorem 3.4 proof, line 597):
$x \mapsto (P(x, \cdot)).\mathrm{toProbabilityMeasure}$ is continuous on $V_N$. -/
theorem continuous_diegTransitionKernel_toProbabilityMeasure {f : ℝ → ℝ} (hf : Continuous f)
    (g : ℝ → ℝ) (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    Continuous (fun x : GalerkinSpace N ↦
      (diegTransitionKernel hf g hg hmon hτ hstep N x).toProbabilityMeasure) := by
  let ψ : GalerkinSpace N → GalerkinSpace N :=
    (implicitDriftHomeomorph hf hmon hτ hstep N).symm
  have hψ : Continuous ψ := (implicitDriftHomeomorph hf hmon hτ hstep N).symm.continuous
  have : ∀ ν : ProbabilityMeasure (GalerkinSpace N), AEMeasurable ψ ν :=
    fun _ ↦ hψ.aemeasurable
  have hcomp : (fun x : GalerkinSpace N ↦
      (diegTransitionKernel hf g hg hmon hτ hstep N x).toProbabilityMeasure) =
      (fun ν : ProbabilityMeasure (GalerkinSpace N) ↦ ν.map ψ) ∘
      (fun x : GalerkinSpace N ↦ (diegStepGaussian g τ x).toProbabilityMeasure) := by
    ext x : 1
    apply ProbabilityMeasure.toMeasure_injective
    simp [ψ, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  rw [hcomp]
  exact (ProbabilityMeasure.continuous_map hψ).comp
    (continuous_diegStepGaussian_toProbabilityMeasure hg hτ N)

/-- **Feller property of the DIEG Markov semigroup** on bounded continuous functions
(Theorem 3.4 proof, line 597): for every $\varphi \in C_b(V_N, \mathbb{R})$,
$x \mapsto (P_1 \varphi)(x) = \int_{V_N} \varphi(y)\,P(x, \mathrm{d}y)$ is continuous on $V_N$. -/
theorem continuous_diegMarkovSemigroup_one_bcf {f : ℝ → ℝ} (hf : Continuous f)
    (g : ℝ → ℝ) (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ)
    (φ : BoundedContinuousFunction (GalerkinSpace N) ℝ) :
    Continuous (diegMarkovSemigroup hf g hg hmon hτ hstep N 1 φ) := by
  have hcont := (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp
    (continuous_diegTransitionKernel_toProbabilityMeasure hf g hg hmon hτ hstep N)) φ
  have hfn : diegMarkovSemigroup hf g hg hmon hτ hstep N 1 φ =
      fun x ↦ ∫ y, φ y ∂((diegTransitionKernel hf g hg hmon hτ hstep N x).toProbabilityMeasure :
        Measure (GalerkinSpace N)) := by
    ext x
    rw [diegMarkovSemigroup_one, Measure.coe_toProbabilityMeasure]
  rw [hfn]
  exact hcont

/-- **Feller continuity of the DIEG transition kernel** (`ProbabilityTheory.IsFellerKernel`,
Theorem 3.4 proof, line 597): `diegTransitionKernel` maps every bounded continuous observable on
$V_N$ to a continuous function on $V_N$. -/
theorem isFellerKernel_diegTransitionKernel {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    IsFellerKernel (diegTransitionKernel hf g hg hmon hτ hstep N) := by
  refine isFellerKernel_iff.mpr fun φ ↦ ?_
  have hfn : (fun x : GalerkinSpace N ↦
      ∫ y, φ y ∂(diegTransitionKernel hf g hg hmon hτ hstep N x)) =
      diegMarkovSemigroup hf g hg hmon hτ hstep N 1 φ := by
    ext x
    exact (diegMarkovSemigroup_one hf g hg hmon hτ hstep N (⇑φ) x).symm
  rw [hfn]
  exact continuous_diegMarkovSemigroup_one_bcf hf g hg hmon hτ hstep N φ

private lemma lintegral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal m v) =
      ENNReal.ofReal (m ^ 2 + (v : ℝ)) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hint : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal m v) := hmem.integrable_sq
  have hvar := variance_eq_sub hmem
  simp only [variance_id_gaussianReal, Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
  have hint_eq : ∫ y, y ^ 2 ∂(gaussianReal m v) = m ^ 2 + (v : ℝ) := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y ↦ sq_nonneg y),
    hint_eq]

private lemma norm_sq_galerkinSpace_eq_sum {N : ℕ} (z : GalerkinSpace N) :
    ‖z‖ ^ 2 = ∑ i : Fin N, (z i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ z, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫⁻ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Second-moment bound for the one-step Gaussian distribution `diegStepGaussian g τ x`:
under `HasBoundedDiffusion g K₆` and $\tau \ge 0$,
$\int_{V_N} \|z\|^2\,\mathrm{d}\mathcal{N}(x, \tau \Sigma(x))(z) \le \|x\|^2 + N \tau K_6^2$. -/
theorem lintegral_norm_sq_diegStepGaussian_le {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (x : GalerkinSpace N) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(diegStepGaussian g τ x) ≤
      ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal ((N : ℝ) * (τ * K₆ ^ 2)) := by
  let S : Matrix (Fin N) (Fin N) ℝ := τ • galerkinDiffusionCov g x
  have hS : S.PosSemidef := posSemidef_smul_galerkinDiffusionCov hg hτ x
  have hsum_fn : (fun z : GalerkinSpace N ↦ ENNReal.ofReal (‖z‖ ^ 2)) =
      fun z : GalerkinSpace N ↦ ∑ i : Fin N, ENNReal.ofReal ((z i) ^ 2) := by
    ext z
    rw [norm_sq_galerkinSpace_eq_sum z,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg (z i))]
  rw [hsum_fn, lintegral_finset_sum' _ _ (fun i _ ↦ by
    exact ENNReal.measurable_ofReal.comp
      ((continuous_pow 2).comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i)).measurable)]
  have hcoord : ∀ i : Fin N,
      ∫⁻ z, ENNReal.ofReal ((z i) ^ 2) ∂(diegStepGaussian g τ x) ≤
        ENNReal.ofReal ((x i) ^ 2) + ENNReal.ofReal (τ * K₆ ^ 2) := fun i ↦ by
    rw [diegStepGaussian_def]
    have hmp := measurePreserving_eval_multivariateGaussian hS (μ := x) (i := i)
    have hcomp := hmp.lintegral_comp (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ 2))
      (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable)
    change ∫⁻ z, ENNReal.ofReal ((z i) ^ 2) ∂(multivariateGaussian x S) ≤ _
    rw [hcomp, lintegral_sq_gaussianReal,
      ENNReal.ofReal_add (sq_nonneg (x i)) (NNReal.coe_nonneg _)]
    have hdiag_nn : 0 ≤ S i i := hS.diag_nonneg
    have hdiag : ((S i i).toNNReal : ℝ) ≤ τ * K₆ ^ 2 := by
      rw [Real.coe_toNNReal _ hdiag_nn]
      change τ * galerkinDiffusionCov g x i i ≤ τ * K₆ ^ 2
      exact mul_le_mul_of_nonneg_left (galerkinDiffusionCov_diag_le hg hbou x i) hτ
    exact add_le_add_right (ENNReal.ofReal_le_ofReal hdiag) _
  calc ∑ i : Fin N, ∫⁻ z, ENNReal.ofReal ((z i) ^ 2) ∂(diegStepGaussian g τ x)
      ≤ ∑ i : Fin N, (ENNReal.ofReal ((x i) ^ 2) + ENNReal.ofReal (τ * K₆ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin N, ENNReal.ofReal ((x i) ^ 2)) +
          ∑ _i : Fin N, ENNReal.ofReal (τ * K₆ ^ 2) := Finset.sum_add_distrib
    _ = ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal ((N : ℝ) * (τ * K₆ ^ 2)) := by
        congr 1
        · rw [norm_sq_galerkinSpace_eq_sum x,
            ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]

/-- Coercive lower bound for $\langle \hat F(y), y \rangle$ under condition (2.6):
$\langle \hat F(y), y \rangle \ge (1 + \tau(\lambda_1 - K_2)) \|y\|^2 - \tau K_3$. -/
theorem inner_implicitDriftOp_self_ge {f : ℝ → ℝ} (hf : Continuous f) {K₂ K₃ : ℝ}
    (hcoe : HasDriftCoercivity f K₂ K₃) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (y : GalerkinSpace N) :
    (1 + τ * (lambdaOne - K₂)) * ‖y‖ ^ 2 - τ * K₃ ≤ ⟪implicitDriftOp f τ y, y⟫_ℝ := by
  rw [implicitDriftOp_def, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_left, inner_galerkinLaplacian_self,
    real_inner_comm y (projNemytskiiDrift f y),
    ← sobolevDualPairing_apply y (projNemytskiiDrift f y)]
  have hpoin := mul_le_mul_of_nonneg_left (poincare_ineq y) hτ
  have hdrift := mul_le_mul_of_nonneg_left (sobolevDualPairing_projNemytskiiDrift_le hf hcoe y) hτ
  linarith

/-- Pointwise quadratic growth bound for $\hat F^{-1}(z)$ under condition (2.6)
with $1 + \tau(\lambda_1 - K_2) > 0$:
$\|\hat F^{-1}(z)\|^2 \le (1 + \tau(\lambda_1 - K_2))^{-2} \|z\|^2 +
2 \tau \max(K_3, 0) (1 + \tau(\lambda_1 - K_2))^{-1}$. -/
theorem norm_sq_implicitDriftHomeomorph_symm_le {f : ℝ → ℝ} (hf : Continuous f)
    {K₁ K₂ K₃ : ℝ} (hmon : HasOneSidedLipschitz f K₁) (hcoe : HasDriftCoercivity f K₂ K₃)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁))
    (hc : 0 < 1 + τ * (lambdaOne - K₂)) {N : ℕ} (z : GalerkinSpace N) :
    let c : ℝ := 1 + τ * (lambdaOne - K₂)
    ‖(implicitDriftHomeomorph hf hmon hτ hstep N).symm z‖ ^ 2 ≤
      c⁻¹ ^ 2 * ‖z‖ ^ 2 + 2 * τ * max K₃ 0 * c⁻¹ := by
  intro c
  let y : GalerkinSpace N := (implicitDriftHomeomorph hf hmon hτ hstep N).symm z
  have hyz : implicitDriftOp f τ y = z :=
    implicitDriftOp_implicitDriftHomeomorph_symm hf hmon hτ hstep N z
  have hge := inner_implicitDriftOp_self_ge hf hcoe hτ y
  rw [hyz] at hge
  have hcs : ⟪z, y⟫_ℝ ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
  have hyoung : 2 * c * (‖z‖ * ‖y‖) ≤ ‖z‖ ^ 2 + c ^ 2 * ‖y‖ ^ 2 := by
    have hsq : 0 ≤ (‖z‖ - c * ‖y‖) ^ 2 := sq_nonneg _
    linarith
  have hK₃ : K₃ ≤ max K₃ 0 := le_max_left K₃ 0
  have hτK₃ : τ * K₃ ≤ τ * max K₃ 0 := mul_le_mul_of_nonneg_left hK₃ hτ
  have h1 : c * ‖y‖ ^ 2 ≤ ‖z‖ * ‖y‖ + τ * max K₃ 0 := by
    dsimp [c]
    linarith
  have h2 : c ^ 2 * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 + 2 * τ * max K₃ 0 * c := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * c)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c⁻¹ ^ 2)
  have hc_ne : c ≠ 0 := hc.ne'
  have hlhs : c⁻¹ ^ 2 * (c ^ 2 * ‖y‖ ^ 2) = ‖y‖ ^ 2 := by
    field_simp [hc_ne]
  have hrhs : c⁻¹ ^ 2 * (‖z‖ ^ 2 + 2 * τ * max K₃ 0 * c) =
      c⁻¹ ^ 2 * ‖z‖ ^ 2 + 2 * τ * max K₃ 0 * c⁻¹ := by
    field_simp [hc_ne]
  rw [hlhs, hrhs] at h3
  exact h3

/-- **One-step Markov kernel Lyapunov drift inequality** for `diegTransitionKernel` (Remark 3.1 &
Theorem 3.4 proof, lines 534, 597): for $c = 1 + \tau(\lambda_1 - K_2) > 0$,
$\int_{V_N} \|y\|^2\,P(x, \mathrm{d}y) \le c^{-2} \|x\|^2 + M$ where
$M = c^{-2} N \tau K_6^2 + 2 \tau \max(K_3, 0) c^{-1}$. -/
theorem lintegral_norm_sq_diegTransitionKernel_le {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {K₁ K₂ K₃ K₆ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) (hcoe : HasDriftCoercivity f K₂ K₃)
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (hc : 0 < 1 + τ * (lambdaOne - K₂))
    {N : ℕ} (x : GalerkinSpace N) :
    let c : ℝ := 1 + τ * (lambdaOne - K₂)
    let M : ℝ := c⁻¹ ^ 2 * ((N : ℝ) * (τ * K₆ ^ 2)) + 2 * τ * max K₃ 0 * c⁻¹
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(diegTransitionKernel hf g hg hmon hτ hstep N x) ≤
      ENNReal.ofReal (c⁻¹ ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal M := by
  intro c M
  have hmeas_sq : Measurable (fun y : GalerkinSpace N ↦ ENNReal.ofReal (‖y‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_pow 2).comp continuous_norm).measurable
  rw [diegTransitionKernel_apply,
    lintegral_map hmeas_sq (implicitDriftHomeomorph hf hmon hτ hstep N).symm.continuous.measurable]
  have hpt : ∀ z : GalerkinSpace N,
      ENNReal.ofReal (‖(implicitDriftHomeomorph hf hmon hτ hstep N).symm z‖ ^ 2) ≤
        ENNReal.ofReal (c⁻¹ ^ 2) * ENNReal.ofReal (‖z‖ ^ 2) +
          ENNReal.ofReal (2 * τ * max K₃ 0 * c⁻¹) := fun z ↦ by
    have hle := norm_sq_implicitDriftHomeomorph_symm_le hf hmon hcoe hτ hstep hc z
    have h1 := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)] at h1
    exact h1
  calc ∫⁻ z, ENNReal.ofReal (‖(implicitDriftHomeomorph hf hmon hτ hstep N).symm z‖ ^ 2)
          ∂(diegStepGaussian g τ x)
      ≤ ∫⁻ z, (ENNReal.ofReal (c⁻¹ ^ 2) * ENNReal.ofReal (‖z‖ ^ 2) +
          ENNReal.ofReal (2 * τ * max K₃ 0 * c⁻¹)) ∂(diegStepGaussian g τ x) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (c⁻¹ ^ 2) *
          (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(diegStepGaussian g τ x)) +
          ENNReal.ofReal (2 * τ * max K₃ 0 * c⁻¹) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ hmeas_sq,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (c⁻¹ ^ 2) *
          (ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal ((N : ℝ) * (τ * K₆ ^ 2))) +
          ENNReal.ofReal (2 * τ * max K₃ 0 * c⁻¹) := by
        gcongr
        exact lintegral_norm_sq_diegStepGaussian_le hg hbou hτ x
    _ = ENNReal.ofReal (c⁻¹ ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal M := by
        rw [mul_add, add_assoc]
        congr 1
        dsimp [M]
        have hM1 : 0 ≤ c⁻¹ ^ 2 * ((N : ℝ) * (τ * K₆ ^ 2)) := by positivity
        have hM2 : 0 ≤ 2 * τ * max K₃ 0 * c⁻¹ := by positivity
        rw [ENNReal.ofReal_add hM1 hM2, ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ ^ 2)]

private lemma bind_kernel_pow_apply {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (x₀ : α) (n : ℕ) :
    ((κ ^ n) x₀).bind κ = (κ ^ (n + 1)) x₀ := by
  rw [pow_succ']
  rfl

/-- **$n$-step Markov kernel Lyapunov decay bound** (Proposition 3.2 `\label{prop-lya}`, eq. (3.3)
`\label{lya}` & Remark 3.1) for `diegTransitionKernel` starting from an arbitrary initial state
$x_0 \in V_N$: when $K_2 < \lambda_1$ and $\tau > 0$, with $c = 1 + \tau(\lambda_1 - K_2) > 1$,
$\gamma = \frac{1 - c^{-2}}{\tau} > 0$, and $B = \frac{M}{1 - c^{-2}} \ge 0$, for all
$n \in \mathbb{N}$:
$\int_{V_N} \|y\|^2\,(P^n x_0)(\mathrm{d}y) \le c^{-2n} \|x_0\|^2 + B
\le e^{-\gamma (n \tau)} \|x_0\|^2 + B$. -/
theorem lintegral_norm_sq_diegTransitionKernel_pow_le {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {K₁ K₂ K₃ K₆ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) (hcoe : HasDriftCoercivity f K₂ K₃)
    (hbou : HasBoundedDiffusion g K₆) (hK₂ : K₂ < lambdaOne)
    {τ : ℝ} (hτ : 0 < τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (x₀ : GalerkinSpace N) (n : ℕ) :
    let c : ℝ := 1 + τ * (lambdaOne - K₂)
    let γ : ℝ := (1 - c⁻¹ ^ 2) / τ
    let M : ℝ := c⁻¹ ^ 2 * ((N : ℝ) * (τ * K₆ ^ 2)) + 2 * τ * max K₃ 0 * c⁻¹
    let B : ℝ := M / (1 - c⁻¹ ^ 2)
    0 < γ ∧ 0 ≤ B ∧
    (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(((diegTransitionKernel hf g hg hmon hτ.le hstep N) ^ n) x₀) ≤
      ENNReal.ofReal ((c⁻¹ ^ 2) ^ n) * ENNReal.ofReal (‖x₀‖ ^ 2) + ENNReal.ofReal B) ∧
    (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(((diegTransitionKernel hf g hg hmon hτ.le hstep N) ^ n) x₀) ≤
      ENNReal.ofReal (Real.exp (-γ * ((n : ℝ) * τ))) * ENNReal.ofReal (‖x₀‖ ^ 2) +
        ENNReal.ofReal B) := by
  intro c γ M B
  let κ := diegTransitionKernel hf g hg hmon hτ.le hstep N
  have hc_gt_one : 1 < c := by
    dsimp [c]
    have : 0 < τ * (lambdaOne - K₂) := mul_pos hτ (sub_pos.mpr hK₂)
    linarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  have hcinv_lt_one : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt_one
  have hcinv_sq_lt_one : c⁻¹ ^ 2 < 1 := by
    nlinarith [inv_pos.mpr hc_pos]
  have hdenom_pos : 0 < 1 - c⁻¹ ^ 2 := sub_pos.mpr hcinv_sq_lt_one
  have hγ_pos : 0 < γ := div_pos hdenom_pos hτ
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    have : 0 ≤ τ := hτ.le
    positivity
  have hB_nn : 0 ≤ B := div_nonneg hM_nn hdenom_pos.le
  have hmeas_sq : Measurable (fun y : GalerkinSpace N ↦ ENNReal.ofReal (‖y‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_pow 2).comp continuous_norm).measurable
  have hgeom : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂((κ ^ n) x₀) ≤
      ENNReal.ofReal ((c⁻¹ ^ 2) ^ n) * ENNReal.ofReal (‖x₀‖ ^ 2) + ENNReal.ofReal B := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, ENNReal.ofReal_one, one_mul]
      change ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(Kernel.id x₀) ≤ _
      rw [Kernel.id_apply, lintegral_dirac' _ hmeas_sq]
      exact le_self_add
    | succ n ih =>
      rw [← bind_kernel_pow_apply κ x₀ n,
        Measure.lintegral_bind (Kernel.aemeasurable κ) hmeas_sq.aemeasurable]
      have : IsMarkovKernel (κ ^ n) := inferInstance
      have hB_eq : ENNReal.ofReal (c⁻¹ ^ 2) * ENNReal.ofReal B + ENNReal.ofReal M =
          ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ ^ 2),
          ← ENNReal.ofReal_add (mul_nonneg (by positivity) hB_nn) hM_nn]
        congr 1
        dsimp [B]
        have hne : 1 - c⁻¹ ^ 2 ≠ 0 := hdenom_pos.ne'
        rw [eq_div_iff hne]
        calc (c⁻¹ ^ 2 * (M / (1 - c⁻¹ ^ 2)) + M) * (1 - c⁻¹ ^ 2)
            = c⁻¹ ^ 2 * (M / (1 - c⁻¹ ^ 2) * (1 - c⁻¹ ^ 2)) + M * (1 - c⁻¹ ^ 2) := by ring
          _ = c⁻¹ ^ 2 * M + M * (1 - c⁻¹ ^ 2) := by rw [div_mul_cancel₀ _ hne]
          _ = M := by ring
      calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(κ x)) ∂((κ ^ n) x₀)
          ≤ ∫⁻ x, (ENNReal.ofReal (c⁻¹ ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) +
              ENNReal.ofReal M) ∂((κ ^ n) x₀) :=
            lintegral_mono fun x ↦
              lintegral_norm_sq_diegTransitionKernel_le hf hg hmon hcoe hbou hτ.le hstep hc_pos x
        _ = ENNReal.ofReal (c⁻¹ ^ 2) *
              (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂((κ ^ n) x₀)) + ENNReal.ofReal M := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul _ hmeas_sq,
              lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (c⁻¹ ^ 2) *
              (ENNReal.ofReal ((c⁻¹ ^ 2) ^ n) * ENNReal.ofReal (‖x₀‖ ^ 2) + ENNReal.ofReal B) +
              ENNReal.ofReal M := by
            gcongr
        _ = ENNReal.ofReal ((c⁻¹ ^ 2) ^ (n + 1)) * ENNReal.ofReal (‖x₀‖ ^ 2) +
              ENNReal.ofReal B := by
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ ^ 2),
              ← pow_succ', add_assoc, hB_eq]
  refine ⟨hγ_pos, hB_nn, hgeom, hgeom.trans ?_⟩
  have hbase : c⁻¹ ^ 2 ≤ Real.exp (-γ * τ) := by
    have halg : c⁻¹ ^ 2 = -γ * τ + 1 := by
      dsimp [γ]
      field_simp [hτ.ne']
      ring
    rw [halg]
    exact Real.add_one_le_exp (-γ * τ)
  have hpow : (c⁻¹ ^ 2) ^ n ≤ Real.exp (-γ * ((n : ℝ) * τ)) := by
    calc (c⁻¹ ^ 2) ^ n ≤ (Real.exp (-γ * τ)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp (-γ * ((n : ℝ) * τ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  gcongr

/-- **$n$-step Markov kernel Lyapunov decay bound for an arbitrary initial probability
distribution** $\nu_0$ on $V_N$ (Proposition 3.2 `\label{prop-lya}`, eq. (3.3) `\label{lya}`):
$\int_{V_N} \|y\|^2\,(\nu_0 P^n)(\mathrm{d}y) \le
e^{-\gamma (n\tau)} \int_{V_N} \|x_0\|^2\,\nu_0(\mathrm{d}x_0) + B$. -/
theorem lintegral_norm_sq_diegTransitionKernel_pow_bind_le {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {K₁ K₂ K₃ K₆ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) (hcoe : HasDriftCoercivity f K₂ K₃)
    (hbou : HasBoundedDiffusion g K₆) (hK₂ : K₂ < lambdaOne)
    {τ : ℝ} (hτ : 0 < τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (ν₀ : Measure (GalerkinSpace N)) [IsProbabilityMeasure ν₀] (n : ℕ) :
    let c : ℝ := 1 + τ * (lambdaOne - K₂)
    let γ : ℝ := (1 - c⁻¹ ^ 2) / τ
    let M : ℝ := c⁻¹ ^ 2 * ((N : ℝ) * (τ * K₆ ^ 2)) + 2 * τ * max K₃ 0 * c⁻¹
    let B : ℝ := M / (1 - c⁻¹ ^ 2)
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2)
        ∂(ν₀.bind ((diegTransitionKernel hf g hg hmon hτ.le hstep N) ^ n)) ≤
      ENNReal.ofReal (Real.exp (-γ * ((n : ℝ) * τ))) *
          (∫⁻ x₀, ENNReal.ofReal (‖x₀‖ ^ 2) ∂ν₀) +
        ENNReal.ofReal B := by
  intro c γ M B
  let κ := diegTransitionKernel hf g hg hmon hτ.le hstep N
  have hmeas_sq : Measurable (fun y : GalerkinSpace N ↦ ENNReal.ofReal (‖y‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_pow 2).comp continuous_norm).measurable
  rw [Measure.lintegral_bind (Kernel.aemeasurable (κ ^ n)) hmeas_sq.aemeasurable]
  calc ∫⁻ x₀, (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂((κ ^ n) x₀)) ∂ν₀
      ≤ ∫⁻ x₀, (ENNReal.ofReal (Real.exp (-γ * ((n : ℝ) * τ))) * ENNReal.ofReal (‖x₀‖ ^ 2) +
          ENNReal.ofReal B) ∂ν₀ :=
        lintegral_mono fun x₀ ↦
          (lintegral_norm_sq_diegTransitionKernel_pow_le hf hg hmon hcoe hbou hK₂
            hτ hstep x₀ n).2.2.2
    _ = ENNReal.ofReal (Real.exp (-γ * ((n : ℝ) * τ))) *
          (∫⁻ x₀, ENNReal.ofReal (‖x₀‖ ^ 2) ∂ν₀) + ENNReal.ofReal B := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ hmeas_sq,
          lintegral_const, measure_univ, mul_one]

/-- Uniform second-moment bound for the $n$-step distribution $(P^n 0)$ starting at $0 \in V_N$:
when $K_2 < \lambda_1$ and $\tau > 0$, for all $n \in \mathbb{N}$,
$\int_{V_N} \|y\|^2\,(P^n 0)(\mathrm{d}y) \le \frac{M}{1 - c^{-2}}$ where
$c = 1 + \tau(\lambda_1 - K_2) > 1$. -/
theorem lintegral_norm_sq_diegTransitionKernel_pow_zero_le {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {K₁ K₂ K₃ K₆ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) (hcoe : HasDriftCoercivity f K₂ K₃)
    (hbou : HasBoundedDiffusion g K₆) (hK₂ : K₂ < lambdaOne)
    {τ : ℝ} (hτ : 0 < τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (n : ℕ) :
    let c : ℝ := 1 + τ * (lambdaOne - K₂)
    let M : ℝ := c⁻¹ ^ 2 * ((N : ℝ) * (τ * K₆ ^ 2)) + 2 * τ * max K₃ 0 * c⁻¹
    let B : ℝ := M / (1 - c⁻¹ ^ 2)
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(((diegTransitionKernel hf g hg hmon hτ.le hstep N) ^ n) 0) ≤
      ENNReal.ofReal B := by
  intro c M B
  have h := (lintegral_norm_sq_diegTransitionKernel_pow_le hf hg hmon hcoe hbou hK₂
    hτ hstep (0 : GalerkinSpace N) n).2.2.1
  rw [norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, mul_zero, zero_add] at h
  exact h

/-- Tightness of a family of measures on $V_N = \mathrm{GalerkinSpace}\,N$ with a uniform
second-moment bound $\int_{V_N} \|y\|^2\,\mathrm{d}\mu(y) \le B$. -/
theorem isTightMeasureSet_of_uniform_second_moment {N : ℕ}
    {S : Set (Measure (GalerkinSpace N))} {B : ℝ} (hB : 0 ≤ B)
    (hmom : ∀ μ ∈ S, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · refine ⟨∅, isCompact_empty, fun μ _ ↦ ?_⟩
    rw [hε_top]
    exact le_top
  · let δ : ℝ := ε.toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
    let R : ℝ := Real.sqrt (B / δ) + 1
    have hR_pos : 0 < R := by
      dsimp [R]
      linarith [Real.sqrt_nonneg (B / δ)]
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    have hB_le : B ≤ R ^ 2 * δ := by
      have hsqrt_le : Real.sqrt (B / δ) ≤ R := by dsimp [R]; linarith
      have hsq_le : (Real.sqrt (B / δ)) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt (div_nonneg hB hδ_pos.le)] at hsq_le
      exact (div_le_iff₀ hδ_pos).mp hsq_le
    refine ⟨Metric.closedBall (0 : GalerkinSpace N) R, isCompact_closedBall 0 R, fun μ hμ ↦ ?_⟩
    have hsub : (Metric.closedBall (0 : GalerkinSpace N) R)ᶜ ⊆
        {y : GalerkinSpace N | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖y‖ ^ 2)} := by
      intro y hy
      simp only [Metric.mem_closedBall, dist_zero_right, not_le, Set.mem_compl_iff] at hy
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR_pos.le hy.le 2)
    have hmeas_sq : Measurable (fun y : GalerkinSpace N ↦ ENNReal.ofReal (‖y‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((continuous_pow 2).comp continuous_norm).measurable
    have hmarkov : ENNReal.ofReal (R ^ 2) *
        μ (Metric.closedBall (0 : GalerkinSpace N) R)ᶜ ≤
        ENNReal.ofReal (R ^ 2) * ε := by
      have hmono : μ (Metric.closedBall (0 : GalerkinSpace N) R)ᶜ ≤
          μ {y : GalerkinSpace N | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖y‖ ^ 2)} :=
        measure_mono hsub
      calc ENNReal.ofReal (R ^ 2) * μ (Metric.closedBall (0 : GalerkinSpace N) R)ᶜ
          ≤ ENNReal.ofReal (R ^ 2) *
              μ {y : GalerkinSpace N | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖y‖ ^ 2)} := by
            gcongr
        _ ≤ ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂μ :=
            mul_meas_ge_le_lintegral hmeas_sq (ENNReal.ofReal (R ^ 2))
        _ ≤ ENNReal.ofReal B := hmom μ hμ
        _ ≤ ENNReal.ofReal (R ^ 2 * δ) := ENNReal.ofReal_le_ofReal hB_le
        _ = ENNReal.ofReal (R ^ 2) * ε := by
            rw [ENNReal.ofReal_mul hR2_pos.le, ENNReal.ofReal_toReal hε_top]
    have hR2_ne_zero : ENNReal.ofReal (R ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hR2_pos).ne'
    have hR2_ne_top : ENNReal.ofReal (R ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc μ (Metric.closedBall (0 : GalerkinSpace N) R)ᶜ
        = (ENNReal.ofReal (R ^ 2))⁻¹ *
            (ENNReal.ofReal (R ^ 2) * μ (Metric.closedBall (0 : GalerkinSpace N) R)ᶜ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hR2_ne_zero hR2_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (R ^ 2))⁻¹ * (ENNReal.ofReal (R ^ 2) * ε) := by gcongr
      _ = ε := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hR2_ne_zero hR2_ne_top, one_mul]

/-- **Krylov–Bogoliubov existence of an invariant probability measure for the DIEG transition
kernel** (Theorem 3.4 proof, lines 597–598): under Assumption 2.1 (`DriftAssumption`) with
$K_2 < \lambda_1$ and bounded continuous diffusion $g$, for any $N \in \mathbb{N}$ and $\tau > 0$
with $(K_1 - \lambda_1)\tau < 1$, the DIEG transition kernel $P$ admits an invariant probability
measure on $V_N$. -/
theorem exists_isInvariantProbMeasure_diegTransitionKernel {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {K₁ K₂ K₃ K₆ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) (hcoe : HasDriftCoercivity f K₂ K₃)
    (hbou : HasBoundedDiffusion g K₆) (hK₂ : K₂ < lambdaOne)
    {τ : ℝ} (hτ : 0 < τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    ∃ μ : Measure (GalerkinSpace N),
      IsInvariantProbMeasure (diegTransitionKernel hf g hg hmon hτ.le hstep N) μ := by
  let κ := diegTransitionKernel hf g hg hmon hτ.le hstep N
  have : IsFellerKernel κ := isFellerKernel_diegTransitionKernel hf g hg hmon hτ.le hstep N
  let c : ℝ := 1 + τ * (lambdaOne - K₂)
  let M : ℝ := c⁻¹ ^ 2 * ((N : ℝ) * (τ * K₆ ^ 2)) + 2 * τ * max K₃ 0 * c⁻¹
  let B : ℝ := M / (1 - c⁻¹ ^ 2)
  have hc_gt_one : 1 < c := by
    dsimp [c]
    have : 0 < τ * (lambdaOne - K₂) := mul_pos hτ (sub_pos.mpr hK₂)
    linarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  have hcinv_sq_lt_one : c⁻¹ ^ 2 < 1 := by
    have : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt_one
    nlinarith [inv_pos.mpr hc_pos]
  have hB_nn : 0 ≤ B := by
    dsimp [B, M]
    refine div_nonneg ?_ (sub_pos.mpr hcinv_sq_lt_one).le
    have : 0 ≤ τ := hτ.le
    positivity
  let μ₀ : ProbabilityMeasure (GalerkinSpace N) := ⟨Measure.dirac 0, inferInstance⟩
  let μs : ℕ → ProbabilityMeasure (GalerkinSpace N) := cesaroProbMeasure κ μ₀
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (GalerkinSpace N)) : Measure (GalerkinSpace N)) |
        μ ∈ Set.range μs} := by
    refine isTightMeasureSet_of_uniform_second_moment hB_nn ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    have hsmul : ∀ (r : ℝ≥0) (ν : Measure (GalerkinSpace N)), r • ν = (r : ℝ≥0∞) • ν :=
      fun _ _ ↦ rfl
    rw [show μs m = cesaroProbMeasure κ μ₀ m from rfl, coe_cesaroProbMeasure, hsmul,
      lintegral_smul_measure, lintegral_finsetSum_measure]
    have hk_le : ∀ k : ℕ,
        ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2)
          ∂(((bindProbMeasure κ)^[k] μ₀ : ProbabilityMeasure (GalerkinSpace N)) :
            Measure (GalerkinSpace N)) ≤ ENNReal.ofReal B := fun k ↦ by
      rw [iterate_bindProbMeasure, coe_bindProbMeasure]
      change ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2)
        ∂((Measure.dirac (0 : GalerkinSpace N)).bind (κ ^ k)) ≤ ENNReal.ofReal B
      rw [Measure.dirac_bind (Kernel.measurable (κ ^ k))]
      exact lintegral_norm_sq_diegTransitionKernel_pow_zero_le hf hg hmon hcoe hbou hK₂
        hτ hstep N k
    have hsum_le : ∑ k ∈ Finset.range (m + 1),
        ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2)
          ∂(((bindProbMeasure κ)^[k] μ₀ : ProbabilityMeasure (GalerkinSpace N)) :
            Measure (GalerkinSpace N)) ≤
        (m + 1 : ℝ≥0∞) * ENNReal.ofReal B := by
      calc ∑ k ∈ Finset.range (m + 1), _
          ≤ ∑ _k ∈ Finset.range (m + 1), ENNReal.ofReal B :=
            Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = (m + 1 : ℝ≥0∞) * ENNReal.ofReal B := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hne_zero : (m + 1 : ℝ≥0∞) ≠ 0 := by positivity
    have hne_top : (m + 1 : ℝ≥0∞) ≠ ⊤ := by
      rw [← Nat.cast_add_one]
      exact ENNReal.natCast_ne_top (m + 1)
    have hm_cast : ((((m + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) = (m + 1 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.coe_inv (by positivity : (m + 1 : ℝ≥0) ≠ 0), ENNReal.coe_add,
        ENNReal.coe_natCast, ENNReal.coe_one]
    rw [hm_cast]
    calc (m + 1 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (m + 1), _
        ≤ (m + 1 : ℝ≥0∞)⁻¹ * ((m + 1 : ℝ≥0∞) * ENNReal.ofReal B) := by gcongr
      _ = ((m + 1 : ℝ≥0∞)⁻¹ * (m + 1 : ℝ≥0∞)) * ENNReal.ofReal B := by rw [mul_assoc]
      _ = ENNReal.ofReal B := by rw [ENNReal.inv_mul_cancel hne_zero hne_top, one_mul]
  have hcompact : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ν, -, hcluster⟩ := hcompact (f := map μs atTop)
    (tendsto_principal.mpr (Eventually.of_forall fun m ↦ subset_closure (Set.mem_range_self m)))
  exact ⟨(ν : Measure (GalerkinSpace N)),
    ⟨ν.prop, invariant_of_mapClusterPt_cesaroProbMeasure κ hcluster⟩⟩

/-- **Theorem 3.4** (`\label{tm-spde}`, lines 590–599): under Assumptions 2.1 and 2.2 with
$K_2 < \lambda_1$, the DIEG scheme is uniquely ergodic for any $N \in \mathbb{N}$
and $\tau > 0$ (in particular any $\tau \in (0, 1)$) with $(K_1 - \lambda_1)\tau < 1$. -/
theorem dieg_uniquely_ergodic {f : ℝ → ℝ} {K₁ K₂ K₃ K₄ K₅ q : ℝ}
    (hf : DriftAssumption f K₁ K₂ K₃ K₄ K₅ q)
    {g : ℝ → ℝ} {K₆ : ℝ} (hg : DiffusionAssumption g K₆)
    (hK₂ : K₂ < lambdaOne) {τ : ℝ} (hτ : 0 < τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    IsUniquelyErgodicKernel
      (diegTransitionKernel hf.continuous_f g hg.continuous_g
        hf.oneSidedLipschitz hτ.le hstep N) := by
  rw [isUniquelyErgodicKernel_iff]
  obtain ⟨μ, hμ⟩ := exists_isInvariantProbMeasure_diegTransitionKernel hf.continuous_f
    hg.continuous_g hf.oneSidedLipschitz hf.coercive hg.hasBoundedDiffusion hK₂ hτ hstep N
  exact ⟨μ, hμ, fun ν hν ↦
    atMostOne_invariant_probMeasure_diegTransitionKernel hf.continuous_f hg
      hf.oneSidedLipschitz hτ hstep N hν hμ⟩

/-- **Theorem 3.4 (Cesàro $L^2(\mu)$ Ergodic Convergence)** (`\label{tm-spde}`, eq. (2.20)
`\label{df-erg}`): under Assumptions 2.1 and 2.2 with $K_2 < \lambda_1$ and
$(K_1 - \lambda_1)\tau < 1$, the DIEG kernel admits a unique invariant probability measure $\mu$,
which is ergodic and satisfies the Cesàro $L^2(\mu)$ ergodic limit (2.20). -/
theorem dieg_hasCesaroL2ErgodicLimit {f : ℝ → ℝ} {K₁ K₂ K₃ K₄ K₅ q : ℝ}
    (hf : DriftAssumption f K₁ K₂ K₃ K₄ K₅ q)
    {g : ℝ → ℝ} {K₆ : ℝ} (hg : DiffusionAssumption g K₆)
    (hK₂ : K₂ < lambdaOne) {τ : ℝ} (hτ : 0 < τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    let κ := diegTransitionKernel hf.continuous_f g hg.continuous_g
      hf.oneSidedLipschitz hτ.le hstep N
    ∃ μ : Measure (GalerkinSpace N),
      IsInvariantProbMeasure κ μ ∧
      (∀ ν : Measure (GalerkinSpace N), IsInvariantProbMeasure κ ν → ν = μ) ∧
      IsErgodicInvariantMeasure κ μ ∧
      HasCesaroL2ErgodicLimit κ μ := by
  intro κ
  have huniq := dieg_uniquely_ergodic hf hg hK₂ hτ hstep N
  obtain ⟨μ, hμ, huniq_μ⟩ := isUniquelyErgodicKernel_iff.mp huniq
  exact ⟨μ, hμ, huniq_μ, huniq.isErgodicInvariantMeasure hμ,
    huniq.hasCesaroL2ErgodicLimit hμ⟩

/-! ### 3. Remark 2.1, Theorem 3.5, and Section 4 Benchmark Verification -/

/-- The cubic Allen–Cahn drift $f_\epsilon(\xi) := \epsilon^{-2} (\xi - \xi^3)$ from eq. (2.4)
(`\label{ac}`, Remark 2.1 line 245, and Theorem 3.5 line 612). -/
noncomputable def allenCahnDrift (ε : ℝ) (ξ : ℝ) : ℝ :=
  (ε ^ 2)⁻¹ * (ξ - ξ ^ 3)

theorem allenCahnDrift_def (ε : ℝ) (ξ : ℝ) :
    allenCahnDrift ε ξ = (ε ^ 2)⁻¹ * (ξ - ξ ^ 3) := by rfl

@[simp]
theorem allenCahnDrift_apply (ε : ℝ) (ξ : ℝ) :
    allenCahnDrift ε ξ = (ε ^ 2)⁻¹ * (ξ - ξ ^ 3) := by rfl

theorem continuous_allenCahnDrift (ε : ℝ) : Continuous (allenCahnDrift ε) :=
  continuous_const.mul (continuous_id.sub (continuous_pow 3))

/-- One-sided Lipschitz condition (2.5) for the Allen–Cahn drift
$f_\epsilon(\xi) = \epsilon^{-2}(\xi - \xi^3)$ with $K_1 = \epsilon^{-2}$ (Theorem 3.5 proof,
line 614). -/
theorem hasOneSidedLipschitz_allenCahnDrift (ε : ℝ) :
    HasOneSidedLipschitz (allenCahnDrift ε) (ε ^ 2)⁻¹ := by
  rw [hasOneSidedLipschitz_iff]
  intro ξ η
  simp only [allenCahnDrift_apply]
  have hid : ((ε ^ 2)⁻¹ * (ξ - ξ ^ 3) - (ε ^ 2)⁻¹ * (η - η ^ 3)) * (ξ - η) =
      (ε ^ 2)⁻¹ * (ξ - η) ^ 2 -
        (ε ^ 2)⁻¹ * (ξ - η) ^ 2 * ((ξ + η / 2) ^ 2 + 3 / 4 * η ^ 2) := by ring
  have hnn : 0 ≤ (ε ^ 2)⁻¹ * (ξ - η) ^ 2 * ((ξ + η / 2) ^ 2 + 3 / 4 * η ^ 2) := by
    positivity
  linarith

/-- Coercivity condition (2.6) for the Allen–Cahn drift
$f_\epsilon(\xi) = \epsilon^{-2}(\xi - \xi^3)$: for any $\epsilon \neq 0$ and any scalar
$K_2 \in \mathbb{R}$,
$f_\epsilon(\xi)\xi \le K_2 |\xi|^2 + \frac{(\epsilon^{-2} - K_2)^2}{4 \epsilon^{-2}}$
(Theorem 3.5 proof, line 615). -/
theorem hasDriftCoercivity_allenCahnDrift {ε : ℝ} (hε : ε ≠ 0) (K₂ : ℝ) :
    HasDriftCoercivity (allenCahnDrift ε) K₂
      (((ε ^ 2)⁻¹ - K₂) ^ 2 / (4 * (ε ^ 2)⁻¹)) := by
  rw [hasDriftCoercivity_iff]
  intro ξ
  simp only [allenCahnDrift_apply, sq_abs]
  set a : ℝ := (ε ^ 2)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (sq_pos_of_ne_zero hε)
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hid : a * (ξ - ξ ^ 3) * ξ =
      K₂ * ξ ^ 2 + (a - K₂) ^ 2 / (4 * a) -
        a * (ξ ^ 2 - (a - K₂) / (2 * a)) ^ 2 := by
    field_simp [ha_ne]
    ring
  have hnn : 0 ≤ a * (ξ ^ 2 - (a - K₂) / (2 * a)) ^ 2 := by positivity
  linarith

/-- Polynomial growth condition (2.7) for the Allen–Cahn drift
$f_\epsilon(\xi) = \epsilon^{-2}(\xi - \xi^3)$ with $q = 3$, $K_4 = 2\epsilon^{-2}$, and
$K_5 = \epsilon^{-2}$ (Theorem 3.5 proof, line 614). -/
theorem hasPolynomialGrowth_allenCahnDrift (ε : ℝ) :
    HasPolynomialGrowth (allenCahnDrift ε) (2 * (ε ^ 2)⁻¹) (ε ^ 2)⁻¹ 3 := by
  rw [hasPolynomialGrowth_iff]
  refine ⟨by norm_num, fun ξ ↦ ?_⟩
  simp only [allenCahnDrift_apply]
  have ha_nn : 0 ≤ (ε ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg ε)
  have hpow3 : (|ξ| : ℝ) ^ (3 : ℝ) = |ξ| ^ (3 : ℕ) := Real.rpow_natCast |ξ| 3
  rw [hpow3, abs_mul, abs_of_nonneg ha_nn]
  have htri : |ξ - ξ ^ 3| ≤ |ξ| + |ξ| ^ 3 := by
    calc |ξ - ξ ^ 3| = |ξ + -(ξ ^ 3)| := by ring_nf
      _ ≤ |ξ| + |-(ξ ^ 3)| := abs_add_le ξ (-(ξ ^ 3))
      _ = |ξ| + |ξ| ^ 3 := by rw [abs_neg, abs_pow]
  have hlin_le_cube : |ξ| ≤ |ξ| ^ 3 + 1 := by
    set t : ℝ := |ξ|
    have ht : 0 ≤ t := abs_nonneg ξ
    rcases le_total t 1 with ht1 | h1t
    · have : 0 ≤ t ^ 3 := by positivity
      linarith
    · have : 0 ≤ t * (t - 1) * (t + 1) := by
        have : 0 ≤ t - 1 := sub_nonneg.mpr h1t
        positivity
      have hid : t ^ 3 + 1 - t = t * (t - 1) * (t + 1) + 1 := by ring
      linarith
  have hbound : |ξ - ξ ^ 3| ≤ 2 * |ξ| ^ 3 + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbound ha_nn
  linarith

/-- **Remark 2.1** (lines 244–246 & 611–616): for any $\epsilon \neq 0$ and any scalar
$K_2 \in \mathbb{R}$, the Allen–Cahn drift $f_\epsilon(\xi) = \epsilon^{-2}(\xi - \xi^3)$
satisfies Assumption 2.1 (`DriftAssumption`) with $K_1 = \epsilon^{-2}$, $K_2$,
$K_3 = \frac{(\epsilon^{-2} - K_2)^2}{4\epsilon^{-2}}$, $K_4 = 2\epsilon^{-2}$,
$K_5 = \epsilon^{-2}$, and $q = 3$. -/
theorem driftAssumption_allenCahnDrift {ε : ℝ} (hε : ε ≠ 0) (K₂ : ℝ) :
    DriftAssumption (allenCahnDrift ε) (ε ^ 2)⁻¹ K₂
      (((ε ^ 2)⁻¹ - K₂) ^ 2 / (4 * (ε ^ 2)⁻¹))
      (2 * (ε ^ 2)⁻¹) (ε ^ 2)⁻¹ 3 where
  continuous_f := continuous_allenCahnDrift ε
  oneSidedLipschitz := hasOneSidedLipschitz_allenCahnDrift ε
  coercive := hasDriftCoercivity_allenCahnDrift hε K₂
  polyGrowth := hasPolynomialGrowth_allenCahnDrift ε

/-- **Theorem 3.5** (`\label{tm-ac}`, lines 605–616): under Assumption 2.2 (`DiffusionAssumption`),
for any interface thickness $\epsilon > 0$, spectral dimension $N \in \mathbb{N}$, and step size
$\tau > 0$ (in particular $\tau \in (0, 1)$) satisfying $(\epsilon^{-2} - \lambda_1)\tau < 1$,
the DIEG scheme applied to the 1D stochastic Allen–Cahn equation (2.4) is uniquely ergodic. -/
theorem allenCahn_dieg_uniquely_ergodic {g : ℝ → ℝ} {K₆ : ℝ}
    (hg : DiffusionAssumption g K₆) {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ)
    (hstep : 0 < 1 + τ * (lambdaOne - (ε ^ 2)⁻¹)) (N : ℕ) :
    IsUniquelyErgodicKernel
      (diegTransitionKernel (continuous_allenCahnDrift ε) g hg.continuous_g
        (hasOneSidedLipschitz_allenCahnDrift ε) hτ.le hstep N) := by
  have hK₂ : (-1 : ℝ) < lambdaOne := by
    linarith [lambdaOne_pos]
  exact dieg_uniquely_ergodic (driftAssumption_allenCahnDrift hε.ne' (-1))
    hg hK₂ hτ hstep N

/-- **Theorem 3.5 (Cesàro $L^2(\mu)$ Ergodic Convergence for Stochastic Allen–Cahn)**
(`\label{tm-ac}`, eq. (2.20) `\label{df-erg}`): for any $\epsilon > 0$, $\tau > 0$ with
$(\epsilon^{-2} - \lambda_1)\tau < 1$, and Assumption 2.2, the Allen–Cahn DIEG kernel admits a
unique invariant probability measure $\mu$, which is ergodic and satisfies eq. (2.20). -/
theorem allenCahn_dieg_hasCesaroL2ErgodicLimit {g : ℝ → ℝ} {K₆ : ℝ}
    (hg : DiffusionAssumption g K₆) {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ)
    (hstep : 0 < 1 + τ * (lambdaOne - (ε ^ 2)⁻¹)) (N : ℕ) :
    let κ := diegTransitionKernel (continuous_allenCahnDrift ε) g hg.continuous_g
      (hasOneSidedLipschitz_allenCahnDrift ε) hτ.le hstep N
    ∃ μ : Measure (GalerkinSpace N),
      IsInvariantProbMeasure κ μ ∧
      (∀ ν : Measure (GalerkinSpace N), IsInvariantProbMeasure κ ν → ν = μ) ∧
      IsErgodicInvariantMeasure κ μ ∧
      HasCesaroL2ErgodicLimit κ μ := by
  have hK₂ : (-1 : ℝ) < lambdaOne := by
    linarith [lambdaOne_pos]
  exact dieg_hasCesaroL2ErgodicLimit (driftAssumption_allenCahnDrift hε.ne' (-1))
    hg hK₂ hτ hstep N

/-- The concrete diffusion coefficient $g(\xi) = 2 + \sin(\xi^2)$ from the Section 4 numerical
experiments (line 626). -/
noncomputable def benchmarkDiffusion (ξ : ℝ) : ℝ :=
  2 + Real.sin (ξ ^ 2)

theorem benchmarkDiffusion_def (ξ : ℝ) :
    benchmarkDiffusion ξ = 2 + Real.sin (ξ ^ 2) := by rfl

@[simp]
theorem benchmarkDiffusion_apply (ξ : ℝ) :
    benchmarkDiffusion ξ = 2 + Real.sin (ξ ^ 2) := by rfl

/-- Verification of Assumption 2.2 (`DiffusionAssumption`) for the Section 4 diffusion
$g(\xi) = 2 + \sin(\xi^2)$ with upper bound $K_6 = 3$ (since $1 \le 2 + \sin(\xi^2) \le 3$). -/
theorem diffusionAssumption_benchmarkDiffusion :
    DiffusionAssumption benchmarkDiffusion 3 where
  continuous_g := continuous_const.add (Real.continuous_sin.comp (continuous_pow 2))
  nonzeroBounded := hasNonzeroBoundedDiffusion_iff.2 ⟨by norm_num, fun ξ ↦ by
    simp only [benchmarkDiffusion_apply]
    have hlow : -1 ≤ Real.sin (ξ ^ 2) := Real.neg_one_le_sin (ξ ^ 2)
    have hhigh : Real.sin (ξ ^ 2) ≤ 1 := Real.sin_le_one (ξ ^ 2)
    have hpos : 1 ≤ 2 + Real.sin (ξ ^ 2) := by linarith
    refine ⟨by linarith, ?_⟩
    rw [abs_of_pos (by linarith)]
    linarith⟩

/-- Verification of the step-size stability condition $(\epsilon^{-2} - \lambda_1)\tau < 1$ for the
Section 4 numerical parameters $\epsilon = 1 / 2$ ($0.5$) and $\tau = 1 / 20$ ($0.05$)
(lines 626–628). -/
theorem benchmark_step_cond :
    0 < 1 + (1 / 20 : ℝ) * (lambdaOne - ((1 / 2 : ℝ) ^ 2)⁻¹) := by
  linarith [lambdaOne_pos]

/-- **Section 4 Benchmark Instantiation** (lines 626–644): the DIEG scheme applied to the 1D
stochastic Allen–Cahn equation with $\epsilon = 1 / 2$, $g(\xi) = 2 + \sin(\xi^2)$,
$\tau = 1 / 20$, and $N = 10$ satisfies all hypotheses of Theorems 3.4 and 3.5 jointly and is
uniquely ergodic on $V_{10}$. -/
theorem benchmark_allenCahn_uniquely_ergodic :
    IsUniquelyErgodicKernel
      (diegTransitionKernel (continuous_allenCahnDrift (1 / 2)) benchmarkDiffusion
        diffusionAssumption_benchmarkDiffusion.continuous_g
        (hasOneSidedLipschitz_allenCahnDrift (1 / 2))
        (by norm_num : (0 : ℝ) ≤ 1 / 20) benchmark_step_cond 10) :=
  allenCahn_dieg_uniquely_ergodic diffusionAssumption_benchmarkDiffusion
    (by norm_num) (by norm_num) benchmark_step_cond 10

/-- **Section 4 Benchmark Cesàro $L^2(\mu)$ Ergodicity** (lines 626–644): the Section 4 Allen–Cahn
DIEG Markov kernel admits a unique invariant probability measure $\mu$ on $V_{10}$, which is
ergodic and satisfies the Cesàro $L^2(\mu)$ ergodic limit (2.20). -/
theorem benchmark_allenCahn_hasCesaroL2ErgodicLimit :
    let κ := diegTransitionKernel (continuous_allenCahnDrift (1 / 2)) benchmarkDiffusion
      diffusionAssumption_benchmarkDiffusion.continuous_g
      (hasOneSidedLipschitz_allenCahnDrift (1 / 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 20) benchmark_step_cond 10
    ∃ μ : Measure (GalerkinSpace 10),
      IsInvariantProbMeasure κ μ ∧
      (∀ ν : Measure (GalerkinSpace 10), IsInvariantProbMeasure κ ν → ν = μ) ∧
      IsErgodicInvariantMeasure κ μ ∧
      HasCesaroL2ErgodicLimit κ μ :=
  allenCahn_dieg_hasCesaroL2ErgodicLimit diffusionAssumption_benchmarkDiffusion
    (by norm_num) (by norm_num) benchmark_step_cond 10

end Papers.arxiv_2408_02935
