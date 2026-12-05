module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MixingCutoff.ContinuousChain
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Data.Matrix.Mul

/-!
# Markov Chain Basics: Balance Equations, Regularity, and Finite-State Ergodicity

Foundational Markov chain theory on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`ProbabilityTheory.Kernel`, `TauCeti.Probability.markovChainLaw`, `ProbabilityTheory.probTvDist`,
`ProbabilityTheory.IsStochasticMatrix`, `Matrix.statePeriod`, `IsDoeblinMinorized`):

* **Definitions**: `IsErgodicMarkovKernel`, `HasTransitionDensity`, `transitionDensityKernel`,
  `SatisfiesGeneralBalanceDensity`, `SatisfiesDetailedBalanceDensity`, and the event-supremum
  characterization `probTvDist_eq_sSup_measurableSet`.
* **Time-step marginals**: `markovChain_marginal_eq`, `HasTransitionDensity.comp`,
  `HasTransitionDensity.pow_succ`, `markovChain_marginal_density`, and
  `finite_markovChain_marginal_vecMul`.
* **Invariance of limit distributions**: `isInvariant_of_isErgodicMarkovKernel`,
  `markovChain_stationary_all_steps`, and `markovChain_stationary_of_isErgodicMarkovKernel`.
* **Detailed balance implies general balance**: `detailedBalance_implies_generalBalance_density`,
  `invariant_of_generalBalanceDensity`, `isReversible_of_detailedBalanceDensity`,
  `detailedBalance_implies_invariant`, and `detailedBalance_implies_stationary_matrix`.
* **Regularity & variational total variation**: `exists_pow_pos_of_irreducible_aperiodic` and
  `probTvDist_eq_half_sSup_integral`.
* **Finite-state geometric ergodicity**: `finite_markovChain_ergodicity`,
  `finite_markovChain_ergodicity_vec`, `isErgodicMarkovKernel_of_irreducible_aperiodic`,
  and the three-state weather chain witness (`weatherMatrix`).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2405_16359

/-! ### Core Definitions -/

section CoreDefinitions

variable {E : Type*} [MeasurableSpace E]

/-- A kernel $\kappa$ on $E$ is *ergodic* with limit probability measure $\pi$ if
$(\kappa^n \circ_m \mu_0)(A) \to \pi(A)$ for every initial probability measure $\mu_0$ and
measurable event $A \subseteq E$. -/
def IsErgodicMarkovKernel (κ : Kernel E E) (π : Measure E) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ (μ₀ : Measure E) [IsProbabilityMeasure μ₀] ⦃A : Set E⦄, MeasurableSet A →
      Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel E E) ∘ₘ μ₀).real A) atTop (𝓝 (π.real A))
/-- Definitional unfolding of `IsErgodicMarkovKernel`. -/
theorem isErgodicMarkovKernel_def (κ : Kernel E E) (π : Measure E) :
    IsErgodicMarkovKernel κ π = (IsProbabilityMeasure π ∧
      ∀ (μ₀ : Measure E) [IsProbabilityMeasure μ₀] ⦃A : Set E⦄, MeasurableSet A →
        Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel E E) ∘ₘ μ₀).real A) atTop (𝓝 (π.real A))) := rfl
/-- Characterization of `IsErgodicMarkovKernel`. -/
@[simp] theorem isErgodicMarkovKernel_iff {κ : Kernel E E} {π : Measure E} :
    IsErgodicMarkovKernel κ π ↔ IsProbabilityMeasure π ∧
      ∀ (μ₀ : Measure E) [IsProbabilityMeasure μ₀] ⦃A : Set E⦄, MeasurableSet A →
        Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel E E) ∘ₘ μ₀).real A) atTop (𝓝 (π.real A)) := Iff.rfl

/-- Total-variation convergence from every initial probability law implies setwise ergodicity. -/
theorem isErgodicMarkovKernel_of_tendsto_probTvDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π]
    (hconv : ∀ (μ₀ : Measure E) [IsProbabilityMeasure μ₀],
      Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π) atTop (𝓝 0)) :
    IsErgodicMarkovKernel κ π := by
  refine ⟨‹IsProbabilityMeasure π›, fun μ₀ _ A hA ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv μ₀) ε hε
  refine ⟨N, fun n hn ↦ (Real.dist_eq _ _).trans_lt
    ((abs_measureReal_sub_le_probTvDist _ _ hA).trans_lt ?_)⟩
  simpa [Real.dist_eq, abs_of_nonneg (probTvDist_nonneg _ _)] using hN n hn

/-- A kernel $\kappa$ has transition density $p$ with respect to $\mu$ if
$\kappa(x, \cdot) = \mu.\mathrm{withDensity}(z \mapsto \mathrm{ENNReal.ofReal}(p(x, z)))$. -/
def HasTransitionDensity (κ : Kernel E E) (μ : Measure E) (p : E → E → ℝ) : Prop :=
  ∀ x : E, κ x = μ.withDensity (fun z ↦ ENNReal.ofReal (p x z))
/-- Definitional unfolding of `HasTransitionDensity`. -/
theorem hasTransitionDensity_def (κ : Kernel E E) (μ : Measure E) (p : E → E → ℝ) :
    HasTransitionDensity κ μ p =
      ∀ x : E, κ x = μ.withDensity (fun z ↦ ENNReal.ofReal (p x z)) := rfl
/-- Pointwise characterization of `HasTransitionDensity`. -/
@[simp] theorem hasTransitionDensity_iff {κ : Kernel E E} {μ : Measure E} {p : E → E → ℝ} :
    HasTransitionDensity κ μ p ↔
      ∀ x : E, κ x = μ.withDensity (fun z ↦ ENNReal.ofReal (p x z)) := Iff.rfl
/-- Setwise Lebesgue integral evaluation of a kernel with a transition density. -/
theorem HasTransitionDensity.apply_eq_lintegral {κ : Kernel E E} {μ : Measure E}
    {p : E → E → ℝ} (h : HasTransitionDensity κ μ p) (x : E) {A : Set E} (hA : MeasurableSet A) :
    κ x A = ∫⁻ z in A, ENNReal.ofReal (p x z) ∂μ := by rw [h x, withDensity_apply _ hA]
/-- Setwise Bochner integral evaluation of a kernel with an integrable nonnegative density. -/
theorem HasTransitionDensity.measureReal_eq_integral {κ : Kernel E E} {μ : Measure E}
    {p : E → E → ℝ} (h : HasTransitionDensity κ μ p) {x : E}
    (hnonneg : ∀ z, 0 ≤ p x z) (hint : Integrable (p x) μ) {A : Set E} (hA : MeasurableSet A) :
    (κ x).real A = ∫ z in A, p x z ∂μ := by
  rw [Measure.real, h.apply_eq_lintegral x hA,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun z _ ↦ hnonneg z)]

/-- Transition kernel on $(E, \mu)$ induced by a real-valued transition density $p$. -/
noncomputable def transitionDensityKernel (μ : Measure E) [SFinite μ]
    (p : E → E → ℝ) : Kernel E E :=
  proposalDensityKernel μ (fun x z ↦ ENNReal.ofReal (p x z))
/-- Definitional unfolding of `transitionDensityKernel`. -/
theorem transitionDensityKernel_def (μ : Measure E) [SFinite μ] (p : E → E → ℝ) :
    transitionDensityKernel μ p =
      proposalDensityKernel μ (fun x z ↦ ENNReal.ofReal (p x z)) := rfl
/-- Pointwise evaluation of `transitionDensityKernel` for a jointly measurable density $p$. -/
theorem transitionDensityKernel_apply (μ : Measure E) [SFinite μ] {p : E → E → ℝ}
    (hp : Measurable (Function.uncurry p)) (x : E) :
    transitionDensityKernel μ p x = μ.withDensity (fun z ↦ ENNReal.ofReal (p x z)) :=
  proposalDensityKernel_apply μ (show Measurable (Function.uncurry fun x z ↦
    ENNReal.ofReal (p x z)) from hp.ennreal_ofReal) x
/-- A jointly measurable transition density induces a kernel satisfying `HasTransitionDensity`. -/
theorem hasTransitionDensity_transitionDensityKernel (μ : Measure E) [SFinite μ]
    {p : E → E → ℝ} (hp : Measurable (Function.uncurry p)) :
    HasTransitionDensity (transitionDensityKernel μ p) μ p :=
  fun x ↦ transitionDensityKernel_apply μ hp x
/-- A jointly measurable nonnegative transition density integrating to $1$ is Markov. -/
theorem isMarkovKernel_transitionDensityKernel (μ : Measure E) [SFinite μ] {p : E → E → ℝ}
    (hp : Measurable (Function.uncurry p)) (hnonneg : ∀ x z, 0 ≤ p x z)
    (hint : ∀ x, Integrable (p x) μ) (hprob : ∀ x, ∫ z, p x z ∂μ = 1) :
    IsMarkovKernel (transitionDensityKernel μ p) := by
  refine isMarkovKernel_proposalDensityKernel μ (show Measurable (Function.uncurry fun x z ↦
    ENNReal.ofReal (p x z)) from hp.ennreal_ofReal) fun x ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hint x) (ae_of_all _ (hnonneg x)), hprob x,
    ENNReal.ofReal_one]

/-- General balance equation: $\pi(x) = \int_E \pi(z)\,p(z, x)\,d\mu(z)$ for all $x \in E$. -/
def SatisfiesGeneralBalanceDensity (μ : Measure E) (p : E → E → ℝ) (π : E → ℝ) : Prop :=
  ∀ x : E, π x = ∫ z, π z * p z x ∂μ
/-- Definitional unfolding of `SatisfiesGeneralBalanceDensity`. -/
theorem satisfiesGeneralBalanceDensity_def (μ : Measure E) (p : E → E → ℝ) (π : E → ℝ) :
    SatisfiesGeneralBalanceDensity μ p π = ∀ x : E, π x = ∫ z, π z * p z x ∂μ := rfl
/-- Pointwise characterization of `SatisfiesGeneralBalanceDensity`. -/
@[simp] theorem satisfiesGeneralBalanceDensity_iff {μ : Measure E} {p : E → E → ℝ} {π : E → ℝ} :
    SatisfiesGeneralBalanceDensity μ p π ↔ ∀ x : E, π x = ∫ z, π z * p z x ∂μ := Iff.rfl

/-- Detailed balance equation: $\pi(x)\,p(x, z) = \pi(z)\,p(z, x)$ for all $x, z$. -/
def SatisfiesDetailedBalanceDensity {α : Type*} (p : α → α → ℝ) (π : α → ℝ) : Prop :=
  ∀ x z : α, π x * p x z = π z * p z x
/-- Definitional unfolding of `SatisfiesDetailedBalanceDensity`. -/
theorem satisfiesDetailedBalanceDensity_def {α : Type*} (p : α → α → ℝ) (π : α → ℝ) :
    SatisfiesDetailedBalanceDensity p π = ∀ x z : α, π x * p x z = π z * p z x := rfl
/-- Pointwise characterization of `SatisfiesDetailedBalanceDensity`. -/
@[simp] theorem satisfiesDetailedBalanceDensity_iff {α : Type*} {p : α → α → ℝ} {π : α → ℝ} :
    SatisfiesDetailedBalanceDensity p π ↔ ∀ x z : α, π x * p x z = π z * p z x := Iff.rfl

/-- Set-supremum form of normalized total variation distance between probability measures. -/
theorem probTvDist_eq_sSup_measurableSet (ν₁ ν₂ : Measure E)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    probTvDist ν₁ ν₂ =
      sSup {r : ℝ | ∃ A : Set E, MeasurableSet A ∧ r = |ν₁.real A - ν₂.real A|} := by
  set S : Set ℝ := {r : ℝ | ∃ A : Set E, MeasurableSet A ∧ r = |ν₁.real A - ν₂.real A|}
  have hbd : ∀ r ∈ S, r ≤ probTvDist ν₁ ν₂ := by
    rintro _ ⟨A, hA, rfl⟩; exact abs_measureReal_sub_le_probTvDist ν₁ ν₂ hA
  have hbdd : BddAbove S := ⟨probTvDist ν₁ ν₂, hbd⟩
  have h0le : 0 ≤ sSup S := le_csSup hbdd ⟨∅, MeasurableSet.empty, by simp⟩
  refine le_antisymm ?_ (Real.sSup_le hbd (probTvDist_nonneg ν₁ ν₂))
  rw [probTvDist_eq_iSup_abs_measureReal_sub ν₁ ν₂]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]; exact le_csSup hbdd ⟨A, hA, rfl⟩
  · simpa [hA] using h0le

end CoreDefinitions

/-! ### Marginals, Chapman–Kolmogorov Density Propagation, and Finite Transition Matrices -/

section Marginals

variable {E : Type*} [MeasurableSpace E]

private lemma comp_withDensity_eq_withDensity {μ : Measure E} [SigmaFinite μ]
    {κ : Kernel E E} [IsFiniteKernel κ] {f : E → ℝ} {p : E → E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hfin : IsFiniteMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))))
    (hp_meas : Measurable (Function.uncurry p)) (hp_nonneg : ∀ z x, 0 ≤ p z x)
    (hκ : HasTransitionDensity κ μ p) :
    κ ∘ₘ (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (∫ z, f z * p z x ∂μ)) := by
  let g : E → ℝ≥0∞ := fun x ↦ ∫⁻ z, ENNReal.ofReal (f z * p z x) ∂μ
  have hfp_meas : Measurable (Function.uncurry fun z x ↦ ENNReal.ofReal (f z * p z x)) :=
    ((hf_meas.comp measurable_fst).mul hp_meas).ennreal_ofReal
  have hcomp_eq : κ ∘ₘ (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))) = μ.withDensity g := by
    ext A hA
    rw [Measure.bind_apply hA κ.aemeasurable, withDensity_apply g hA,
      lintegral_withDensity_eq_lintegral_mul μ hf_meas.ennreal_ofReal (κ.measurable_coe hA)]
    have hmul (z : E) : ENNReal.ofReal (f z) * ∫⁻ x in A, ENNReal.ofReal (p z x) ∂μ =
        ∫⁻ x in A, ENNReal.ofReal (f z * p z x) ∂μ := by
      rw [← lintegral_const_mul _ hp_meas.of_uncurry_left.ennreal_ofReal]
      exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hf_nonneg z)).symm
    simp_rw [Pi.mul_apply, hκ.apply_eq_lintegral _ hA, hmul]
    exact lintegral_lintegral_swap (μ := μ) (ν := μ.restrict A) hfp_meas.aemeasurable
  have hg_lt_top : ∫⁻ x, g x ∂μ < ⊤ := by
    have hlt : (κ ∘ₘ (μ.withDensity (fun z ↦ ENNReal.ofReal (f z)))) Set.univ < ⊤ :=
      measure_lt_top _ _
    rwa [hcomp_eq, withDensity_apply g MeasurableSet.univ, Measure.restrict_univ] at hlt
  rw [hcomp_eq]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_lt_top hfp_meas.lintegral_prod_left' hg_lt_top.ne] with x hx
  have hzx_nonneg (z : E) : 0 ≤ f z * p z x := mul_nonneg (hf_nonneg z) (hp_nonneg z x)
  have hint : Integrable (fun z ↦ f z * p z x) μ :=
    ⟨(hf_meas.mul hp_meas.of_uncurry_right).aestronglyMeasurable, by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hzx_nonneg _)] using hx⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hzx_nonneg)).symm

/-- The time-$n$ marginal of a homogeneous Markov chain started from $\pi_0$ equals
$(\kappa^n) \circ_m \pi_0$. -/
theorem markovChain_marginal_eq (π₀ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    (markovChainLaw π₀ κ).map (fun ω ↦ ω n) = (κ ^ n : Kernel E E) ∘ₘ π₀ :=
  Measure.markovChainLaw_map_eval π₀ κ n

/-- Chapman–Kolmogorov composition law for transition densities. -/
theorem HasTransitionDensity.comp {μ : Measure E} [SigmaFinite μ]
    {κ₁ κ₂ : Kernel E E} [IsFiniteKernel κ₁] [IsFiniteKernel κ₂]
    {p₁ p₂ : E → E → ℝ} (hp₁_meas : Measurable (Function.uncurry p₁))
    (hp₁_nonneg : ∀ x z, 0 ≤ p₁ x z) (hp₂_meas : Measurable (Function.uncurry p₂))
    (hp₂_nonneg : ∀ z y, 0 ≤ p₂ z y) (hκ₁ : HasTransitionDensity κ₁ μ p₁)
    (hκ₂ : HasTransitionDensity κ₂ μ p₂) :
    HasTransitionDensity (κ₂ ∘ₖ κ₁) μ (fun x y ↦ ∫ z, p₁ x z * p₂ z y ∂μ) := fun x ↦ by
  have hfin : IsFiniteMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (p₁ x z))) := by
    rw [← hκ₁ x]; infer_instance
  rw [Kernel.comp_apply, hκ₁ x]
  exact comp_withDensity_eq_withDensity hp₁_meas.of_uncurry_left (hp₁_nonneg x) hfin
    hp₂_meas hp₂_nonneg hκ₂

/-- Inductive $(n + 1)$-step transition density relation for kernel powers. -/
theorem HasTransitionDensity.pow_succ {μ : Measure E} [SigmaFinite μ]
    {κ : Kernel E E} [IsFiniteKernel κ] {p pₙ : E → E → ℝ} {n : ℕ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nonneg : ∀ z y, 0 ≤ p z y)
    (hpₙ_meas : Measurable (Function.uncurry pₙ)) (hpₙ_nonneg : ∀ x z, 0 ≤ pₙ x z)
    (hκ : HasTransitionDensity κ μ p) (hκn : HasTransitionDensity (κ ^ n) μ pₙ) :
    HasTransitionDensity (κ ^ (n + 1)) μ (fun x y ↦ ∫ z, pₙ x z * p z y ∂μ) := by
  rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]
  exact hκn.comp hpₙ_meas hpₙ_nonneg hp_meas hp_nonneg hκ

/-- Time-$n$ marginal density propagation: if $X_0$ has density $f_0$ and $\kappa^n$ has density
$p_n$, then $X_n$ has density $x \mapsto \int f_0(z)\,p_n(z, x)\,d\mu(z)$. -/
theorem markovChain_marginal_density {μ : Measure E} [SigmaFinite μ]
    {π₀ : Measure E} [IsFiniteMeasure π₀] {κ : Kernel E E} [IsMarkovKernel κ]
    {f₀ : E → ℝ} {pₙ : E → E → ℝ} {n : ℕ}
    (hf₀_meas : Measurable f₀) (hf₀_nonneg : ∀ z, 0 ≤ f₀ z)
    (hπ₀ : π₀ = μ.withDensity (fun z ↦ ENNReal.ofReal (f₀ z)))
    (hpₙ_meas : Measurable (Function.uncurry pₙ)) (hpₙ_nonneg : ∀ z x, 0 ≤ pₙ z x)
    (hκn : HasTransitionDensity (κ ^ n) μ pₙ) :
    (markovChainLaw π₀ κ).map (fun ω ↦ ω n) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (∫ z, f₀ z * pₙ z x ∂μ)) := by
  have hfin : IsFiniteMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (f₀ z))) := by rwa [← hπ₀]
  rw [markovChain_marginal_eq, hπ₀]
  exact comp_withDensity_eq_withDensity hf₀_meas hf₀_nonneg hfin hpₙ_meas hpₙ_nonneg hκn

section FiniteMatrixMarginals

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Singleton transition mass of the $n$-th kernel power of a real row-stochastic matrix. -/
theorem toKernel_pow_apply_singleton {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (n : ℕ) (x y : S) : (hP.toKernel ^ n : Kernel S S) x {y} = ENNReal.ofReal ((P ^ n) x y) := by
  have hmk : IsMarkovKernel hP.toKernel := hP.isMarkovKernel_toKernel
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply]
    by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype,
      Nat.add_comm 1 n, pow_succ, Matrix.mul_apply,
      ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg ((hP.pow n).nonneg x z) (hP.nonneg z y)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ih x z, hP.toKernel_apply_singleton z y, mul_comm,
      ENNReal.ofReal_mul ((hP.pow n).nonneg x z)]

/-- Propagating a finite probability vector $\pi_0$ by $n$ steps of $P$ yields $\pi_0 P^n$. -/
theorem toKernel_pow_comp_toPMF {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) (n : ℕ) :
    (hP.toKernel ^ n : Kernel S S) ∘ₘ hπ₀.toPMF.toMeasure =
      ((hP.pow n).vecMul_isProbDist hπ₀).toPMF.toMeasure := by
  have hmk : IsMarkovKernel (hP.toKernel ^ n) := by
    have hmk0 : IsMarkovKernel hP.toKernel := hP.isMarkovKernel_toKernel; infer_instance
  rw [Measure.ext_iff_singleton]; intro y
  rw [Measure.bind_apply (measurableSet_singleton y) (hP.toKernel ^ n).aemeasurable,
    lintegral_fintype, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    IsProbDist.toPMF_apply, Matrix.vecMul, dotProduct,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hπ₀.nonneg x) ((hP.pow n).nonneg x y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toKernel_pow_apply_singleton hP n x y,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply,
    mul_comm, ENNReal.ofReal_mul (hπ₀.nonneg x)]

/-- Finite-state marginal law: the time-$n$ law of a finite chain is $\pi_0 P^n$. -/
theorem finite_markovChain_marginal_vecMul {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) (n : ℕ) :
    (@markovChainLaw S _ hπ₀.toPMF.toMeasure hP.toKernel hP.isMarkovKernel_toKernel).map
      (fun ω ↦ ω n) = ((hP.pow n).vecMul_isProbDist hπ₀).toPMF.toMeasure := by
  have hmk : IsMarkovKernel hP.toKernel := hP.isMarkovKernel_toKernel
  rw [markovChain_marginal_eq, toKernel_pow_comp_toPMF hP hπ₀ n]

/-- Coordinatewise finite-state marginal probability at time $n$: $(\pi_0 P^n)_x$. -/
theorem finite_markovChain_marginal_singleton {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) (n : ℕ) (x : S) :
    ((@markovChainLaw S _ hπ₀.toPMF.toMeasure hP.toKernel hP.isMarkovKernel_toKernel).map
      (fun ω ↦ ω n)).real {x} = (π₀ ᵥ* P ^ n) x := by
  rw [finite_markovChain_marginal_vecMul hP hπ₀ n, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply,
    ENNReal.toReal_ofReal (((hP.pow n).vecMul_isProbDist hπ₀).nonneg x)]

end FiniteMatrixMarginals

end Marginals

/-! ### Limit Distributions Are Invariant -/

section ErgodicityImpliesInvariance

variable {E : Type*} [MeasurableSpace E]

private lemma abs_sub_layerCake_le {m : ℕ} (hm : 0 < m) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |y - (1 / (m : ℝ)) *
      ∑ j ∈ Finset.range m, if ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ y then (1 : ℝ) else 0| ≤
      1 / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set r : ℕ := ⌊(m : ℝ) * y⌋₊
  have hr_le : r ≤ m := Nat.floor_le_of_le (by nlinarith)
  have hsum : (∑ j ∈ Finset.range m,
      if ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ y then (1 : ℝ) else 0) = (r : ℝ) := by
    have hiff (j : ℕ) : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ y ↔ j < r := by
      rw [div_le_iff₀ hmR, mul_comm y (m : ℝ), ← Nat.le_floor_iff (mul_nonneg hmR.le hy0),
        Nat.succ_le_iff]
    simp_rw [hiff]
    rw [Finset.sum_boole, show (Finset.range m).filter (fun j ↦ j < r) = Finset.range r by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hr_le, h⟩⟩, Finset.card_range]
  rw [hsum, one_div]
  have hlow := Nat.floor_le (mul_nonneg hmR.le hy0)
  have hhigh := Nat.lt_floor_add_one ((m : ℝ) * y)
  have hminv : (m : ℝ)⁻¹ * (m : ℝ) = 1 := inv_mul_cancel₀ hmR.ne'
  rw [abs_of_nonneg (by nlinarith [inv_nonneg.mpr hmR.le])]
  nlinarith [inv_nonneg.mpr hmR.le]

private lemma tendsto_integral_of_tendsto_measureReal {μ : ℕ → Measure E} {π : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure π]
    (hset : ∀ ⦃B : Set E⦄, MeasurableSet B →
      Tendsto (fun n ↦ (μ n).real B) atTop (𝓝 (π.real B)))
    {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂π)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by linarith)
  set m : ℕ := k + 1
  have hm : 0 < m := Nat.succ_pos k
  have hm_lt : (1 : ℝ) / (m : ℝ) < ε / 3 := by simpa [m] using hk
  let B : ℕ → Set E := fun j ↦ {x : E | ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ f x}
  have hB (j : ℕ) : MeasurableSet (B j) := measurableSet_le measurable_const hf
  let s : E → ℝ := fun x ↦
    (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (B j).indicator (fun _ ↦ (1 : ℝ)) x
  have hs_meas : Measurable s :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hB j))
  have hdiff_le (x : E) : |f x - s x| ≤ 1 / (m : ℝ) := by
    simpa [s, B, Set.indicator_apply] using abs_sub_layerCake_le hm (hf0 x) (hf1 x)
  have hint_s (ν : Measure E) [IsProbabilityMeasure ν] :
      ∫ x, s x ∂ν = (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, ν.real (B j) := by
    simp only [s]; rw [integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hB j)]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_indicator_const _ (hB j), smul_eq_mul, mul_one])
  have herr (ν : Measure E) [IsProbabilityMeasure ν] :
      |∫ x, f x ∂ν - ∫ x, s x ∂ν| ≤ 1 / (m : ℝ) := by
    have hif : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦
      by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
    have his : Integrable s ν := Integrable.of_bound hs_meas.aestronglyMeasurable
      (1 + 1 / (m : ℝ)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        have htri : |s x| ≤ |s x - f x| + |f x| := by simpa using abs_add_le (s x - f x) (f x)
        rw [abs_sub_comm, abs_of_nonneg (hf0 x)] at htri; linarith [hdiff_le x, hf1 x])
    rw [← integral_sub hif his]
    simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const (μ := ν)
      (C := 1 / (m : ℝ)) (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hdiff_le x))
  have hs_lim : Tendsto (fun n ↦ ∫ x, s x ∂(μ n)) atTop (𝓝 (∫ x, s x ∂π)) := by
    simp_rw [hint_s]
    exact (tendsto_finsetSum (Finset.range m) fun j _ ↦ hset (hB j)).const_mul (1 / (m : ℝ))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_lim (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h3 : |∫ x, s x ∂(μ n) - ∫ x, s x ∂π| < ε / 3 := by simpa [Real.dist_eq] using hN n hn
  linarith [herr (μ n), herr π,
    abs_sub_le (∫ x, f x ∂(μ n)) (∫ x, s x ∂(μ n)) (∫ x, f x ∂π),
    abs_sub_le (∫ x, s x ∂(μ n)) (∫ x, s x ∂π) (∫ x, f x ∂π),
    abs_sub_comm (∫ x, s x ∂π) (∫ x, f x ∂π)]

private lemma comp_measureReal_eq_integral (κ : Kernel E E) [IsMarkovKernel κ]
    (ν : Measure E) [IsProbabilityMeasure ν] {A : Set E} (hA : MeasurableSet A) :
    (κ ∘ₘ ν).real A = ∫ x, (κ x).real A ∂ν := by
  have hf_int : Integrable (fun x : E ↦ (κ x).real A) ν :=
    Integrable.of_bound (ENNReal.measurable_toReal.comp (κ.measurable_coe hA)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hof : ENNReal.ofReal (∫ x, (κ x).real A ∂ν) = (κ ∘ₘ ν) A := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ measureReal_nonneg),
      Measure.bind_apply hA κ.aemeasurable]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_toReal (measure_ne_top (κ x) A)
  rw [Measure.real, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- The limit distribution $\pi$ of an ergodic Markov kernel $\kappa$ is invariant under $\kappa$.
-/
theorem isInvariant_of_isErgodicMarkovKernel {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (herg : IsErgodicMarkovKernel κ π) : κ.Invariant π := by
  have hπ : IsProbabilityMeasure π := herg.1
  rw [Kernel.Invariant]; ext A hA
  have hreal_eq : (κ ∘ₘ π).real A = π.real A := by
    let μ : ℕ → Measure E := fun n ↦ (κ ^ n : Kernel E E) ∘ₘ π
    have hμ_lim : Tendsto (fun n ↦ ∫ x, (κ x).real A ∂(μ n)) atTop (𝓝 (∫ x, (κ x).real A ∂π)) :=
      tendsto_integral_of_tendsto_measureReal (f := fun x ↦ (κ x).real A)
        (fun _ hB ↦ herg.2 π hB) (ENNReal.measurable_toReal.comp (κ.measurable_coe hA))
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
    have hstep (n : ℕ) : ((κ ^ (n + 1) : Kernel E E) ∘ₘ π).real A = ∫ x, (κ x).real A ∂(μ n) := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
      exact comp_measureReal_eq_integral κ (μ n) hA
    have hlim1 : Tendsto (fun n ↦ ((κ ^ (n + 1) : Kernel E E) ∘ₘ π).real A) atTop
        (𝓝 ((κ ∘ₘ π).real A)) := by
      simpa only [← hstep, comp_measureReal_eq_integral κ π hA] using hμ_lim
    exact tendsto_nhds_unique hlim1 ((herg.2 π hA).comp (tendsto_add_atTop_nat 1))
  rw [← ENNReal.ofReal_toReal (measure_ne_top (κ ∘ₘ π) A),
    ← ENNReal.ofReal_toReal (measure_ne_top π A)]
  exact congrArg ENNReal.ofReal hreal_eq

/-- If a Markov chain starts at an invariant distribution $\pi$, every time-$n$ marginal is $\pi$.
-/
theorem markovChain_stationary_all_steps {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (hinv : κ.Invariant π) (n : ℕ) :
    (markovChainLaw π κ).map (fun ω ↦ ω n) = π := by
  rw [markovChain_marginal_eq, hinv.pow_comp n]

/-- If an ergodic Markov chain starts at its limit distribution $\pi$, every marginal is $\pi$. -/
theorem markovChain_stationary_of_isErgodicMarkovKernel {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (herg : IsErgodicMarkovKernel κ π) (n : ℕ) :
    (markovChainLaw π κ).map (fun ω ↦ ω n) = π :=
  markovChain_stationary_all_steps (isInvariant_of_isErgodicMarkovKernel herg) n

end ErgodicityImpliesInvariance

/-! ### Detailed Balance Implies General Balance -/

section DetailedBalance

variable {E : Type*} [MeasurableSpace E]

/-- Detailed balance for a normalized transition density $p(x, z)$ implies general balance. -/
theorem detailedBalance_implies_generalBalance_density {μ : Measure E} {p : E → E → ℝ} {π : E → ℝ}
    (hdb : SatisfiesDetailedBalanceDensity p π) (hnorm : ∀ x : E, ∫ z, p x z ∂μ = 1) :
    SatisfiesGeneralBalanceDensity μ p π := fun x ↦ by
  calc π x = π x * 1 := (mul_one _).symm
    _ = π x * ∫ z, p x z ∂μ := by rw [hnorm x]
    _ = ∫ z, π x * p x z ∂μ := (integral_const_mul _ _).symm
    _ = ∫ z, π z * p z x ∂μ := by simp_rw [hdb x]

/-- A finite density measure solving the general balance equation is invariant under $\kappa$. -/
theorem invariant_of_generalBalanceDensity {μ : Measure E} [SigmaFinite μ]
    {κ : Kernel E E} [IsFiniteKernel κ] {p : E → E → ℝ} {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hfin : IsFiniteMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))))
    (hp_meas : Measurable (Function.uncurry p)) (hp_nonneg : ∀ z x, 0 ≤ p z x)
    (hκ : HasTransitionDensity κ μ p) (hgb : SatisfiesGeneralBalanceDensity μ p f) :
    κ.Invariant (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))) := by
  rw [Kernel.Invariant,
    comp_withDensity_eq_withDensity hf_meas hf_nonneg hfin hp_meas hp_nonneg hκ]
  congr 1; ext x; rw [← hgb x]

/-- Pointwise detailed balance for a transition density implies kernel reversibility. -/
theorem isReversible_of_detailedBalanceDensity {μ : Measure E} [SigmaFinite μ]
    {κ : Kernel E E} {p : E → E → ℝ} {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hp_meas : Measurable (Function.uncurry p))
    (hκ : HasTransitionDensity κ μ p) (hdb : SatisfiesDetailedBalanceDensity p f) :
    κ.IsReversible (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  intro A B hA hB
  have hfp_meas : Measurable (Function.uncurry fun x z ↦ ENNReal.ofReal (f x * p x z)) :=
    ((hf_meas.comp measurable_fst).mul hp_meas).ennreal_ofReal
  have heval (S T : Set E) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ∫⁻ x in S, κ x T ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
        ∫⁻ x in S, ∫⁻ z in T, ENNReal.ofReal (f x * p x z) ∂μ ∂μ := by
    rw [restrict_withDensity hS,
      lintegral_withDensity_eq_lintegral_mul (μ.restrict S) hf_meas.ennreal_ofReal
        (κ.measurable_coe hT)]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    rw [hκ.apply_eq_lintegral x hT, ← lintegral_const_mul _ hp_meas.of_uncurry_left.ennreal_ofReal]
    exact lintegral_congr fun z ↦ (ENNReal.ofReal_mul (hf_nonneg x)).symm
  rw [heval A B hA hB, heval B A hB hA,
    lintegral_lintegral_swap (μ := μ.restrict A) (ν := μ.restrict B) hfp_meas.aemeasurable]
  exact lintegral_congr fun z ↦ lintegral_congr fun x ↦ by rw [hdb x z]

/-- Measure-theoretic detailed balance: a reversible Markov kernel preserves $\pi$. -/
theorem detailedBalance_implies_invariant {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (hrev : κ.IsReversible π) : κ.Invariant π := hrev.invariant

/-- Finite-state matrix detailed balance: a reversible row vector satisfies $\pi P = \pi$. -/
theorem detailedBalance_implies_stationary_matrix {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) : π ᵥ* P = π := hrev.isStationaryMeasure hP

end DetailedBalance

/-! ### Regularity of Irreducible Aperiodic Finite Markov Chains -/

section Regularity

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- For a finite row-stochastic matrix, universal reachability in $n \ge 0$ steps implies
`Matrix.IsIrreducible`. -/
theorem isIrreducible_of_stochastic_of_exists_pow_pos {P : Matrix E E ℝ}
    (hP : IsStochasticMatrix P) (hirr : ∀ i j : E, ∃ n : ℕ, 0 < (P ^ n) i j) :
    P.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg]; intro i j
  by_cases hij : i = j
  · subst hij
    by_cases hsub : Subsingleton E
    · refine ⟨1, Nat.one_pos, ?_⟩
      have h1 : P i i = 1 := by
        simpa [Finset.sum_eq_single i (fun k _ hki ↦ absurd (Subsingleton.elim k i) hki)
          (fun h ↦ absurd (Finset.mem_univ i) h)] using hP.row_sum i
      simp [pow_one, h1]
    · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨k, hki⟩ := exists_ne i
      obtain ⟨a, ha⟩ := hirr i k; obtain ⟨b, hb⟩ := hirr k i
      have ha0 : 0 < a := Nat.pos_of_ne_zero fun h ↦ by
        rw [h, pow_zero, Matrix.one_apply_ne hki.symm] at ha; exact lt_irrefl 0 ha
      exact ⟨a + b, Nat.add_pos_left ha0 b, Matrix.pow_apply_add_pos_of_pos hP.nonneg ha hb⟩
  · obtain ⟨n, hn⟩ := hirr i j
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, pow_zero, Matrix.one_apply_ne hij] at hn; exact lt_irrefl 0 hn
    exact ⟨n, hn0, hn⟩

/-- Regularity of finite irreducible aperiodic stochastic matrices: there exists $m \in \mathbb{N}$
such that $P^n$ has strictly positive entries for every $n \ge m$. -/
theorem exists_pow_pos_of_irreducible_aperiodic [Nonempty E] {P : Matrix E E ℝ}
    (hP : IsStochasticMatrix P) (hirr : ∀ i j : E, ∃ n : ℕ, 0 < (P ^ n) i j)
    (haper : ∀ i : E, Matrix.statePeriod P i = 1) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ i j : E, 0 < (P ^ n) i j := by
  have hIrr : P.IsIrreducible := isIrreducible_of_stochastic_of_exists_pow_pos hP hirr
  obtain ⟨i₀⟩ := ‹Nonempty E›
  have hAp : P.IsAperiodic := (Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr).mpr
    ((Matrix.matrixPeriod_eq_statePeriod hIrr i₀).trans (haper i₀))
  obtain ⟨m, hm0, hm⟩ :=
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩).exists_pos_pow
  exact ⟨m, fun n hn ↦ Matrix.pow_apply_pos_of_le hP.nonneg hm0 hm hn⟩

end Regularity

/-! ### Variational Integral Characterization of Total Variation Distance -/

section TotalVariationVariational

variable {E : Type*} [MeasurableSpace E]

/-- Variational integral formula for total variation distance:
$d_{\mathrm{TV}}(\nu_1, \nu_2) = \frac{1}{2} \sup \{ |\int h\,d\nu_1 - \int h\,d\nu_2| : h
\text{ measurable},\, |h| \le 1 \}$. -/
theorem probTvDist_eq_half_sSup_integral (ν₁ ν₂ : Measure E)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    probTvDist ν₁ ν₂ =
      (1 / 2 : ℝ) * sSup {r : ℝ | ∃ h : E → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
        r = |(∫ x, h x ∂ν₁) - ∫ x, h x ∂ν₂|} := by
  set S : Set ℝ := {r : ℝ | ∃ h : E → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
    r = |(∫ x, h x ∂ν₁) - ∫ x, h x ∂ν₂|}
  have hbd : ∀ r ∈ S, r ≤ 2 * probTvDist ν₁ ν₂ := by
    rintro _ ⟨h, hh, hle, rfl⟩
    simpa [mul_one] using abs_integral_sub_integral_le_two_mul_probTvDist ν₁ ν₂ hh zero_le_one
      (ae_of_all _ hle) (ae_of_all _ hle)
  have hbdd : BddAbove S := ⟨2 * probTvDist ν₁ ν₂, hbd⟩
  have h0le : 0 ≤ sSup S :=
    le_csSup hbdd ⟨0, measurable_const, fun _ ↦ by norm_num, by simp⟩
  refine le_antisymm ?_
    (by linarith [Real.sSup_le hbd (mul_nonneg (by norm_num) (probTvDist_nonneg ν₁ ν₂))])
  rw [probTvDist_eq_iSup_abs_measureReal_sub ν₁ ν₂]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]
    let h : E → ℝ := A.indicator (fun _ ↦ (1 : ℝ)) - Aᶜ.indicator (fun _ ↦ (1 : ℝ))
    have hint (ν : Measure E) [IsProbabilityMeasure ν] : ∫ x, h x ∂ν = 2 * ν.real A - 1 := by
      simp only [h, Pi.sub_apply]
      rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA)
          ((integrable_const (1 : ℝ)).indicator hA.compl),
        integral_indicator_const _ hA, integral_indicator_const _ hA.compl,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, probReal_compl_eq_one_sub hA]; ring
    have hmem : 2 * |ν₁.real A - ν₂.real A| ∈ S :=
      ⟨h, (measurable_const.indicator hA).sub (measurable_const.indicator hA.compl),
        fun x ↦ by by_cases hx : x ∈ A <;> simp [h, hx], by
          rw [hint ν₁, hint ν₂,
            show (2 * ν₁.real A - 1) - (2 * ν₂.real A - 1) = 2 * (ν₁.real A - ν₂.real A) by ring,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]⟩
    linarith [le_csSup hbdd hmem]
  · have hzero : (⨆ (_ : MeasurableSet A), |ν₁.real A - ν₂.real A|) = 0 := by simp [hA]
    rw [hzero]; linarith

end TotalVariationVariational

/-! ### Geometric Ergodicity of Finite-State Markov Chains -/

section FiniteErgodicity

private lemma probTvDist_le_one_sub_min_singleton {E : Type*} [MeasurableSpace E]
    {ν π : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure π] {c : ℝ}
    (hc1 : c ≤ 1) (hmin : ∀ x : E, c ≤ π.real {x}) : probTvDist ν π ≤ 1 - c := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub ν π]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]
    by_cases hne : A.Nonempty
    · by_cases huniv : A = Set.univ
      · subst huniv; simp [probReal_univ, hc1]
      · obtain ⟨x, hx⟩ := hne; obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr huniv
        have hlo : c ≤ π.real A :=
          (hmin x).trans (measureReal_mono (Set.singleton_subset_iff.mpr hx))
        have hcomp : c ≤ π.real Aᶜ :=
          (hmin y).trans (measureReal_mono (Set.singleton_subset_iff.mpr hy))
        rw [probReal_compl_eq_one_sub hA] at hcomp
        exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := ν) (s := A)],
          by linarith [measureReal_le_one (μ := ν) (s := A)]⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp [hc1]
  · simp [hA, hc1]

private lemma exists_pos_stationary_probDist {E : Type*} [Fintype E] [Nonempty E]
    {P : Matrix E E ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃ π : E → ℝ, (∀ x, 0 < π x) ∧ IsProbDist π ∧ IsStationaryMeasure P π := by
  obtain ⟨r, _, v, _, _, hv, _, hvP, _⟩ := Matrix.exists_left_right_perron_eigenvectors hIrr
  have hv_sum_pos : 0 < ∑ x : E, v x := Finset.sum_pos (fun x _ ↦ hv x) Finset.univ_nonempty
  have hr_eq : r = 1 := by
    have hdot : (v ᵥ* P) ⬝ᵥ (1 : E → ℝ) = v ⬝ᵥ (1 : E → ℝ) := by
      rw [← Matrix.dotProduct_mulVec]
      congr 1; ext x; simp [Matrix.mulVec, dotProduct, hP.row_sum x]
    rw [hvP, smul_dotProduct, smul_eq_mul,
      show v ⬝ᵥ (1 : E → ℝ) = ∑ x : E, v x by simp [dotProduct]] at hdot
    nlinarith
  rw [hr_eq, one_smul] at hvP
  refine ⟨(∑ x : E, v x)⁻¹ • v, fun x ↦ mul_pos (inv_pos.mpr hv_sum_pos) (hv x),
    ⟨fun x ↦ (mul_pos (inv_pos.mpr hv_sum_pos) (hv x)).le, ?_⟩,
    by rw [isStationaryMeasure_iff, Matrix.smul_vecMul, hvP]⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hv_sum_pos.ne'

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

private lemma isDoeblinMinorized_pow_of_pos [Nonempty E] {P : Matrix E E ℝ}
    (hP : IsStochasticMatrix P) {m : ℕ} {η : ℝ} (hη0 : 0 < η)
    (hη : ∀ i j : E, η ≤ (P ^ m) i j) :
    ∃ unif : Measure E, IsDoeblinMinorized (hP.toKernel ^ m : Kernel E E)
      (η * (Fintype.card E : ℝ)) unif := by
  have hc : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hunif : IsProbDist (fun _ : E ↦ (Fintype.card E : ℝ)⁻¹) :=
    ⟨fun _ ↦ inv_nonneg.mpr hc.le, by simp [hc.ne']⟩
  refine ⟨hunif.toPMF.toMeasure, isDoeblinMinorized_iff.mpr
    ⟨mul_nonneg hη0.le hc.le, inferInstance, fun i B _ ↦ ?_⟩⟩
  classical
  have hB_eq : B = ⋃ j ∈ Finset.univ.filter (fun j : E ↦ j ∈ B), ({j} : Set E) := by ext j; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j : E ↦ j ∈ B)) : Set E)
      (fun j : E ↦ ({j} : Set E)) := fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
  conv_lhs => rw [hB_eq]
  conv_rhs => rw [hB_eq]
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), IsProbDist.toPMF_apply,
    ← ENNReal.ofReal_mul (mul_nonneg hη0.le hc.le), mul_assoc, mul_inv_cancel₀ hc.ne', mul_one,
    toKernel_pow_apply_singleton hP m i j]
  exact ENNReal.ofReal_le_ofReal (hη i j)

private lemma finite_markovChain_ergodicity_core [Nonempty E] {P : Matrix E E ℝ}
    (hP : IsStochasticMatrix P) (hirr : ∀ i j : E, ∃ n : ℕ, 0 < (P ^ n) i j)
    (haper : ∀ i : E, Matrix.statePeriod P i = 1) :
    ∃ (ε : ℝ) (π : E → ℝ) (hπ : IsProbDist π),
      0 < ε ∧ ε ≤ 1 ∧ IsStationaryMeasure P π ∧
        (∀ π' : Measure E, IsProbabilityMeasure π' → hP.toKernel.Invariant π' →
          π' = hπ.toPMF.toMeasure) ∧
        ∀ (π₀ : Measure E) [IsProbabilityMeasure π₀] (n : ℕ),
          probTvDist ((hP.toKernel ^ n : Kernel E E) ∘ₘ π₀) hπ.toPMF.toMeasure ≤ (1 - ε) ^ n := by
  have hmk : IsMarkovKernel hP.toKernel := hP.isMarkovKernel_toKernel
  obtain ⟨πVec, hπ_pos, hπ_prob, hπ_stat⟩ :=
    exists_pos_stationary_probDist hP (isIrreducible_of_stochastic_of_exists_pow_pos hP hirr)
  let π : Measure E := hπ_prob.toPMF.toMeasure
  have hπ_inv : hP.toKernel.Invariant π := (hP.invariant_toKernel_iff hπ_prob).mpr hπ_stat
  obtain ⟨m₀, hm₀⟩ := exists_pow_pos_of_irreducible_aperiodic hP hirr haper
  set m : ℕ := max m₀ 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_right m₀ 1)
  let S2 : Finset (E × E) := Finset.univ ×ˢ Finset.univ
  have hS2 : S2.Nonempty := Finset.univ_nonempty.product Finset.univ_nonempty
  set η : ℝ := S2.inf' hS2 (fun q : E × E ↦ (P ^ m) q.1 q.2)
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hS2).mpr fun q _ ↦ hm₀ m (le_max_left m₀ 1) q.1 q.2
  obtain ⟨unif, hDoeb⟩ := isDoeblinMinorized_pow_of_pos hP hη_pos fun i j ↦
    Finset.inf'_le (f := fun q : E × E ↦ (P ^ m) q.1 q.2)
      (show (i, j) ∈ S2 from Finset.mem_product.mpr ⟨mem_univ i, mem_univ j⟩)
  set δ : ℝ := η * (Fintype.card E : ℝ)
  have hδ_pos : 0 < δ := mul_pos hη_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have huniq : ∀ π' : Measure E, IsProbabilityMeasure π' → hP.toKernel.Invariant π' → π' = π :=
    fun π' _ hinv' ↦ hDoeb.eq_of_invariant hδ_pos (hinv'.pow m) (hπ_inv.pow m)
  by_cases hsub : Subsingleton E
  · refine ⟨1 / 2, πVec, hπ_prob, by norm_num, by norm_num, hπ_stat, huniq, fun π₀ _ n ↦ ?_⟩
    have heq : ((hP.toKernel ^ n : Kernel E E) ∘ₘ π₀) = π := by
      ext A _; by_cases hne : A.Nonempty
      · obtain ⟨x, hx⟩ := hne; simp [Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx]
      · simp [Set.not_nonempty_iff_eq_empty.mp hne]
    rw [heq, probTvDist_self]; exact pow_nonneg (by norm_num) n
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    set π_min : ℝ := Finset.univ.inf' Finset.univ_nonempty πVec
    have hπ_min_pos : 0 < π_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hπ_pos x
    have hπ_min_le (x : E) : π_min ≤ π.real {x} := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ_prob.nonneg x)]
      exact Finset.inf'_le πVec (mem_univ x)
    have hπ_min_half : π_min ≤ 1 / 2 := by
      have hsum : ∑ _ : E, π_min ≤ ∑ x : E, πVec x :=
        Finset.sum_le_sum fun x _ ↦ Finset.inf'_le πVec (mem_univ x)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hπ_prob.sum_eq_one] at hsum
      have hc2 : (2 : ℝ) ≤ (Fintype.card E : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
      nlinarith
    have h1mπ_pos : 0 < 1 - π_min := by linarith
    set δ' : ℝ := min δ (1 / 2)
    have h1mδ'_pos : 0 < 1 - δ' := by linarith [min_le_right δ (1 / 2 : ℝ)]
    have h1mδ'_lt : 1 - δ' < 1 := by linarith [lt_min hδ_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    set ρ₁ : ℝ := (1 - π_min) ^ ((1 : ℝ) / (m : ℝ))
    set ρ₂ : ℝ := (1 - δ') ^ ((1 : ℝ) / (2 * (m : ℝ)))
    have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos h1mπ_pos _
    have hρ₁_lt : ρ₁ < 1 := Real.rpow_lt_one h1mπ_pos.le (by linarith) (one_div_pos.mpr hmR_pos)
    have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos h1mδ'_pos _
    have hρ₂_lt : ρ₂ < 1 :=
      Real.rpow_lt_one h1mδ'_pos.le h1mδ'_lt (one_div_pos.mpr (by linarith))
    set ρ : ℝ := max ρ₁ ρ₂
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₁_pos (le_max_left _ _)
    have hρ_lt : ρ < 1 := max_lt hρ₁_lt hρ₂_lt
    refine ⟨1 - ρ, πVec, hπ_prob, by linarith, by linarith, hπ_stat, huniq, fun π₀ _ n ↦ ?_⟩
    rw [show 1 - (1 - ρ) = ρ by ring]
    by_cases hn : n < m
    · calc probTvDist ((hP.toKernel ^ n : Kernel E E) ∘ₘ π₀) π
          ≤ 1 - π_min := probTvDist_le_one_sub_min_singleton (by linarith) hπ_min_le
        _ = ρ₁ ^ m := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1mπ_pos.le, one_div_mul_cancel hmR_pos.ne',
              Real.rpow_one]
        _ ≤ ρ₁ ^ n := pow_le_pow_of_le_one hρ₁_pos.le hρ₁_lt.le hn.le
        _ ≤ ρ ^ n := pow_le_pow_left₀ hρ₁_pos.le (le_max_left _ _) n
    · have hmn : m ≤ n := not_lt.mp hn
      set q : ℕ := n / m; set r : ℕ := n % m
      have htv_doeb : probTvDist ((hP.toKernel ^ n : Kernel E E) ∘ₘ π₀) π ≤ (1 - δ) ^ q := by
        rw [show ((hP.toKernel ^ n : Kernel E E) ∘ₘ π₀) =
            ((hP.toKernel ^ m : Kernel E E) ^ q) ∘ₘ ((hP.toKernel ^ r : Kernel E E) ∘ₘ π₀) by
          rw [Measure.comp_assoc, ← pow_mul, ← Kernel.pow_add, Nat.div_add_mod n m], probTvDist_def]
        have hstep := hDoeb.tvDist_pow_comp_invariant_le
          (μ := (hP.toKernel ^ r : Kernel E E) ∘ₘ π₀) (hπ_inv.pow m) q
        have htv2 : tvDist ((hP.toKernel ^ r : Kernel E E) ∘ₘ π₀) π ≤ 2 :=
          tvDist_le_add.trans_eq (by simp [probReal_univ]; norm_num)
        linarith [hstep.trans (mul_le_mul_of_nonneg_left htv2
          (pow_nonneg (sub_nonneg.mpr hDoeb.eps_le_one) q))]
      have hdiv_le : (n : ℝ) / (2 * (m : ℝ)) ≤ (q : ℝ) := by
        have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m (Nat.div_pos hmn hm_pos)
        have hn_le : n ≤ 2 * m * q := calc
          n = m * q + r := (Nat.div_add_mod n m).symm
          _ ≤ m * q + m := Nat.add_le_add_left (Nat.mod_lt n hm_pos).le _
          _ ≤ m * q + m * q := Nat.add_le_add_left hmq _
          _ = 2 * m * q := by ring
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (m : ℝ))]
        have hnR : (n : ℝ) ≤ ((2 * m * q : ℕ) : ℝ) := Nat.cast_le.mpr hn_le
        push_cast at hnR; linarith
      calc probTvDist ((hP.toKernel ^ n : Kernel E E) ∘ₘ π₀) π
          ≤ (1 - δ) ^ q := htv_doeb
        _ ≤ (1 - δ') ^ q := pow_le_pow_left₀ (sub_nonneg.mpr hDoeb.eps_le_one)
            (by linarith [min_le_left δ (1 / 2 : ℝ)]) q
        _ = (1 - δ') ^ (q : ℝ) := (Real.rpow_natCast _ q).symm
        _ ≤ (1 - δ') ^ ((n : ℝ) / (2 * (m : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_ge h1mδ'_pos h1mδ'_lt.le hdiv_le
        _ = ρ₂ ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1mδ'_pos.le, one_div_mul_eq_div]
        _ ≤ ρ ^ n := pow_le_pow_left₀ hρ₂_pos.le (le_max_right _ _) n

/-- Geometric ergodicity of finite-state Markov chains: every irreducible and aperiodic
row-stochastic matrix $P$ on a finite nonempty state space admits $\varepsilon \in (0, 1]$ and a
unique invariant probability measure $\pi$ with
$d_{\mathrm{TV}}(P^n \circ_m \pi_0, \pi) \le (1 - \varepsilon)^n$ for all $\pi_0$ and $n$. -/
theorem finite_markovChain_ergodicity [Nonempty E] {P : Matrix E E ℝ}
    (hP : IsStochasticMatrix P) (hirr : ∀ i j : E, ∃ n : ℕ, 0 < (P ^ n) i j)
    (haper : ∀ i : E, Matrix.statePeriod P i = 1) :
    ∃ (ε : ℝ) (π : Measure E),
      0 < ε ∧ ε ≤ 1 ∧ IsProbabilityMeasure π ∧ hP.toKernel.Invariant π ∧
        (∀ π' : Measure E, IsProbabilityMeasure π' → hP.toKernel.Invariant π' → π' = π) ∧
        ∀ (π₀ : Measure E) [IsProbabilityMeasure π₀] (n : ℕ),
          probTvDist ((hP.toKernel ^ n : Kernel E E) ∘ₘ π₀) π ≤ (1 - ε) ^ n := by
  obtain ⟨ε, _, hπ, hε0, hε1, hstat, huniq, hbound⟩ :=
    finite_markovChain_ergodicity_core hP hirr haper
  exact ⟨ε, hπ.toPMF.toMeasure, hε0, hε1, inferInstance,
    (hP.invariant_toKernel_iff hπ).mpr hstat, huniq, hbound⟩

/-- Finite-state vector form of geometric ergodicity: unique stationary probability vector $\pi$
with $d_{\mathrm{TV}}(\pi_0 P^n, \pi) \le (1 - \varepsilon)^n$ for all $\pi_0$ and $n$. -/
theorem finite_markovChain_ergodicity_vec [Nonempty E] {P : Matrix E E ℝ}
    (hP : IsStochasticMatrix P) (hirr : ∀ i j : E, ∃ n : ℕ, 0 < (P ^ n) i j)
    (haper : ∀ i : E, Matrix.statePeriod P i = 1) :
    ∃ (ε : ℝ) (π : E → ℝ),
      0 < ε ∧ ε ≤ 1 ∧ IsProbDist π ∧ IsStationaryMeasure P π ∧
        (∀ π' : E → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
        ∀ π₀ : E → ℝ, IsProbDist π₀ → ∀ n : ℕ, tvDistVec (π₀ ᵥ* P ^ n) π ≤ (1 - ε) ^ n := by
  obtain ⟨ε, π, hπ, hε0, hε1, hstat, huniq, hbound⟩ :=
    finite_markovChain_ergodicity_core hP hirr haper
  refine ⟨ε, π, hε0, hε1, hπ, hstat, fun π' hπ' hstat' ↦ ?_, fun π₀ hπ₀ n ↦ ?_⟩
  · have hmeas_eq := huniq hπ'.toPMF.toMeasure inferInstance
      ((hP.invariant_toKernel_iff hπ').mpr hstat')
    ext x
    have hpt := congrArg (fun ν : Measure E ↦ ν.real {x}) hmeas_eq
    simpa [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ'.nonneg x),
      ENNReal.toReal_ofReal (hπ.nonneg x)] using hpt
  · rw [tvDistVec_eq_probTvDist ((hP.pow n).vecMul_isProbDist hπ₀) hπ,
      ← toKernel_pow_comp_toPMF hP hπ₀ n]
    exact hbound hπ₀.toPMF.toMeasure n

/-- Every irreducible and aperiodic finite row-stochastic matrix induces an ergodic Markov kernel.
-/
theorem isErgodicMarkovKernel_of_irreducible_aperiodic [Nonempty E] {P : Matrix E E ℝ}
    (hP : IsStochasticMatrix P) (hirr : ∀ i j : E, ∃ n : ℕ, 0 < (P ^ n) i j)
    (haper : ∀ i : E, Matrix.statePeriod P i = 1) :
    ∃ π : Measure E, hP.toKernel.Invariant π ∧ IsErgodicMarkovKernel hP.toKernel π := by
  have hmk : IsMarkovKernel hP.toKernel := hP.isMarkovKernel_toKernel
  obtain ⟨ε, π, hε0, hε1, hπ, hinv, _, hbound⟩ := finite_markovChain_ergodicity hP hirr haper
  exact ⟨π, hinv, isErgodicMarkovKernel_of_tendsto_probTvDist fun μ₀ _ ↦
    squeeze_zero (fun _ ↦ probTvDist_nonneg _ _) (hbound μ₀)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))⟩

end FiniteErgodicity

/-! ### Three-State Weather Chain Witness -/

section WeatherChainWitness

/-- Transition matrix of the three-state weather chain (`0 = sunny`, `1 = cloudy`, `2 = rainy`). -/
def weatherMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0.4, 0.6, 0; 0.25, 0.25, 0.5; 0, 0.4, 0.6]

/-- The three-state weather transition matrix is row-stochastic. -/
theorem isStochasticMatrix_weatherMatrix : IsStochasticMatrix weatherMatrix :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [weatherMatrix],
    fun i ↦ by fin_cases i <;> norm_num [weatherMatrix, Fin.sum_univ_three]⟩

/-- Starting from a sunny day (`[1, 0, 0]`), the two-step weather distribution is
`[0.31, 0.39, 0.3]`. -/
theorem weatherMatrix_two_step_sunny :
    (![1, 0, 0] : Fin 3 → ℝ) ᵥ* weatherMatrix ^ 2 = ![0.31, 0.39, 0.3] := by
  ext j; fin_cases j <;>
    norm_num [weatherMatrix, pow_two, Matrix.vecMul, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_three]

/-- The three-state weather chain is irreducible and aperiodic (with $P^2 > 0$ entrywise),
jointly witnessing all hypotheses of `finite_markovChain_ergodicity`. -/
theorem weatherMatrix_irreducible_aperiodic :
    (∀ i j : Fin 3, ∃ n : ℕ, 0 < (weatherMatrix ^ n) i j) ∧
      ∀ i : Fin 3, Matrix.statePeriod weatherMatrix i = 1 := by
  refine ⟨fun i j ↦ ⟨2, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      norm_num [weatherMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  · have h1 : 0 < weatherMatrix i i := by fin_cases i <;> norm_num [weatherMatrix]
    exact Nat.dvd_one.mp (Matrix.statePeriod_dvd_of_pow_pos le_rfl (by simpa using h1))

end WeatherChainWitness

end Papers.arxiv_2405_16359
