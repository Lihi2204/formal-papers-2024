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

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_16359.MarkovChainBasics

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Metropolis–Hastings, Proposal Kernels, and Annealing Strategies

Metropolis–Hastings kernels, the independence sampler, random walk Metropolis–Hastings, and
annealing/tempering methods on canonical `Mathlib` and `PaperLib` carriers
(`ProbabilityTheory.mhAcceptProb`, `ProbabilityTheory.mhKernel`,
`ProbabilityTheory.IsDoeblinMinorized`, `ProbabilityTheory.probTvDist`,
`ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`):

* **Metropolis–Hastings**: `mhAcceptProbReal`, `mhRejectProb`, `mhMatrix`,
  `mhKernel_discrete_formula`, `isStochasticMatrix_mhMatrix`, `mhMatrix_detailedBalance`,
  `mhKernel_eq_proposal_add_dirac`, `mhKernel_detailedBalance_measure`, and
  `mhKernel_invariant_measure`.
* **Independence sampler & RWMH**: `independenceProposal`, `independenceSamplerKernel`,
  `independenceSampler_acceptProb_eq_ratio`, `independenceSampler_acceptanceRate_ge`,
  `independenceSampler_doeblinMinorized`, `independenceSampler_uniform_ergodic`, `rwmhProposal`,
  `rwmh_symm_acceptProb`, and the continuous witness `gaussian_independenceSampler_witness`.
* **Annealing & tempering**: `temperedDensity`, `tempered_preserves_mode`,
  `tempered_gaussian_pdf`, `tempered_gaussian_normalizedMeasure`,
  `simulatedAnnealing_symm_acceptProb`, `parallelTempering_swap_detailedBalance`, and
  `parallelTempering_swapKernel_detailedBalance`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_16359

/-! ### Metropolis–Hastings Algorithm, Kernel Decomposition, and Detailed Balance -/

section MetropolisHastingsAlgorithm

section RealAcceptance
variable {E : Type*}

/-- Real-valued Metropolis–Hastings acceptance probability
$\min\bigl(1, (f(z)\,q(z, x)) / (f(x)\,q(x, z))\bigr)$. -/
noncomputable def mhAcceptProbReal (f : E → ℝ) (q : E → E → ℝ) (x z : E) : ℝ :=
  min 1 ((f z * q z x) / (f x * q x z))
/-- Definitional unfolding of `mhAcceptProbReal`. -/
theorem mhAcceptProbReal_def (f : E → ℝ) (q : E → E → ℝ) (x z : E) :
    mhAcceptProbReal f q x z = min 1 ((f z * q z x) / (f x * q x z)) := rfl
/-- The real-valued Metropolis–Hastings acceptance probability is at most $1$. -/
theorem mhAcceptProbReal_le_one (f : E → ℝ) (q : E → E → ℝ) (x z : E) :
    mhAcceptProbReal f q x z ≤ 1 := min_le_left _ _
/-- For nonnegative target and proposal weights, `mhAcceptProbReal` is nonnegative. -/
theorem mhAcceptProbReal_nonneg {f : E → ℝ} {q : E → E → ℝ} {x z : E}
    (hfx : 0 ≤ f x) (hfz : 0 ≤ f z) (hq₁ : 0 ≤ q x z) (hq₂ : 0 ≤ q z x) :
    0 ≤ mhAcceptProbReal f q x z :=
  le_min zero_le_one (div_nonneg (mul_nonneg hfz hq₂) (mul_nonneg hfx hq₁))
/-- Rescaling the target by a positive constant leaves `mhAcceptProbReal` unchanged. -/
theorem mhAcceptProbReal_scale {f : E → ℝ} {q : E → E → ℝ} {c : ℝ} (hc : 0 < c) (x z : E) :
    mhAcceptProbReal (fun y ↦ c * f y) q x z = mhAcceptProbReal f q x z := by
  simp only [mhAcceptProbReal_def, mul_assoc, mul_div_mul_left _ _ hc.ne']
/-- For a symmetric positive proposal $q(z, x) = q(x, z) > 0$, `mhAcceptProbReal` simplifies to
$\min(1, f(z) / f(x))$. -/
theorem mhAcceptProbReal_of_symm {f : E → ℝ} {q : E → E → ℝ} {x z : E}
    (hsymm : q z x = q x z) (hq : 0 < q x z) :
    mhAcceptProbReal f q x z = min 1 (f z / f x) := by
  rw [mhAcceptProbReal_def, hsymm, mul_div_mul_right _ _ hq.ne']
/-- Pointwise acceptance-flux identity:
$f(x)\,q(x, z)\,a(x, z) = \min\bigl(f(x)\,q(x, z), f(z)\,q(z, x)\bigr)$. -/
theorem mul_mhAcceptProbReal_eq_min {f : E → ℝ} {q : E → E → ℝ} {x z : E}
    (hfx : 0 ≤ f x) (hfz : 0 ≤ f z) (hq₁ : 0 ≤ q x z) (hq₂ : 0 ≤ q z x) :
    f x * q x z * mhAcceptProbReal f q x z = min (f x * q x z) (f z * q z x) := by
  have ha : 0 ≤ f x * q x z := mul_nonneg hfx hq₁
  have hb : 0 ≤ f z * q z x := mul_nonneg hfz hq₂
  rw [mhAcceptProbReal_def]
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0, zero_mul, min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ hpos.ne']
/-- Compatibility between `mhAcceptProbReal` and `ProbabilityTheory.mhAcceptProb` lifted via
`ENNReal.ofReal` when $f(x)\,q(x, z) \neq 0$. -/
theorem mhAcceptProbReal_eq_toReal_mhAcceptProb {f : E → ℝ} {q : E → E → ℝ} {x z : E}
    (hfx : 0 ≤ f x) (hfz : 0 ≤ f z) (hq₁ : 0 ≤ q x z) (hq₂ : 0 ≤ q z x)
    (hne : f x * q x z ≠ 0) :
    (mhAcceptProb (fun y ↦ ENNReal.ofReal (f y))
      (fun y w ↦ ENNReal.ofReal (q y w)) x z).toReal = mhAcceptProbReal f q x z := by
  simp [mhAcceptProb_ofReal_toReal hfx hfz hq₁ hq₂, hne, mhAcceptProbReal_def]

end RealAcceptance

section DiscreteKernel
variable {E : Type*} [Fintype E]

/-- Discrete Metropolis–Hastings rejection probability
$r(x) = \sum_{y \in E} q(x, y)\bigl(1 - a(x, y)\bigr)$. -/
noncomputable def mhRejectProb (f : E → ℝ) (q : E → E → ℝ) (x : E) : ℝ :=
  ∑ y : E, q x y * (1 - mhAcceptProbReal f q x y)
/-- Definitional unfolding of `mhRejectProb`. -/
theorem mhRejectProb_def (f : E → ℝ) (q : E → E → ℝ) (x : E) :
    mhRejectProb f q x = ∑ y : E, q x y * (1 - mhAcceptProbReal f q x y) := rfl

variable [DecidableEq E]

/-- Discrete Metropolis–Hastings transition matrix
$p_{\mathrm{MH}}(x, z) = q(x, z)\,a(x, z) + \delta_x(z)\,r(x)$. -/
noncomputable def mhMatrix (f : E → ℝ) (q : E → E → ℝ) : Matrix E E ℝ :=
  Matrix.of fun x z ↦ q x z * mhAcceptProbReal f q x z + if x = z then mhRejectProb f q x else 0
/-- Definitional unfolding of `mhMatrix`. -/
theorem mhMatrix_def (f : E → ℝ) (q : E → E → ℝ) :
    mhMatrix f q = Matrix.of fun x z ↦
      q x z * mhAcceptProbReal f q x z + if x = z then mhRejectProb f q x else 0 := rfl
/-- Entrywise decomposition of the discrete Metropolis–Hastings transition kernel. -/
theorem mhKernel_discrete_formula (f : E → ℝ) (q : E → E → ℝ) (x z : E) :
    mhMatrix f q x z = q x z * mhAcceptProbReal f q x z +
      if x = z then ∑ y : E, q x y * (1 - mhAcceptProbReal f q x y) else 0 := rfl
/-- Off-diagonal entry formula: for $x \neq z$, $p_{\mathrm{MH}}(x, z) = q(x, z)\,a(x, z)$. -/
theorem mhMatrix_apply_of_ne (f : E → ℝ) (q : E → E → ℝ) {x z : E} (hxz : x ≠ z) :
    mhMatrix f q x z = q x z * mhAcceptProbReal f q x z := by simp [mhMatrix_def, hxz]

/-- The discrete Metropolis–Hastings transition matrix is row-stochastic when $f \ge 0$ and $q$
is row-stochastic. -/
theorem isStochasticMatrix_mhMatrix {f : E → ℝ} {q : E → E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hq_nonneg : ∀ x z, 0 ≤ q x z) (hq_sum : ∀ x, ∑ z : E, q x z = 1) :
    IsStochasticMatrix (mhMatrix f q) := by
  refine (isStochasticMatrix_iff _).mpr ⟨fun x z ↦ ?_, fun x ↦ ?_⟩
  · rw [mhMatrix_def, Matrix.of_apply]
    refine add_nonneg (mul_nonneg (hq_nonneg x z)
      (mhAcceptProbReal_nonneg (hf x) (hf z) (hq_nonneg x z) (hq_nonneg z x))) ?_
    split_ifs
    · exact Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hq_nonneg x y) (sub_nonneg.mpr (mhAcceptProbReal_le_one f q x y))
    · exact le_rfl
  · simp only [mhMatrix_def, Matrix.of_apply]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ x (fun _ ↦ mhRejectProb f q x)]
    simp only [Finset.mem_univ, ↓reduceIte, mhRejectProb_def, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun z _ ↦ by ring).trans (hq_sum x)

/-- Pointwise detailed balance of the discrete Metropolis–Hastings transition matrix. -/
theorem mhMatrix_detailedBalance {f : E → ℝ} {q : E → E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hq : ∀ x z, 0 ≤ q x z) (x z : E) :
    f x * mhMatrix f q x z = f z * mhMatrix f q z x := by
  by_cases hxz : x = z
  · subst hxz; rfl
  · rw [mhMatrix_apply_of_ne f q hxz, mhMatrix_apply_of_ne f q (Ne.symm hxz), ← mul_assoc,
      ← mul_assoc, mul_mhAcceptProbReal_eq_min (hf x) (hf z) (hq x z) (hq z x),
      mul_mhAcceptProbReal_eq_min (hf z) (hf x) (hq z x) (hq x z), min_comm]

/-- Stationarity of a nonnegative target vector $f$ under `mhMatrix f q`. -/
theorem mhMatrix_stationary {f : E → ℝ} {q : E → E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hq_nonneg : ∀ x z, 0 ≤ q x z) (hq_sum : ∀ x, ∑ z : E, q x z = 1) :
    f ᵥ* mhMatrix f q = f :=
  detailedBalance_implies_stationary_matrix (isStochasticMatrix_mhMatrix hf hq_nonneg hq_sum)
    ((isReversibleMeasure_iff _ _).mpr (mhMatrix_detailedBalance hf hq_nonneg))

end DiscreteKernel

section MeasureKernel
variable {E : Type*} [MeasurableSpace E]

/-- Integral representation of the Metropolis–Hastings rejection weight
$r(x) = \int_E q(x, z)\bigl(1 - a(x, z)\bigr)\,d\mu(z)$. -/
theorem mhKernel_rejectionProb_eq_lintegral (μ : Measure E) [SFinite μ]
    {f : E → ℝ} {q : E → E → ℝ} (hf : Measurable f) (hq : Measurable (Function.uncurry q))
    (x : E) :
    acceptRejectRejectionProb (proposalDensityKernel μ (fun y w ↦ ENNReal.ofReal (q y w)))
      (mhAcceptProb (fun y ↦ ENNReal.ofReal (f y)) (fun y w ↦ ENNReal.ofReal (q y w))) x =
      ∫⁻ z, ENNReal.ofReal (q x z) * (1 - mhAcceptProb (fun y ↦ ENNReal.ofReal (f y))
        (fun y w ↦ ENNReal.ofReal (q y w)) x z) ∂μ := by
  have hq' : Measurable (Function.uncurry fun y w ↦ ENNReal.ofReal (q y w)) := hq.ennreal_ofReal
  have hα := measurable_uncurry_mhAcceptProb hf.ennreal_ofReal hq'
  rw [acceptRejectRejectionProb_apply, proposalDensityKernel_apply μ hq' x]
  exact lintegral_withDensity_eq_lintegral_mul μ hq'.of_uncurry_left
    (show Measurable (fun z ↦ 1 - mhAcceptProb (fun y ↦ ENNReal.ofReal (f y))
      (fun y w ↦ ENNReal.ofReal (q y w)) x z) from measurable_const.sub hα.of_uncurry_left)

/-- Measure-theoretic Metropolis–Hastings kernel decomposition on measurable sets:
$p_{\mathrm{MH}}(x, A) = \int_A q(x, z)\,a(x, z)\,d\mu(z) + \mathbf{1}_A(x)\,r(x)$. -/
theorem mhKernel_eq_proposal_add_dirac (μ : Measure E) [SFinite μ]
    {f : E → ℝ} {q : E → E → ℝ} (hf : Measurable f) (hq : Measurable (Function.uncurry q))
    (x : E) {A : Set E} (hA : MeasurableSet A) :
    mhKernel μ (fun y ↦ ENNReal.ofReal (f y)) (fun y w ↦ ENNReal.ofReal (q y w)) x A =
      (∫⁻ z in A, ENNReal.ofReal (q x z) * mhAcceptProb (fun y ↦ ENNReal.ofReal (f y))
          (fun y w ↦ ENNReal.ofReal (q y w)) x z ∂μ) +
        A.indicator (acceptRejectRejectionProb
          (proposalDensityKernel μ (fun y w ↦ ENNReal.ofReal (q y w)))
          (mhAcceptProb (fun y ↦ ENNReal.ofReal (f y)) (fun y w ↦ ENNReal.ofReal (q y w)))) x := by
  have hq' : Measurable (Function.uncurry fun y w ↦ ENNReal.ofReal (q y w)) := hq.ennreal_ofReal
  have hα := measurable_uncurry_mhAcceptProb hf.ennreal_ofReal hq'
  rw [mhKernel_apply μ hf.ennreal_ofReal hq' (fun _ _ ↦ ENNReal.ofReal_ne_top) x, add_apply,
    withDensity_apply _ hA,
    setLIntegral_withDensity_eq_setLIntegral_mul μ hq'.of_uncurry_left hα.of_uncurry_left hA,
    smul_apply, Measure.dirac_apply' x hA, smul_eq_mul]
  congr 1; classical by_cases hx : x ∈ A <;> simp [hx]

/-- Measure-theoretic detailed balance of `ProbabilityTheory.mhKernel` with respect to
$\mu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$. -/
theorem mhKernel_detailedBalance_measure (μ : Measure E) [SigmaFinite μ]
    {f : E → ℝ} {q : E → E → ℝ} (hf : Measurable f) (hq : Measurable (Function.uncurry q)) :
    (mhKernel μ (fun y ↦ ENNReal.ofReal (f y)) (fun y w ↦ ENNReal.ofReal (q y w))).IsReversible
      (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :=
  isReversible_mhKernel μ hf.ennreal_ofReal hq.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Measure-theoretic invariance of $\mu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$ under
`ProbabilityTheory.mhKernel` for any normalized proposal density $q$. -/
theorem mhKernel_invariant_measure (μ : Measure E) [SigmaFinite μ]
    {f : E → ℝ} {q : E → E → ℝ} (hf : Measurable f) (hq : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x z, 0 ≤ q x z) (hq_int : ∀ x, Integrable (q x) μ)
    (hq_one : ∀ x, ∫ z, q x z ∂μ = 1) :
    (mhKernel μ (fun y ↦ ENNReal.ofReal (f y)) (fun y w ↦ ENNReal.ofReal (q y w))).Invariant
      (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :=
  invariant_mhKernel μ hf.ennreal_ofReal hq.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top) fun x ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hq_int x) (ae_of_all _ (hq_nonneg x)), hq_one x,
        ENNReal.ofReal_one]

end MeasureKernel

end MetropolisHastingsAlgorithm

/-! ### Independence Sampler and Random Walk Metropolis–Hastings -/

section IndependenceAndRWMH

section IndependenceSampler
variable {E : Type*}

/-- State-independent proposal density $q_{\mathrm{Indep}}(x, z) = g(z)$. -/
def independenceProposal (g : E → ℝ) : E → E → ℝ := fun _ z ↦ g z
/-- Definitional unfolding of `independenceProposal`. -/
theorem independenceProposal_def (g : E → ℝ) : independenceProposal g = fun _ z ↦ g z := rfl
/-- Pointwise evaluation of `independenceProposal`. -/
@[simp] theorem independenceProposal_apply (g : E → ℝ) (x z : E) :
    independenceProposal g x z = g z := rfl
/-- Acceptance probability of the independence sampler written as the ratio of importance
weights $w(z) / w(x)$ with $w(x) = f(x) / g(x)$. -/
theorem independenceSampler_acceptProb_eq_ratio (f g : E → ℝ) (x z : E) :
    mhAcceptProbReal f (independenceProposal g) x z = min 1 ((f z / g z) / (f x / g x)) := by
  rw [mhAcceptProbReal_def, independenceProposal_apply, independenceProposal_apply,
    div_div_div_eq, mul_comm (g z) (f x)]

private lemma ofReal_one_div_mul_le {f g : E → ℝ} {M : ℝ} (hM : 0 < M)
    (hbound : ∀ x, f x ≤ M * g x) (x : E) :
    ENNReal.ofReal (1 / M) * ENNReal.ofReal (f x) ≤ ENNReal.ofReal (g x) := by
  rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hM.le)]
  exact ENNReal.ofReal_le_ofReal (by rw [one_div, inv_mul_le_iff₀ hM]; exact hbound x)

variable [MeasurableSpace E]

/-- Measure-space Metropolis–Hastings kernel of the independence sampler with target $f$ and
state-independent proposal $g$ over reference measure $\mu$. -/
noncomputable def independenceSamplerKernel (μ : Measure E) [SFinite μ]
    (f g : E → ℝ) : Kernel E E :=
  mhKernel μ (fun x ↦ ENNReal.ofReal (f x)) (fun _ z ↦ ENNReal.ofReal (g z))
/-- Definitional unfolding of `independenceSamplerKernel`. -/
theorem independenceSamplerKernel_def (μ : Measure E) [SFinite μ] (f g : E → ℝ) :
    independenceSamplerKernel μ f g =
      mhKernel μ (fun x ↦ ENNReal.ofReal (f x)) (fun _ z ↦ ENNReal.ofReal (g z)) := rfl

private lemma isProbabilityMeasure_withDensity_ofReal {μ : Measure E} {f : E → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (hf_one : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg), hf_one,
    ENNReal.ofReal_one]⟩

/-- `independenceSamplerKernel` is a Markov kernel whenever $f, g$ are measurable and $g$ is a
probability density with respect to $\mu$. -/
theorem isMarkovKernel_independenceSamplerKernel (μ : Measure E) [SFinite μ]
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_int : Integrable g μ) (hg_one : ∫ z, g z ∂μ = 1) :
    IsMarkovKernel (independenceSamplerKernel μ f g) :=
  isMarkovKernel_mhKernel μ hf.ennreal_ofReal (hg.ennreal_ofReal.comp measurable_snd) fun _ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg), hg_one,
      ENNReal.ofReal_one]

/-- Stationary expected acceptance rate of the independence sampler: if probability densities $f$
and $g$ satisfy $f(x) \le M\,g(x)$ everywhere with $M \ge 1$, then under independent
$(X, Z) \sim \mu_f \otimes \mu_g$ the expected acceptance probability is at least $1 / M$. -/
theorem independenceSampler_acceptanceRate_ge (μ : Measure E) [SFinite μ]
    {f g : E → ℝ} {M : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ z, 0 ≤ g z)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_one : ∫ x, f x ∂μ = 1) (hg_one : ∫ z, g z ∂μ = 1)
    (hM : 1 ≤ M) (hbound : ∀ x, f x ≤ M * g x) :
    1 / M ≤ ∫ p, (mhAcceptProb (fun y ↦ ENNReal.ofReal (f y))
      (fun _ y ↦ ENNReal.ofReal (g y)) p.1 p.2).toReal
        ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun z ↦ ENNReal.ofReal (g z)))) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  set μf : Measure E := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  set μg : Measure E := μ.withDensity (fun z ↦ ENNReal.ofReal (g z))
  have hμf := isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_int hf_one
  have hμg := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_int hg_one
  let α : E → E → ℝ≥0∞ :=
    mhAcceptProb (fun y ↦ ENNReal.ofReal (f y)) (fun _ y ↦ ENNReal.ofReal (g y))
  have hα_meas : Measurable (Function.uncurry α) :=
    measurable_uncurry_mhAcceptProb hf_meas.ennreal_ofReal
      (hg_meas.ennreal_ofReal.comp measurable_snd)
  have hα_int : Integrable (fun p : E × E ↦ (α p.1 p.2).toReal) (μf.prod μg) :=
    Integrable.of_bound (ENNReal.measurable_toReal.comp hα_meas).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (mhAcceptProb_le_one _ _ p.1 p.2))
  have hf_lint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg), hf_one,
      ENNReal.ofReal_one]
  have hlint : ENNReal.ofReal (1 / M) ≤ ∫⁻ p, α p.1 p.2 ∂(μf.prod μg) := by
    rw [show (∫⁻ p, α p.1 p.2 ∂(μf.prod μg)) = ∫⁻ p, Function.uncurry α p ∂(μf.prod μg) from rfl,
      lintegral_prod _ hα_meas.aemeasurable]
    have hinner (x : E) : ∫⁻ z, α x z ∂μg = ∫⁻ z, ENNReal.ofReal (g z) * α x z ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ hg_meas.ennreal_ofReal hα_meas.of_uncurry_left
    simp_rw [Function.uncurry_apply_pair, hinner]
    have hm_inner : Measurable fun x ↦ ∫⁻ z, ENNReal.ofReal (g z) * α x z ∂μ :=
      ((hg_meas.ennreal_ofReal.comp measurable_snd).mul hα_meas).lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul μ hf_meas.ennreal_ofReal hm_inner]
    simp only [Pi.mul_apply]
    have hstep : (∫⁻ x, ENNReal.ofReal (f x) * ∫⁻ z, ENNReal.ofReal (g z) * α x z ∂μ ∂μ) =
        ∫⁻ x, ∫⁻ z, min (ENNReal.ofReal (f x) * ENNReal.ofReal (g z))
          (ENNReal.ofReal (f z) * ENNReal.ofReal (g x)) ∂μ ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← lintegral_const_mul _ (show Measurable fun z ↦ ENNReal.ofReal (g z) * α x z from
          hg_meas.ennreal_ofReal.mul hα_meas.of_uncurry_left)]
        exact lintegral_congr fun z ↦ by
          rw [← mul_assoc]
          exact mul_mhAcceptProb_eq_min (π := fun y ↦ ENNReal.ofReal (f y))
            (q := fun _ y ↦ ENNReal.ofReal (g y))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    rw [hstep]
    calc ENNReal.ofReal (1 / M)
        = ENNReal.ofReal (1 / M) * (∫⁻ x, ENNReal.ofReal (f x) ∂μ) *
            ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by rw [hf_lint, mul_one, mul_one]
      _ = ∫⁻ x, ENNReal.ofReal (1 / M) * ENNReal.ofReal (f x) *
            (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ∂μ := by
          rw [lintegral_mul_const _ (show Measurable fun x ↦ ENNReal.ofReal (1 / M) *
              ENNReal.ofReal (f x) from measurable_const.mul hf_meas.ennreal_ofReal),
            lintegral_const_mul _ hf_meas.ennreal_ofReal]
      _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (1 / M) * ENNReal.ofReal (f x) *
            ENNReal.ofReal (f z) ∂μ ∂μ :=
          lintegral_congr fun x ↦ (lintegral_const_mul _ hf_meas.ennreal_ofReal).symm
      _ ≤ ∫⁻ x, ∫⁻ z, min (ENNReal.ofReal (f x) * ENNReal.ofReal (g z))
            (ENNReal.ofReal (f z) * ENNReal.ofReal (g x)) ∂μ ∂μ :=
          lintegral_mono fun x ↦ lintegral_mono fun z ↦ le_min
            (by rw [mul_comm (ENNReal.ofReal (1 / M)), mul_assoc]
                exact mul_le_mul_right (ofReal_one_div_mul_le hMpos hbound z) _)
            (by rw [mul_comm (ENNReal.ofReal (1 / M) * _)]
                exact mul_le_mul_right (ofReal_one_div_mul_le hMpos hbound x) _)
  have hof : ENNReal.ofReal (∫ p, (α p.1 p.2).toReal ∂(μf.prod μg)) =
      ∫⁻ p, α p.1 p.2 ∂(μf.prod μg) := by
    rw [ofReal_integral_eq_lintegral_ofReal hα_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun p ↦ ENNReal.ofReal_toReal (mhAcceptProb_ne_top _ _ p.1 p.2)
  rw [← hof] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).mp hlint

/-- Global Doeblin minorization of the independence sampler: when $f(x) \le M\,g(x)$ everywhere
with $M > 0$, $p_{\mathrm{Indep}}(x, A) \ge (1 / M)\,\mu_f(A)$ for every $x$ and measurable $A$. -/
theorem independenceSampler_doeblinMinorized (μ : Measure E) [SFinite μ]
    {f g : E → ℝ} {M : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (hf_one : ∫ x, f x ∂μ = 1)
    (hM : 0 < M) (hbound : ∀ x, f x ≤ M * g x) :
    IsDoeblinMinorized (independenceSamplerKernel μ f g) (1 / M)
      (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))) := by
  have hμf := isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_int hf_one
  have hq_meas : Measurable (Function.uncurry fun (_ : E) (z : E) ↦ g z) :=
    hg_meas.comp measurable_snd
  refine isDoeblinMinorized_iff.mpr ⟨one_div_nonneg.mpr hM.le, hμf, fun x A hA ↦ ?_⟩
  rw [independenceSamplerKernel_def, mhKernel_eq_proposal_add_dirac μ hf_meas hq_meas x hA,
    withDensity_apply _ hA, ← lintegral_const_mul _ hf_meas.ennreal_ofReal]
  refine (lintegral_mono fun z ↦ ?_).trans le_self_add
  set fx : ℝ≥0∞ := ENNReal.ofReal (f x); set fz : ℝ≥0∞ := ENNReal.ofReal (f z)
  set gx : ℝ≥0∞ := ENNReal.ofReal (g x); set gz : ℝ≥0∞ := ENNReal.ofReal (g z)
  set α : ℝ≥0∞ :=
    mhAcceptProb (fun y ↦ ENNReal.ofReal (f y)) (fun _ y ↦ ENNReal.ofReal (g y)) x z
  by_cases h0 : fx * gz = 0
  · rw [show α = 1 from mhAcceptProb_of_mul_eq_zero h0, mul_one]
    exact ofReal_one_div_mul_le hM hbound z
  · rw [← ENNReal.mul_le_mul_iff_right (left_ne_zero_of_mul h0) ENNReal.ofReal_ne_top]
    have hmin : fx * (gz * α) = min (fx * gz) (fz * gx) := by
      rw [← mul_assoc]
      exact mul_mhAcceptProb_eq_min (π := fun y ↦ ENNReal.ofReal (f y))
        (q := fun _ y ↦ ENNReal.ofReal (g y))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    rw [hmin]
    refine le_min (mul_le_mul_right (ofReal_one_div_mul_le hM hbound z) fx) ?_
    rw [mul_comm (ENNReal.ofReal (1 / M)) fz, mul_left_comm, mul_comm fx]
    exact mul_le_mul_right (ofReal_one_div_mul_le hM hbound x) fz

/-- Uniform geometric ergodicity of the independence sampler from any initial probability law
$\pi_0$: $d_{\mathrm{TV}}(p_{\mathrm{Indep}}^n \circ_m \pi_0, \mu_f) \le (1 - 1 / M)^n$. -/
theorem independenceSampler_uniform_ergodic_comp (μ : Measure E) [SigmaFinite μ]
    {f g : E → ℝ} {M : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ z, 0 ≤ g z)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_one : ∫ x, f x ∂μ = 1) (hg_one : ∫ z, g z ∂μ = 1)
    (hM : 1 ≤ M) (hbound : ∀ x, f x ≤ M * g x)
    (π₀ : Measure E) [IsProbabilityMeasure π₀] (n : ℕ) :
    probTvDist ((independenceSamplerKernel μ f g ^ n : Kernel E E) ∘ₘ π₀)
      (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))) ≤ (1 - 1 / M) ^ n := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hmk := isMarkovKernel_independenceSamplerKernel μ hf_meas hg_meas hg_nonneg hg_int hg_one
  have hμf := isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_int hf_one
  have hinv := mhKernel_invariant_measure μ hf_meas
    (show Measurable (Function.uncurry fun (_ : E) (z : E) ↦ g z) from hg_meas.comp measurable_snd)
    (fun _ z ↦ hg_nonneg z) (fun _ ↦ hg_int) (fun _ ↦ hg_one)
  have hDoeb := independenceSampler_doeblinMinorized μ hf_meas hg_meas hf_nonneg hf_int hf_one
    hMpos hbound
  have hstep := hDoeb.tvDist_pow_comp_invariant_le (μ := π₀) hinv n
  have htv1 := probTvDist_le_one π₀ (μ.withDensity (fun z ↦ ENNReal.ofReal (f z)))
  have hpow : 0 ≤ (1 - 1 / M) ^ n := pow_nonneg (sub_nonneg.mpr ((div_le_one hMpos).mpr hM)) n
  rw [probTvDist_def] at htv1 ⊢; nlinarith

/-- Uniform geometric ergodicity of the independence sampler from every state $x \in E$:
$d_{\mathrm{TV}}(p_{\mathrm{Indep}}^n(x, \cdot), \mu_f) \le (1 - 1 / M)^n$ for all $n$. -/
theorem independenceSampler_uniform_ergodic (μ : Measure E) [SigmaFinite μ]
    {f g : E → ℝ} {M : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ z, 0 ≤ g z)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_one : ∫ x, f x ∂μ = 1) (hg_one : ∫ z, g z ∂μ = 1)
    (hM : 1 ≤ M) (hbound : ∀ x, f x ≤ M * g x) (x : E) (n : ℕ) :
    probTvDist ((independenceSamplerKernel μ f g ^ n : Kernel E E) x)
      (μ.withDensity (fun z ↦ ENNReal.ofReal (f z))) ≤ (1 - 1 / M) ^ n := by
  rw [← Measure.dirac_bind (independenceSamplerKernel μ f g ^ n : Kernel E E).measurable x]
  exact independenceSampler_uniform_ergodic_comp μ hf_meas hg_meas hf_nonneg hg_nonneg
    hf_int hg_int hf_one hg_one hM hbound (Measure.dirac x) n

end IndependenceSampler

section RandomWalkMH

/-- Random walk proposal transition density $q_{\mathrm{RWMH}}(x, z) = g(z - x)$. -/
def rwmhProposal {E : Type*} [Sub E] (g : E → ℝ) : E → E → ℝ := fun x z ↦ g (z - x)
/-- Definitional unfolding of `rwmhProposal`. -/
theorem rwmhProposal_def {E : Type*} [Sub E] (g : E → ℝ) :
    rwmhProposal g = fun x z ↦ g (z - x) := rfl
/-- Pointwise evaluation of `rwmhProposal`. -/
@[simp] theorem rwmhProposal_apply {E : Type*} [Sub E] (g : E → ℝ) (x z : E) :
    rwmhProposal g x z = g (z - x) := rfl
/-- Symmetric random walk Metropolis–Hastings simplification: when $q(x, z) = g(z - x)$ with
$g(-u) = g(u)$ and $g(z - x) > 0$, the acceptance probability equals $\min(1, f(z) / f(x))$. -/
theorem rwmh_symm_acceptProb {E : Type*} [AddGroup E] {f g : E → ℝ} {x z : E}
    (hsymm : ∀ u, g (-u) = g u) (hg_pos : 0 < g (z - x)) :
    mhAcceptProbReal f (rwmhProposal g) x z = min 1 (f z / f x) :=
  mhAcceptProbReal_of_symm (by rw [rwmhProposal_apply, rwmhProposal_apply, ← neg_sub, hsymm])
    hg_pos
/-- Kernel-level RWMH identity: for symmetric $q(x, z) = g(z - x)$, `mhKernel` equals the
accept–reject kernel driven by `ProbabilityTheory.targetRatioAcceptProb`. -/
theorem rwmhKernel_eq_acceptRejectKernel_of_symm {E : Type*} [MeasurableSpace E] [AddGroup E]
    (μ : Measure E) [SFinite μ] {f g : E → ℝ} (hf : Measurable f)
    (hq : Measurable (Function.uncurry (rwmhProposal g))) (hsymm : ∀ u, g (-u) = g u) :
    mhKernel μ (fun x ↦ ENNReal.ofReal (f x)) (fun x z ↦ ENNReal.ofReal (rwmhProposal g x z)) =
      acceptRejectKernel
        (proposalDensityKernel μ (fun x z ↦ ENNReal.ofReal (rwmhProposal g x z)))
        (targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (f x))) :=
  mhKernel_eq_acceptRejectKernel_of_symm μ hf.ennreal_ofReal hq.ennreal_ofReal
    (fun x z ↦ by rw [rwmhProposal_apply, rwmhProposal_apply, ← neg_sub, hsymm])
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

end RandomWalkMH

section ContinuousGaussianWitness

/-- Continuous-space witness for the independence sampler: targeting $\mathcal{N}(0, 1)$ with
proposal $\mathcal{N}(0, 2)$ satisfies $f(x) \le \sqrt{2}\,g(x)$ on $\mathbb{R}$, giving
acceptance rate at least $1 / \sqrt{2}$ and uniform geometric mixing at rate $(1 - 1 / \sqrt{2})^n$.
-/
theorem gaussian_independenceSampler_witness :
    (∀ x : ℝ, gaussianPDFReal 0 1 x ≤ √2 * gaussianPDFReal 0 2 x) ∧
      (1 / √2 ≤ ∫ p, (mhAcceptProb (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y))
        (fun _ y ↦ ENNReal.ofReal (gaussianPDFReal 0 2 y)) p.1 p.2).toReal
          ∂((gaussianReal 0 1).prod (gaussianReal 0 2))) ∧
      ∀ (x : ℝ) (n : ℕ),
        probTvDist ((independenceSamplerKernel volume (gaussianPDFReal 0 1)
          (gaussianPDFReal 0 2) ^ n : Kernel ℝ ℝ) x) (gaussianReal 0 1) ≤ (1 - 1 / √2) ^ n := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have h2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hM : (1 : ℝ) ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hbound : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ √2 * gaussianPDFReal 0 2 x := fun x ↦ by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, mul_one]
    have hcoeff : √2 * (√(2 * Real.pi * 2))⁻¹ = (√(2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv, ← mul_assoc,
        mul_comm (√2), mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', mul_one]
    rw [← mul_assoc, hcoeff]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [sq_nonneg x])) (by positivity)
  have hg1 : volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) =
      gaussianReal 0 1 := by rw [gaussianReal_of_var_ne_zero _ h1, gaussianPDF_def]
  have hg2 : volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 2 x)) =
      gaussianReal 0 2 := by rw [gaussianReal_of_var_ne_zero _ h2, gaussianPDF_def]
  refine ⟨hbound, ?_, fun x n ↦ ?_⟩
  · rw [← hg1, ← hg2]
    exact independenceSampler_acceptanceRate_ge volume (measurable_gaussianPDFReal 0 1)
      (measurable_gaussianPDFReal 0 2) (gaussianPDFReal_nonneg 0 1) (gaussianPDFReal_nonneg 0 2)
      (integrable_gaussianPDFReal 0 1) (integrable_gaussianPDFReal 0 2)
      (integral_gaussianPDFReal_eq_one 0 h1) (integral_gaussianPDFReal_eq_one 0 h2) hM hbound
  · rw [← hg1]
    exact independenceSampler_uniform_ergodic volume (measurable_gaussianPDFReal 0 1)
      (measurable_gaussianPDFReal 0 2) (gaussianPDFReal_nonneg 0 1) (gaussianPDFReal_nonneg 0 2)
      (integrable_gaussianPDFReal 0 1) (integrable_gaussianPDFReal 0 2)
      (integral_gaussianPDFReal_eq_one 0 h1) (integral_gaussianPDFReal_eq_one 0 h2) hM hbound x n

end ContinuousGaussianWitness

end IndependenceAndRWMH

/-! ### Annealing, Tempering, Simulated Annealing, and Parallel Tempering -/

section AnnealingAndTempering

section TemperedModeAndGaussian

/-- Power-tempered unnormalized density $f_\beta(x) = f(x)^\beta$ at inverse temperature $\beta$.
-/
noncomputable def temperedDensity {E : Type*} (f : E → ℝ) (β : ℝ) (x : E) : ℝ := (f x) ^ β
/-- Definitional unfolding of `temperedDensity`. -/
theorem temperedDensity_def {E : Type*} (f : E → ℝ) (β : ℝ) (x : E) :
    temperedDensity f β x = (f x) ^ β := rfl
/-- Pointwise evaluation of `temperedDensity`. -/
@[simp] theorem temperedDensity_apply {E : Type*} (f : E → ℝ) (β : ℝ) (x : E) :
    temperedDensity f β x = (f x) ^ β := rfl
/-- Mode preservation under power tempering: for $\beta > 0$ and $f \ge 0$, $\xi$ globally
maximizes $f$ if and only if $\xi$ globally maximizes $f^\beta$. -/
theorem tempered_preserves_mode {E : Type*} {f : E → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : ∀ x, 0 ≤ f x) (ξ : E) :
    (∀ x, f x ≤ f ξ) ↔ (∀ x, temperedDensity f β x ≤ temperedDensity f β ξ) :=
  forall_congr' fun x ↦ by
    rw [temperedDensity_apply, temperedDensity_apply, Real.rpow_le_rpow_iff (hf x) (hf ξ) hβ]
/-- Minimizing a potential $V$ is equivalent to maximizing the Gibbs density $\exp(-\beta\,V)$
for any $\beta > 0$. -/
theorem gibbs_mode_iff_isMin {E : Type*} {V : E → ℝ} {β : ℝ} (hβ : 0 < β) (ξ : E) :
    (∀ x, V ξ ≤ V x) ↔ (∀ x, Real.exp (-β * V x) ≤ Real.exp (-β * V ξ)) :=
  forall_congr' fun x ↦ by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hβ]
/-- The mean $\mu$ is a global mode of the univariate Gaussian density $\mathcal{N}(\mu, v)$ for
any positive variance $v > 0$. -/
theorem gaussianPDFReal_mode (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ gaussianPDFReal μ v μ := by
  simp only [gaussianPDFReal_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Tempering a univariate Gaussian density $\mathcal{N}(\mu, \sigma^2)$ to power $\beta > 0$
yields a positive scalar multiple of $\mathcal{N}(\mu, \sigma^2 / \beta)$. -/
theorem tempered_gaussian_pdf (μ : ℝ) {v β : ℝ≥0} (hv : v ≠ 0) (hβ : β ≠ 0) (x : ℝ) :
    temperedDensity (gaussianPDFReal μ v) (β : ℝ) x =
      (√(2 * Real.pi * ((v / β : ℝ≥0) : ℝ)) * (√(2 * Real.pi * (v : ℝ)))⁻¹ ^ (β : ℝ)) *
        gaussianPDFReal μ (v / β) x := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hβpos : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hβ)
  have hvbpos : (0 : ℝ) < ((v / β : ℝ≥0) : ℝ) := by rw [NNReal.coe_div]; exact div_pos hvpos hβpos
  simp only [temperedDensity_apply, gaussianPDFReal_def]
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  have hexp : (-(x - μ) ^ 2 / (2 * (v : ℝ))) * (β : ℝ) =
      -(x - μ) ^ 2 / (2 * ((v / β : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_div]; field_simp [hvpos.ne', hβpos.ne']
  have h1 : √(2 * Real.pi * ((v / β : ℝ≥0) : ℝ)) *
      (√(2 * Real.pi * ((v / β : ℝ≥0) : ℝ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hexp]
  linear_combination -(√(2 * Real.pi * (v : ℝ)))⁻¹ ^ (β : ℝ) *
    Real.exp (-(x - μ) ^ 2 / (2 * ((v / β : ℝ≥0) : ℝ))) * h1

/-- Normalizing the power-tempered Gaussian density $x \mapsto \mathrm{gaussianPDFReal}(\mu, v,
x)^\beta$ against Lebesgue measure recovers $\mathcal{N}(\mu, v / \beta)$. -/
theorem tempered_gaussian_normalizedMeasure (μ : ℝ) {v β : ℝ≥0} (hv : v ≠ 0) (hβ : β ≠ 0) :
    normalizedDensityMeasure volume
      (fun x ↦ ENNReal.ofReal (temperedDensity (gaussianPDFReal μ v) (β : ℝ) x)) =
        gaussianReal μ (v / β) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvb : v / β ≠ 0 := div_ne_zero hv hβ
  have hvbpos : (0 : ℝ) < ((v / β : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvb)
  set c : ℝ := √(2 * Real.pi * ((v / β : ℝ≥0) : ℝ)) * (√(2 * Real.pi * (v : ℝ)))⁻¹ ^ (β : ℝ)
  have hcpos : 0 < c := by positivity
  have hfun : (fun x ↦ ENNReal.ofReal (temperedDensity (gaussianPDFReal μ v) (β : ℝ) x)) =
      ENNReal.ofReal c • gaussianPDF μ (v / β) := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]
    rw [tempered_gaussian_pdf μ hv hβ x, ENNReal.ofReal_mul hcpos.le, gaussianPDF_def]
  have hZ : (∫⁻ x, (ENNReal.ofReal c • gaussianPDF μ (v / β)) x) = ENNReal.ofReal c := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [lintegral_const_mul _ (measurable_gaussianPDF μ (v / β)), gaussianPDF_def,
      lintegral_gaussianPDFReal_eq_one μ hvb, mul_one]
  rw [normalizedDensityMeasure_def, hfun, hZ, gaussianReal_of_var_ne_zero μ hvb,
    withDensity_smul _ (measurable_gaussianPDF μ (v / β)), smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcpos).ne' ENNReal.ofReal_ne_top, one_smul]

end TemperedModeAndGaussian

section SimulatedAnnealing

/-- Acceptance probability of symmetric RWMH for a power-tempered density $f^\beta$:
$a(x, z) = \min\bigl(1, (f(z) / f(x))^\beta\bigr)$. -/
theorem tempered_rwmh_symm_acceptProb {E : Type*} [AddGroup E] {f g : E → ℝ} {β : ℝ} {x z : E}
    (hsymm : ∀ u, g (-u) = g u) (hg_pos : 0 < g (z - x)) (hfx : 0 ≤ f x) (hfz : 0 ≤ f z) :
    mhAcceptProbReal (temperedDensity f β) (rwmhProposal g) x z = min 1 ((f z / f x) ^ β) := by
  rw [rwmh_symm_acceptProb hsymm hg_pos, temperedDensity_apply, temperedDensity_apply,
    Real.div_rpow hfz hfx]

/-- In the low-temperature limit $\beta \to \infty$, downhill acceptance probabilities
$\min\bigl(1, (a / b)^\beta\bigr)$ with $0 \le a < b$ vanish. -/
theorem tendsto_tempered_acceptProb_zero_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun β : ℝ ↦ min 1 ((a / b) ^ β)) atTop (𝓝 0) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hlim : Tendsto (fun β : ℝ ↦ (a / b) ^ β) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (div_nonneg ha hb.le) with h0 | hpos
    · rw [← h0]
      exact tendsto_const_nhds.congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ (Real.zero_rpow hβ.ne').symm)
    · rw [show (fun β : ℝ ↦ (a / b) ^ β) = fun β ↦ Real.exp (Real.log (a / b) * β) from
        funext fun β ↦ Real.rpow_def_of_pos hpos β]
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (Real.log_neg hpos ((div_lt_one hb).mpr hab)) tendsto_id)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hlim

/-- Simulated annealing acceptance probability for a symmetric random walk proposal and Gibbs
target $f_\beta(x) = \exp(-\beta\,V(x))$:
$a(x, z) = \min\bigl(1, \exp(-\beta\,(V(z) - V(x)))\bigr)$. -/
theorem simulatedAnnealing_symm_acceptProb {E : Type*} [AddGroup E] {V g : E → ℝ} {β : ℝ}
    {x z : E} (hsymm : ∀ u, g (-u) = g u) (hg_pos : 0 < g (z - x)) :
    mhAcceptProbReal (fun y ↦ Real.exp (-β * V y)) (rwmhProposal g) x z =
      min 1 (Real.exp (-β * (V z - V x))) := by
  rw [rwmh_symm_acceptProb hsymm hg_pos, ← Real.exp_sub]; congr 2; ring

end SimulatedAnnealing

section ParallelTempering
variable {ι E : Type*}

/-- Product target density $F(x_1, \ldots, x_K) = \prod_{k \in \iota} f_k(x_k)$. -/
def productTargetDensity [Fintype ι] (f : ι → E → ℝ) (x : ι → E) : ℝ := ∏ k : ι, f k (x k)
/-- Definitional unfolding of `productTargetDensity`. -/
theorem productTargetDensity_def [Fintype ι] (f : ι → E → ℝ) (x : ι → E) :
    productTargetDensity f x = ∏ k : ι, f k (x k) := rfl
/-- State-swap configuration map exchanging coordinates $\ell$ and $m$ of $x : \iota \to E$. -/
def swapConfig [DecidableEq ι] (ℓ m : ι) (x : ι → E) : ι → E := x ∘ Equiv.swap ℓ m
/-- Definitional unfolding of `swapConfig`. -/
theorem swapConfig_def [DecidableEq ι] (ℓ m : ι) (x : ι → E) :
    swapConfig ℓ m x = x ∘ Equiv.swap ℓ m := rfl
/-- Swapping coordinates $\ell$ and $m$ twice restores the original configuration. -/
@[simp] theorem swapConfig_swapConfig [DecidableEq ι] (ℓ m : ι) (x : ι → E) :
    swapConfig ℓ m (swapConfig ℓ m x) = x := by ext k; simp [swapConfig_def]

/-- Parallel tempering swap acceptance probability
$a_{\ell, m}(x) = \min\bigl(1, (f_\ell(x_m)\,f_m(x_\ell)) / (f_m(x_m)\,f_\ell(x_\ell))\bigr)$. -/
noncomputable def parallelTemperingSwapAcceptProb (f : ι → E → ℝ) (ℓ m : ι) (x : ι → E) : ℝ :=
  min 1 ((f ℓ (x m) * f m (x ℓ)) / (f m (x m) * f ℓ (x ℓ)))
/-- Definitional unfolding of `parallelTemperingSwapAcceptProb`. -/
theorem parallelTemperingSwapAcceptProb_def (f : ι → E → ℝ) (ℓ m : ι) (x : ι → E) :
    parallelTemperingSwapAcceptProb f ℓ m x =
      min 1 ((f ℓ (x m) * f m (x ℓ)) / (f m (x m) * f ℓ (x ℓ))) := rfl
/-- The parallel tempering swap acceptance probability is at most $1$. -/
theorem parallelTemperingSwapAcceptProb_le_one (f : ι → E → ℝ) (ℓ m : ι) (x : ι → E) :
    parallelTemperingSwapAcceptProb f ℓ m x ≤ 1 := min_le_left _ _
/-- For nonnegative chain densities, `parallelTemperingSwapAcceptProb` is nonnegative. -/
theorem parallelTemperingSwapAcceptProb_nonneg {f : ι → E → ℝ} (hf : ∀ k y, 0 ≤ f k y)
    (ℓ m : ι) (x : ι → E) : 0 ≤ parallelTemperingSwapAcceptProb f ℓ m x :=
  le_min zero_le_one (div_nonneg (mul_nonneg (hf ℓ _) (hf m _)) (mul_nonneg (hf m _) (hf ℓ _)))

private lemma productTargetDensity_split [Fintype ι] [DecidableEq ι]
    (f : ι → E → ℝ) {ℓ m : ι} (hℓm : ℓ ≠ m) (x : ι → E) :
    productTargetDensity f x =
      (∏ k ∈ (Finset.univ.erase m).erase ℓ, f k (x k)) * (f m (x m) * f ℓ (x ℓ)) := by
  have hℓmem : ℓ ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hℓm, Finset.mem_univ ℓ⟩
  rw [productTargetDensity_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase _ _ hℓmem]; ring

/-- Pointwise swap-flux balance for parallel tempering: for distinct chains $\ell \neq m$ and
nonnegative chain densities $f_k$,
$F(x)\,a_{\ell, m}(x) = F(x^{\ell \leftrightarrow m})\,a_{\ell, m}(x^{\ell \leftrightarrow m})$. -/
theorem parallelTempering_swap_flux_balance [Fintype ι] [DecidableEq ι]
    {f : ι → E → ℝ} (hf : ∀ k y, 0 ≤ f k y) {ℓ m : ι} (hℓm : ℓ ≠ m) (x : ι → E) :
    productTargetDensity f x * parallelTemperingSwapAcceptProb f ℓ m x =
      productTargetDensity f (swapConfig ℓ m x) *
        parallelTemperingSwapAcceptProb f ℓ m (swapConfig ℓ m x) := by
  set R : ℝ := ∏ k ∈ (Finset.univ.erase m).erase ℓ, f k (x k)
  have hR_swap : (∏ k ∈ (Finset.univ.erase m).erase ℓ, f k (swapConfig ℓ m x k)) = R :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp [swapConfig_def, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  have hmin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * min 1 (b / a) = min a b := by
    rcases eq_or_lt_of_le ha with rfl | hpos
    · rw [zero_mul, min_eq_left hb]
    · rw [mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ hpos.ne']
  have hlhs : productTargetDensity f x * parallelTemperingSwapAcceptProb f ℓ m x =
      R * min (f m (x m) * f ℓ (x ℓ)) (f ℓ (x m) * f m (x ℓ)) := by
    rw [productTargetDensity_split f hℓm x, mul_assoc, parallelTemperingSwapAcceptProb_def,
      hmin _ _ (mul_nonneg (hf m _) (hf ℓ _)) (mul_nonneg (hf ℓ _) (hf m _))]
  have hrhs : productTargetDensity f (swapConfig ℓ m x) *
      parallelTemperingSwapAcceptProb f ℓ m (swapConfig ℓ m x) =
      R * min (f m (x ℓ) * f ℓ (x m)) (f ℓ (x ℓ) * f m (x m)) := by
    rw [productTargetDensity_split f hℓm (swapConfig ℓ m x), hR_swap, mul_assoc,
      parallelTemperingSwapAcceptProb_def]
    simp only [swapConfig_def, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hmin _ _ (mul_nonneg (hf m _) (hf ℓ _)) (mul_nonneg (hf ℓ _) (hf m _))]
  rw [hlhs, hrhs, mul_comm (f m (x ℓ)) (f ℓ (x m)), mul_comm (f ℓ (x ℓ)) (f m (x m)), min_comm]

/-- Transition matrix of a single parallel tempering swap attempt between chains $\ell$ and $m$. -/
noncomputable def parallelTemperingSwapMatrix [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (f : ι → E → ℝ) (ℓ m : ι) : Matrix (ι → E) (ι → E) ℝ :=
  Matrix.of fun x z ↦
    (if z = swapConfig ℓ m x then parallelTemperingSwapAcceptProb f ℓ m x else 0) +
      (if z = x then 1 - parallelTemperingSwapAcceptProb f ℓ m x else 0)
/-- Definitional unfolding of `parallelTemperingSwapMatrix`. -/
theorem parallelTemperingSwapMatrix_def [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (f : ι → E → ℝ) (ℓ m : ι) :
    parallelTemperingSwapMatrix f ℓ m = Matrix.of fun x z ↦
      (if z = swapConfig ℓ m x then parallelTemperingSwapAcceptProb f ℓ m x else 0) +
        (if z = x then 1 - parallelTemperingSwapAcceptProb f ℓ m x else 0) := rfl

/-- On a finite state space, the parallel tempering swap matrix is row-stochastic. -/
theorem isStochasticMatrix_parallelTemperingSwapMatrix [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] {f : ι → E → ℝ} (hf : ∀ k y, 0 ≤ f k y) (ℓ m : ι) :
    IsStochasticMatrix (parallelTemperingSwapMatrix f ℓ m) := by
  refine (isStochasticMatrix_iff _).mpr ⟨fun x z ↦ ?_, fun x ↦ by
    simp [parallelTemperingSwapMatrix_def, Finset.sum_add_distrib]⟩
  rw [parallelTemperingSwapMatrix_def, Matrix.of_apply]
  exact add_nonneg (by split_ifs <;> [exact parallelTemperingSwapAcceptProb_nonneg hf ℓ m x; rfl])
    (by split_ifs <;> [exact sub_nonneg.mpr (parallelTemperingSwapAcceptProb_le_one f ℓ m x); rfl])

/-- Pointwise detailed balance of the parallel tempering swap transition matrix with respect to
the product target density $F(x) = \prod_k f_k(x_k)$. -/
theorem parallelTempering_swap_detailedBalance [Fintype ι] [DecidableEq ι] [DecidableEq E]
    {f : ι → E → ℝ} (hf : ∀ k y, 0 ≤ f k y) {ℓ m : ι} (hℓm : ℓ ≠ m) (x z : ι → E) :
    productTargetDensity f x * parallelTemperingSwapMatrix f ℓ m x z =
      productTargetDensity f z * parallelTemperingSwapMatrix f ℓ m z x := by
  simp only [parallelTemperingSwapMatrix_def, Matrix.of_apply, mul_add]
  congr 1
  · by_cases h : z = swapConfig ℓ m x
    · subst h; simp only [swapConfig_swapConfig, ↓reduceIte]
      exact parallelTempering_swap_flux_balance hf hℓm x
    · have h' : x ≠ swapConfig ℓ m z := fun heq ↦ h (by rw [heq, swapConfig_swapConfig])
      simp only [h, h', ↓reduceIte, mul_zero]
  · by_cases h : z = x
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

/-- Measurability of `swapConfig ℓ m` on a product measurable space. -/
theorem measurable_swapConfig [DecidableEq ι] [MeasurableSpace E] (ℓ m : ι) :
    Measurable (swapConfig (E := E) ℓ m) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Equiv.swap ℓ m k)

/-- General measure-space parallel tempering swap kernel proposing `swapConfig ℓ m x` with
acceptance probability `parallelTemperingSwapAcceptProb f ℓ m x`. -/
noncomputable def parallelTemperingSwapKernel [DecidableEq ι] [MeasurableSpace E]
    (f : ι → E → ℝ) (ℓ m : ι) : Kernel (ι → E) (ι → E) :=
  acceptRejectKernel (Kernel.deterministic (swapConfig ℓ m) (measurable_swapConfig ℓ m))
    (fun x _ ↦ ENNReal.ofReal (parallelTemperingSwapAcceptProb f ℓ m x))
/-- Definitional unfolding of `parallelTemperingSwapKernel`. -/
theorem parallelTemperingSwapKernel_def [DecidableEq ι] [MeasurableSpace E]
    (f : ι → E → ℝ) (ℓ m : ι) :
    parallelTemperingSwapKernel f ℓ m =
      acceptRejectKernel (Kernel.deterministic (swapConfig ℓ m) (measurable_swapConfig ℓ m))
        (fun x _ ↦ ENNReal.ofReal (parallelTemperingSwapAcceptProb f ℓ m x)) := rfl

private lemma measurable_parallelTemperingSwapAcceptProb [MeasurableSpace E]
    {f : ι → E → ℝ} (hf : ∀ k, Measurable (f k)) (ℓ m : ι) :
    Measurable (parallelTemperingSwapAcceptProb f ℓ m) :=
  measurable_const.min
    ((((hf ℓ).comp (measurable_pi_apply m)).mul ((hf m).comp (measurable_pi_apply ℓ))).div
      (((hf m).comp (measurable_pi_apply m)).mul ((hf ℓ).comp (measurable_pi_apply ℓ))))

/-- The parallel tempering swap kernel is a Markov kernel for measurable chain densities. -/
theorem isMarkovKernel_parallelTemperingSwapKernel [DecidableEq ι] [MeasurableSpace E]
    {f : ι → E → ℝ} (hf : ∀ k, Measurable (f k)) (ℓ m : ι) :
    IsMarkovKernel (parallelTemperingSwapKernel f ℓ m) :=
  isMarkovKernel_acceptRejectKernel _
    ((measurable_parallelTemperingSwapAcceptProb hf ℓ m).ennreal_ofReal.comp measurable_fst)
    (fun x _ ↦ ENNReal.ofReal_le_one.mpr (parallelTemperingSwapAcceptProb_le_one f ℓ m x))

/-- Measure-theoretic detailed balance of `parallelTemperingSwapKernel` on an arbitrary
measurable space with respect to the product density target over $\mu^{\otimes \iota}$. -/
theorem parallelTempering_swapKernel_detailedBalance [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] {f : ι → E → ℝ}
    (hf_meas : ∀ k, Measurable (f k)) (hf_nonneg : ∀ k y, 0 ≤ f k y) {ℓ m : ι} (hℓm : ℓ ≠ m) :
    (parallelTemperingSwapKernel f ℓ m).IsReversible
      ((Measure.pi fun _ : ι ↦ μ).withDensity
        (fun x ↦ ENNReal.ofReal (productTargetDensity f x))) := by
  classical
  let μpi : Measure (ι → E) := Measure.pi fun _ : ι ↦ μ
  have hF_meas : Measurable (productTargetDensity f) :=
    Finset.measurable_prod Finset.univ fun k _ ↦ (hf_meas k).comp (measurable_pi_apply k)
  have hα_meas : Measurable fun p : (ι → E) × (ι → E) ↦
      ENNReal.ofReal (parallelTemperingSwapAcceptProb f ℓ m p.1) :=
    (measurable_parallelTemperingSwapAcceptProb hf_meas ℓ m).ennreal_ofReal.comp measurable_fst
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E) (Equiv.swap ℓ m) :
      (ι → E) → (ι → E)) = swapConfig ℓ m := by
    ext x k; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, swapConfig_def]
  have hmp : MeasurePreserving (swapConfig (E := E) ℓ m) μpi μpi := by
    simpa only [heq] using measurePreserving_piCongrLeft (fun _ : ι ↦ μ) (Equiv.swap ℓ m)
  have hemb : MeasurableEmbedding (swapConfig (E := E) ℓ m) :=
    heq ▸ (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E) (Equiv.swap ℓ m)).measurableEmbedding
  rw [parallelTemperingSwapKernel_def]
  refine isReversible_acceptRejectKernel_of_accepted hα_meas fun A B hA hB ↦ ?_
  have heval (S T : Set (ι → E)) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      (∫⁻ x in S, ∫⁻ z in T, ENNReal.ofReal (parallelTemperingSwapAcceptProb f ℓ m x)
          ∂(Kernel.deterministic (swapConfig ℓ m) (measurable_swapConfig ℓ m) x)
          ∂(μpi.withDensity (fun x ↦ ENNReal.ofReal (productTargetDensity f x)))) =
        ∫⁻ x in S ∩ (swapConfig ℓ m ⁻¹' T), ENNReal.ofReal (productTargetDensity f x *
          parallelTemperingSwapAcceptProb f ℓ m x) ∂μpi := by
    have hinner (x : ι → E) :
        (∫⁻ z in T, ENNReal.ofReal (parallelTemperingSwapAcceptProb f ℓ m x)
          ∂(Kernel.deterministic (swapConfig ℓ m) (measurable_swapConfig ℓ m) x)) =
          (swapConfig ℓ m ⁻¹' T).indicator
            (fun y ↦ ENNReal.ofReal (parallelTemperingSwapAcceptProb f ℓ m y)) x := by
      rw [Kernel.deterministic_apply, setLIntegral_dirac' measurable_const hT]
      by_cases hx : swapConfig ℓ m x ∈ T <;> simp [hx]
    simp_rw [hinner]
    have hT' : MeasurableSet (swapConfig (E := E) ℓ m ⁻¹' T) := measurable_swapConfig ℓ m hT
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μpi hF_meas.ennreal_ofReal
        ((measurable_parallelTemperingSwapAcceptProb hf_meas ℓ m).ennreal_ofReal.indicator hT') hS]
    simp only [Pi.mul_apply]
    have hmul : (fun x ↦ ENNReal.ofReal (productTargetDensity f x) *
          (swapConfig ℓ m ⁻¹' T).indicator
            (fun y ↦ ENNReal.ofReal (parallelTemperingSwapAcceptProb f ℓ m y)) x) =
        (swapConfig ℓ m ⁻¹' T).indicator (fun x ↦ ENNReal.ofReal
          (productTargetDensity f x * parallelTemperingSwapAcceptProb f ℓ m x)) := by
      ext x; by_cases hx : x ∈ swapConfig ℓ m ⁻¹' T
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          ← ENNReal.ofReal_mul (show 0 ≤ productTargetDensity f x from
            Finset.prod_nonneg fun k _ ↦ hf_nonneg k (x k))]
      · simp [Set.indicator_of_notMem hx]
    rw [hmul, lintegral_indicator hT', Measure.restrict_restrict hT', Set.inter_comm]
  rw [heval A B hA hB, heval B A hB hA]
  have hpre : swapConfig (E := E) ℓ m ⁻¹' (B ∩ swapConfig ℓ m ⁻¹' A) =
      A ∩ swapConfig ℓ m ⁻¹' B := by ext x; simp [Set.mem_inter_iff, and_comm]
  rw [← hmp.setLIntegral_comp_preimage_emb hemb (fun x ↦ ENNReal.ofReal
    (productTargetDensity f x * parallelTemperingSwapAcceptProb f ℓ m x))
    (B ∩ swapConfig ℓ m ⁻¹' A), hpre]
  exact lintegral_congr fun x ↦
    congrArg ENNReal.ofReal (parallelTempering_swap_flux_balance hf_nonneg hℓm x)

/-- Measure-theoretic invariance of the product target measure under `parallelTemperingSwapKernel`.
-/
theorem parallelTempering_swapKernel_invariant [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] {f : ι → E → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_nonneg : ∀ k y, 0 ≤ f k y) {ℓ m : ι} (hℓm : ℓ ≠ m) :
    (parallelTemperingSwapKernel f ℓ m).Invariant
      ((Measure.pi fun _ : ι ↦ μ).withDensity
        (fun x ↦ ENNReal.ofReal (productTargetDensity f x))) := by
  have hmk := isMarkovKernel_parallelTemperingSwapKernel hf_meas ℓ m
  exact (parallelTempering_swapKernel_detailedBalance μ hf_meas hf_nonneg hℓm).invariant

end ParallelTempering

end AnnealingAndTempering

end Papers.arxiv_2405_16359
