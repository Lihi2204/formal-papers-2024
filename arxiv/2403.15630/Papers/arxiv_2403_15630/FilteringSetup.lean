module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Al-Jarrah, Bamdad Hosseini,
   Amirhossein Taghvaei, "Data-Driven Approximation of Stationary Nonlinear Filters with Optimal
   Transport Maps", arXiv:2403.15630, https://arxiv.org/abs/2403.15630. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.RandomBoundedLipschitz
public import PaperLib.Probability.Filtering.BoltzmannGibbs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.WithDensity

import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Problem Formulation and Truncation Error Bound for Stationary Nonlinear Filtering

Formalization of Section 2 and
Step 1 of Section 3.2 (`\eqref{eq:truncation-bound}`) of Al-Jarrah, Hosseini, and Taghvaei
(`arXiv:2403.15630`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **State and observation spaces**: `StateSpace` ($\mathbb{R}^n$) and `ObsSpace` ($\mathbb{R}^m$).
- **Bayesian filtering operators** (`\eqref{eq:Bayesian}`): `propagateOp` ($\mathcal{A}_t$),
  `conditionOp` and `conditionProbOp` ($\mathcal{B}_t(y)$), `filterStep` and `filterStepProb`
  ($F_t(y)$), multi-step composition `filterOp` ($F_{t,s}$), and windowed operator `windowFilterOp`,
  with single-step recursion (`filterOp_succ`), cocycle composition (`filterOp_comp`), and
  time-invariance (`windowFilterOp_timeInvariant`).
- **HMM trajectory law and Bayesian filtering theorem** (`\eqref{eq:model}`–
  `\eqref{eq:truncated-posterior-F}`): `obsDensityKernel`, `hmmOneStepKernel`, `hmmTrajLaw`,
  `stateProcess`, `obsProcess`, `obsWindow`, `obsHistory`,
  `condDistrib_stateProcess_obsHistory_eq_filterOp`, and
  `condDistrib_truncated_stateProcess_eq_filterOp`.
- **Modelling assumptions and Step 1 truncation bound** (`\label{assump:system_invariant}`,
  `\eqref{eq:metric}`, `\eqref{eq:truncation-bound}`):
  `IsStationaryHMM` (with stationary marginal and shift-invariance consequences), `dualBLDist` /
  `randomDualBLDist`, `IsUniformlyGeometricallyStable`, `truncation_bound`, and
  `exists_window_truncation_bound_lt`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2403_15630

/-! ### 1. Euclidean State and Observation Spaces (`\eqref{eq:model}`) -/

/-- Hidden state space $\mathbb{R}^n$ equipped with the standard Euclidean inner product and
Borel $\sigma$-algebra (`\eqref{eq:model}`). -/
abbrev StateSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Observation space $\mathbb{R}^m$ equipped with the standard Euclidean inner product and
Borel $\sigma$-algebra (`\eqref{eq:model}`). -/
abbrev ObsSpace (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### 2. Propagation, Conditioning, and Recursive Filter Operators (`\eqref{eq:Bayesian}`) -/

section FilteringOperators

variable {E F : Type*} [MeasurableSpace E]

/-- Propagation operator $\mathcal{A}_t(\pi) = \kappa \circ_m \pi$ pushing a prior probability
measure $\pi$ forward through a Markov transition kernel $\kappa$ (`\eqref{eq:Bayesian}`). -/
def propagateOp (κ : Kernel E E) [IsMarkovKernel κ] (π : ProbabilityMeasure E) :
    ProbabilityMeasure E :=
  (κ ∘ₘ (π : Measure E)).toProbabilityMeasure

/-- Definitional unfolding of `propagateOp`. -/
lemma propagateOp_def (κ : Kernel E E) [IsMarkovKernel κ] (π : ProbabilityMeasure E) :
    propagateOp κ π = (κ ∘ₘ (π : Measure E)).toProbabilityMeasure :=
  rfl

/-- Underlying measure coercion of `propagateOp κ π`. -/
@[simp, grind =]
lemma coe_propagateOp (κ : Kernel E E) [IsMarkovKernel κ] (π : ProbabilityMeasure E) :
    ((propagateOp κ π : ProbabilityMeasure E) : Measure E) = κ ∘ₘ (π : Measure E) :=
  Measure.coe_toProbabilityMeasure _

/-- Setwise evaluation of `propagateOp κ π` on a measurable set `s`. -/
lemma propagateOp_apply (κ : Kernel E E) [IsMarkovKernel κ] (π : ProbabilityMeasure E)
    {s : Set E} (hs : MeasurableSet s) :
    ((propagateOp κ π : ProbabilityMeasure E) : Measure E) s =
      ∫⁻ x, κ x s ∂(π : Measure E) := by
  rw [coe_propagateOp, Measure.bind_apply hs (Kernel.aemeasurable κ)]

/-- Integral representation of `propagateOp`:
$\int_E \varphi(x')\,(\mathcal{A}_t \pi)(\mathrm{d}x') =
\int_E \int_E \varphi(x')\,\kappa(x, \mathrm{d}x')\,\pi(\mathrm{d}x)$. -/
theorem integral_propagateOp (κ : Kernel E E) [IsMarkovKernel κ] (π : ProbabilityMeasure E)
    {φ : E → ℝ} (hφ : Integrable φ (κ ∘ₘ (π : Measure E))) :
    ∫ x', φ x' ∂(propagateOp κ π : Measure E) =
      ∫ x, ∫ x', φ x' ∂(κ x) ∂(π : Measure E) := by
  rw [coe_propagateOp]
  exact measureEval_bind hφ

/-- Setwise evaluation of `propagateOp` when `κ` has transition density `a : E → E → ℝ` with
respect to a reference measure `μ_ref` (`\eqref{eq:Bayesian}`). -/
theorem propagateOp_apply_withDensity {μ_ref : Measure E} {κ : Kernel E E} [IsMarkovKernel κ]
    {a : E → E → ℝ}
    (hκ : ∀ x, κ x = μ_ref.withDensity (fun x' ↦ ENNReal.ofReal (a x x')))
    (π : ProbabilityMeasure E) {s : Set E} (hs : MeasurableSet s) :
    ((propagateOp κ π : ProbabilityMeasure E) : Measure E) s =
      ∫⁻ x, ∫⁻ x' in s, ENNReal.ofReal (a x x') ∂μ_ref ∂(π : Measure E) := by
  rw [propagateOp_apply κ π hs]
  refine lintegral_congr fun x ↦ ?_
  rw [hκ x, withDensity_apply _ hs]

/-- Density representation of `propagateOp`: when both `κ` and `π` admit densities `a(x' | x)`
and `p(x)` with respect to a $\sigma$-finite reference measure `μ_ref`, `propagateOp κ π` admits
the Chapman–Kolmogorov density $x' \mapsto \int a(x' \mid x) p(x)\,\mu_{\mathrm{ref}}(\mathrm{d}x)$
(`\eqref{eq:Bayesian}`). -/
theorem propagateOp_density_formula {μ_ref : Measure E} [SigmaFinite μ_ref]
    {κ : Kernel E E} [IsMarkovKernel κ] {a : E → E → ℝ} {p : E → ℝ}
    (ha_meas : Measurable (Function.uncurry a)) (ha_nonneg : ∀ x x', 0 ≤ a x x')
    (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hκ : ∀ x, κ x = μ_ref.withDensity (fun x' ↦ ENNReal.ofReal (a x x')))
    {π : ProbabilityMeasure E}
    (hπ : (π : Measure E) = μ_ref.withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    ((propagateOp κ π : ProbabilityMeasure E) : Measure E) =
      μ_ref.withDensity (fun x' ↦ ∫⁻ x, ENNReal.ofReal (a x x' * p x) ∂μ_ref) := by
  ext s hs
  rw [propagateOp_apply_withDensity hκ π hs, withDensity_apply _ hs, hπ]
  have hinner : Measurable (fun x ↦ ∫⁻ x' in s, ENNReal.ofReal (a x x') ∂μ_ref) := by
    have hk := Measurable.setLIntegral_kernel_prod_right
      (f := fun x x' ↦ ENNReal.ofReal (a x x')) (κ := Kernel.const E μ_ref)
      ha_meas.ennreal_ofReal hs
    simpa [Kernel.const_apply] using hk
  rw [lintegral_withDensity_eq_lintegral_mul _ hp_meas.ennreal_ofReal hinner]
  have hmul : ∀ x,
      (ENNReal.ofReal (p x) * ∫⁻ x' in s, ENNReal.ofReal (a x x') ∂μ_ref) =
        ∫⁻ x' in s, ENNReal.ofReal (a x x') * ENNReal.ofReal (p x) ∂μ_ref := fun x ↦ by
    rw [mul_comm, ← lintegral_mul_const (f := fun x' ↦ ENNReal.ofReal (a x x')) _
      ((ha_meas.comp measurable_prodMk_left).ennreal_ofReal)]
  simp_rw [Pi.mul_apply, hmul]
  have hswap := lintegral_lintegral_swap (μ := μ_ref) (ν := μ_ref.restrict s)
    (f := fun x x' ↦ ENNReal.ofReal (a x x') * ENNReal.ofReal (p x))
    (((ha_meas.ennreal_ofReal).mul (hp_meas.ennreal_ofReal.comp measurable_fst)).aemeasurable)
  rw [hswap]
  refine setLIntegral_congr_fun hs fun x' _ ↦ ?_
  refine lintegral_congr fun x ↦ ?_
  rw [← abs_of_nonneg (ha_nonneg x x'), ← ENNReal.ofReal_mul' (hp_nonneg x),
    abs_of_nonneg (ha_nonneg x x')]

/-- Conditioning operator $\mathcal{B}_t(y)(\pi)$ implementing Bayes' rule via the
Boltzmann–Gibbs transformation with potential $x \mapsto h(y, x)$ (`\eqref{eq:Bayesian}`). -/
def conditionOp (h : F → E → ℝ) (y : F) (π : ProbabilityMeasure E) : Measure E :=
  boltzmannGibbs (h y) (π : Measure E)

/-- Definitional unfolding of `conditionOp`. -/
lemma conditionOp_def (h : F → E → ℝ) (y : F) (π : ProbabilityMeasure E) :
    conditionOp h y π = boltzmannGibbs (h y) (π : Measure E) :=
  rfl

/-- When `h y` is nonnegative, `π`-integrable, and has strictly positive marginal likelihood
$\int h(y \mid x)\,\pi(\mathrm{d}x) > 0$, `conditionOp h y π` is a probability measure. -/
theorem isProbabilityMeasure_conditionOp {h : F → E → ℝ} {y : F} {π : ProbabilityMeasure E}
    (hh_nonneg : ∀ x, 0 ≤ h y x) (hh_int : Integrable (h y) (π : Measure E))
    (hpos : 0 < ∫ x, h y x ∂(π : Measure E)) :
    IsProbabilityMeasure (conditionOp h y π) :=
  isProbabilityMeasure_boltzmannGibbs hh_nonneg hh_int hpos

/-- Integral representation of `conditionOp` (`\eqref{eq:Bayesian}`):
$\int \varphi(x)\,(\mathcal{B}_t(y)\pi)(\mathrm{d}x) =
(\int h(y \mid x)\varphi(x)\,\pi(\mathrm{d}x)) / (\int h(y \mid x)\,\pi(\mathrm{d}x))$. -/
theorem integral_conditionOp {h : F → E → ℝ} {y : F} {π : ProbabilityMeasure E}
    (hh_meas : Measurable (h y)) (hh_nonneg : ∀ x, 0 ≤ h y x)
    (hpos : 0 < ∫ x, h y x ∂(π : Measure E)) (φ : E → ℝ) :
    ∫ x, φ x ∂(conditionOp h y π) =
      (∫ x, h y x * φ x ∂(π : Measure E)) / ∫ x, h y x ∂(π : Measure E) :=
  measureEval_boltzmannGibbs hh_meas hh_nonneg hpos φ

/-- Setwise evaluation of `conditionOp` on a measurable set `A`. -/
theorem conditionOp_measureReal_apply {h : F → E → ℝ} {y : F} {π : ProbabilityMeasure E}
    (hh_nonneg : ∀ x, 0 ≤ h y x) (hh_int : Integrable (h y) (π : Measure E))
    (hpos : 0 < ∫ x, h y x ∂(π : Measure E)) {A : Set E} (hA : MeasurableSet A) :
    (conditionOp h y π).real A =
      (∫ x in A, h y x ∂(π : Measure E)) / ∫ x, h y x ∂(π : Measure E) :=
  boltzmannGibbs_measureReal_apply hh_nonneg hh_int hpos hA

/-- Probability-measure-valued conditioning operator $\mathcal{B}_t(y)(\pi) : \mathcal{P}(E)$,
returning `conditionOp h y π` whenever it is a probability measure and falling back to `π` on the
zero-likelihood totalized locus. -/
def conditionProbOp (h : F → E → ℝ) (y : F) (π : ProbabilityMeasure E) : ProbabilityMeasure E := by
  classical
  exact if hprob : IsProbabilityMeasure (conditionOp h y π) then
    @Measure.toProbabilityMeasure E _ (conditionOp h y π) hprob
  else
    π

/-- Coercion of `conditionProbOp h y π` to `Measure E` coincides with `conditionOp h y π`
whenever the marginal likelihood $\int h(y \mid x)\,\pi(\mathrm{d}x)$ is positive. -/
theorem coe_conditionProbOp {h : F → E → ℝ} {y : F} {π : ProbabilityMeasure E}
    (hh_nonneg : ∀ x, 0 ≤ h y x) (hh_int : Integrable (h y) (π : Measure E))
    (hpos : 0 < ∫ x, h y x ∂(π : Measure E)) :
    ((conditionProbOp h y π : ProbabilityMeasure E) : Measure E) = conditionOp h y π := by
  classical
  have hprob : IsProbabilityMeasure (conditionOp h y π) :=
    isProbabilityMeasure_conditionOp hh_nonneg hh_int hpos
  rw [conditionProbOp, dite_eq_left hprob]
  rfl

/-- Single-step Bayesian filter update $F_t(y)(\pi) := (\mathcal{B}_t(y) \circ \mathcal{A}_t)(\pi)$
returning a measure on $E$ (`\eqref{eq:Bayesian}`). -/
def filterStep (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (t : ℕ) (y : F) (π : ProbabilityMeasure E) : Measure E :=
  conditionOp (h t) y (propagateOp (a t) π)

/-- Definitional unfolding of `filterStep`. -/
lemma filterStep_def (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (t : ℕ) (y : F) (π : ProbabilityMeasure E) :
    filterStep a h t y π = conditionOp (h t) y (propagateOp (a t) π) :=
  rfl

/-- Single-step Bayesian filter update $F_t(y)(\pi) : \mathcal{P}(E)$ returning a probability
measure on $E$. -/
def filterStepProb (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (t : ℕ) (y : F) (π : ProbabilityMeasure E) : ProbabilityMeasure E :=
  conditionProbOp (h t) y (propagateOp (a t) π)

/-- Coercion of `filterStepProb` coincides with `filterStep` when the predictive marginal
likelihood is positive. -/
theorem coe_filterStepProb (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} {t : ℕ} {y : F} {π : ProbabilityMeasure E}
    (hh_nonneg : ∀ x', 0 ≤ h t y x')
    (hh_int : Integrable (h t y) (propagateOp (a t) π : Measure E))
    (hpos : 0 < ∫ x', h t y x' ∂(propagateOp (a t) π : Measure E)) :
    ((filterStepProb a h t y π : ProbabilityMeasure E) : Measure E) = filterStep a h t y π :=
  coe_conditionProbOp hh_nonneg hh_int hpos

/-- Integral representation of the single-step filter update $F_t(y)(\pi)$. -/
theorem integral_filterStep (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} {t : ℕ} {y : F} {π : ProbabilityMeasure E}
    (hh_meas : Measurable (h t y)) (hh_nonneg : ∀ x', 0 ≤ h t y x')
    (hpos : 0 < ∫ x', h t y x' ∂(propagateOp (a t) π : Measure E)) (φ : E → ℝ) :
    ∫ x', φ x' ∂(filterStep a h t y π) =
      (∫ x', h t y x' * φ x' ∂(propagateOp (a t) π : Measure E)) /
        ∫ x', h t y x' ∂(propagateOp (a t) π : Measure E) :=
  integral_conditionOp hh_meas hh_nonneg hpos φ

/-- Multi-step recursive filter operator $F_{t,s}(y_t, \ldots, y_{s+1})(\pi) =
(F_t(y_t) \circ F_{t-1}(y_{t-1}) \circ \cdots \circ F_{s+1}(y_{s+1}))(\pi)$ for $s \le t$,
and $\pi$ when $t \le s$. -/
def filterOp (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ) :
    ℕ → ℕ → (ℕ → F) → ProbabilityMeasure E → ProbabilityMeasure E
  | 0, _, _, π => π
  | t + 1, s, ys, π =>
      if s ≤ t then
        filterStepProb a h (t + 1) (ys (t + 1)) (filterOp a h t s ys π)
      else
        π

/-- For $t \le s$, `filterOp a h t s ys π` reduces to the identity $\pi$. -/
lemma filterOp_of_le (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    {t s : ℕ} (hts : t ≤ s) (ys : ℕ → F) (π : ProbabilityMeasure E) :
    filterOp a h t s ys π = π := by
  cases t with
  | zero => rfl
  | succ k =>
      have hnot : ¬ (s ≤ k) := by omega
      simp [filterOp, hnot]

/-- Diagonal identity $F_{s,s}(y)(\pi) = \pi$. -/
@[simp]
lemma filterOp_self (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    (s : ℕ) (ys : ℕ → F) (π : ProbabilityMeasure E) :
    filterOp a h s s ys π = π :=
  filterOp_of_le a h le_rfl ys π

/-- Single-step recursion for `filterOp`: for $s \le t$,
$F_{t+1,s}(y)(\pi) = F_{t+1}(y_{t+1})(F_{t,s}(y)(\pi))$. -/
@[simp]
lemma filterOp_succ (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    {t s : ℕ} (hst : s ≤ t) (ys : ℕ → F) (π : ProbabilityMeasure E) :
    filterOp a h (t + 1) s ys π =
      filterStepProb a h (t + 1) (ys (t + 1)) (filterOp a h t s ys π) := by
  simp [filterOp, hst]

/-- Cocycle composition property of `filterOp`: for $s \le r \le t$,
$F_{t,r}(y)(F_{r,s}(y)(\pi)) = F_{t,s}(y)(\pi)$. -/
theorem filterOp_comp (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    {t r s : ℕ} (hsr : s ≤ r) (hrt : r ≤ t) (ys : ℕ → F) (π : ProbabilityMeasure E) :
    filterOp a h t r ys (filterOp a h r s ys π) = filterOp a h t s ys π := by
  induction t with
  | zero =>
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hrt
      subst hr0
      simp
  | succ k ih =>
      rcases Nat.of_le_succ hrt with hrk | rfl
      · have hsk : s ≤ k := le_trans hsr hrk
        rw [filterOp_succ a h hrk, ih hrk, filterOp_succ a h hsk]
      · simp

/-- Fixed-width observation window $(y_{s+1}, \ldots, y_{s+w}) \in F^w$ starting after time `s`. -/
def obsWindow (s w : ℕ) (ys : ℕ → F) : Fin w → F :=
  fun i ↦ ys (s + i.1 + 1)

/-- Windowed observation history $Y_{t,s} = (Y_{s+1}, \ldots, Y_t) \in F^{t - s}$ over the
index window $\{s+1, \ldots, t\}$. -/
def obsHistory (t s : ℕ) (ys : ℕ → F) : Fin (t - s) → F :=
  obsWindow s (t - s) ys

/-- Windowed filter operator applying $w$ filter steps $(F_w(y_w) \circ \cdots \circ F_1(y_1))(\pi)$
to a finite observation tuple `ys : Fin w → F`. -/
def windowFilterOp (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ) :
    (w : ℕ) → (Fin w → F) → ProbabilityMeasure E → ProbabilityMeasure E
  | 0, _, π => π
  | w + 1, ys, π =>
      filterStepProb a h (w + 1) (ys (Fin.last w))
        (windowFilterOp a h w (fun i ↦ ys i.castSucc) π)

/-- Zero-window base case `windowFilterOp a h 0 ys π = π`. -/
@[simp]
lemma windowFilterOp_zero (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    (ys : Fin 0 → F) (π : ProbabilityMeasure E) :
    windowFilterOp a h 0 ys π = π :=
  rfl

/-- Inductive step of `windowFilterOp`. -/
@[simp]
lemma windowFilterOp_succ (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    (w : ℕ) (ys : Fin (w + 1) → F) (π : ProbabilityMeasure E) :
    windowFilterOp a h (w + 1) ys π =
      filterStepProb a h (w + 1) (ys (Fin.last w))
        (windowFilterOp a h w (fun i ↦ ys i.castSucc) π) :=
  rfl

/-- Time-invariance reduction to `windowFilterOp`: when $a_t = a_1$ and $h_t = h_1$ for all
$t \ge 1$, applying `filterOp` over $[s+1, s+w]$ agrees with `windowFilterOp` on
`obsWindow s w ys` (`\eqref{eq:system_invariant}`). -/
theorem filterOp_eq_windowFilterOp_of_timeInvariant
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    (ha : ∀ t ≥ 1, a t = a 1) (hh : ∀ t ≥ 1, h t = h 1)
    (s w : ℕ) (ys : ℕ → F) (π : ProbabilityMeasure E) :
    filterOp a h (s + w) s ys π = windowFilterOp a h w (obsWindow s w ys) π := by
  induction w with
  | zero => simp
  | succ k ih =>
      have hsk : s ≤ s + k := Nat.le_add_right s k
      have hstep_eq : filterStepProb a h (s + k + 1) = filterStepProb a h (k + 1) := by
        have ha_eq : a (s + k + 1) = a (k + 1) :=
          (ha (s + k + 1) (by omega)).trans (ha (k + 1) (by omega)).symm
        have hh_eq : h (s + k + 1) = h (k + 1) :=
          (hh (s + k + 1) (by omega)).trans (hh (k + 1) (by omega)).symm
        ext y π' A hA
        simp only [filterStepProb, propagateOp, ha_eq, hh_eq]
      have hhist_prefix :
          (fun i : Fin k ↦ obsWindow s (k + 1) ys i.castSucc) = obsWindow s k ys := rfl
      have hhist_last : obsWindow s (k + 1) ys (Fin.last k) = ys (s + k + 1) := by
        simp [obsWindow, add_assoc]
      rw [show s + (k + 1) = (s + k) + 1 by omega, filterOp_succ a h hsk, ih,
        windowFilterOp_succ, hhist_prefix, hhist_last, hstep_eq]

/-- Time-invariance identity $F_{t,s}(y) = F_{t-s,0}(y_{s + \cdot})$ for all $s \le t$ when
$a_t = a_1$ and $h_t = h_1$ for all $t \ge 1$ (`\eqref{eq:system_invariant}`). -/
theorem windowFilterOp_timeInvariant
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)] (h : ℕ → F → E → ℝ)
    (ha : ∀ t ≥ 1, a t = a 1) (hh : ∀ t ≥ 1, h t = h 1)
    {t s : ℕ} (hst : s ≤ t) (ys : ℕ → F) (π : ProbabilityMeasure E) :
    filterOp a h t s ys π = filterOp a h (t - s) 0 (fun k ↦ ys (s + k)) π := by
  have hts : s + (t - s) = t := Nat.add_sub_of_le hst
  have h1 := filterOp_eq_windowFilterOp_of_timeInvariant a h ha hh s (t - s) ys π
  have h2 := filterOp_eq_windowFilterOp_of_timeInvariant a h ha hh 0 (t - s)
    (fun k ↦ ys (s + k)) π
  have hhist : obsWindow s (t - s) ys = obsWindow 0 (t - s) (fun k ↦ ys (s + k)) := by
    ext i
    simp [obsWindow, add_assoc]
  rw [hts] at h1
  rw [zero_add] at h2
  rw [h1, h2, hhist]

end FilteringOperators

/-! ### 3. Discrete-Time HMM Trajectory Law and Bayesian Filtering Theorem
(`\eqref{eq:model}`–`\eqref{eq:truncated-posterior-F}`) -/

section HMMTrajectory

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Observation Markov kernel $x \mapsto h(y \mid x)\,\mu_{\mathrm{ref}}(\mathrm{d}y)$ induced
by a nonnegative likelihood density $h : F \to E \to \mathbb{R}$ with respect to a
$\sigma$-finite reference measure $\mu_{\mathrm{ref}}$ (`\eqref{eq:model-obs}`). -/
def obsDensityKernel (h : F → E → ℝ) (μ_ref : Measure F) [SigmaFinite μ_ref] : Kernel E F :=
  (Kernel.const E μ_ref).withDensity (fun x y ↦ ENNReal.ofReal (h y x))

/-- Pointwise evaluation of `obsDensityKernel h μ_ref` when `h` is jointly measurable. -/
theorem obsDensityKernel_apply {h : F → E → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (μ_ref : Measure F) [SigmaFinite μ_ref] (x : E) :
    obsDensityKernel h μ_ref x = μ_ref.withDensity (fun y ↦ ENNReal.ofReal (h y x)) := by
  have hmeas' : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (h y x)) :=
    (hh_meas.comp measurable_swap).ennreal_ofReal
  rw [obsDensityKernel, Kernel.withDensity_apply _ hmeas', Kernel.const_apply]

/-- If $h(y \mid x) \ge 0$ is jointly measurable and
$\int h(y \mid x)\,\mu_{\mathrm{ref}}(\mathrm{d}y) = 1$ for every $x \in E$, then
`obsDensityKernel h μ_ref` is a Markov kernel. -/
theorem isMarkovKernel_obsDensityKernel {h : F → E → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh_nonneg : ∀ y x, 0 ≤ h y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ x, ∫ y, h y x ∂μ_ref = 1) :
    IsMarkovKernel (obsDensityKernel h μ_ref) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hint_x : Integrable (fun y ↦ h y x) μ_ref :=
    integrable_of_integral_eq_one (hh_int x)
  rw [obsDensityKernel_apply hh_meas μ_ref x, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun y ↦ hh_nonneg y x),
    hh_int x, ENNReal.ofReal_one]

/-- One-step state-observation transition kernel on $E \times F$ at step $t \to t + 1$:
from $(x_t, y_t)$, draw $X_{t+1} \sim a_{t+1}(\cdot \mid x_t)$ and then
$Y_{t+1} \sim b_{t+1}(\cdot \mid X_{t+1})$ (`\eqref{eq:model}`). -/
def hmmOneStepKernel (a : ℕ → Kernel E E) (b : ℕ → Kernel E F) (t : ℕ) :
    Kernel (E × F) (E × F) :=
  ((a (t + 1)).comap Prod.fst measurable_fst) ⊗ₖ ((b (t + 1)).comap Prod.snd measurable_snd)

/-- Product-set evaluation of `hmmOneStepKernel`. -/
theorem hmmOneStepKernel_apply_prod (a : ℕ → Kernel E E) [∀ t, IsSFiniteKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsSFiniteKernel (b t)] (t : ℕ) (z : E × F)
    {A : Set E} (hA : MeasurableSet A) {B : Set F} (hB : MeasurableSet B) :
    hmmOneStepKernel a b t z (A ×ˢ B) = ∫⁻ x' in A, b (t + 1) x' B ∂(a (t + 1) z.1) := by
  rw [hmmOneStepKernel, Kernel.compProd_apply_prod hA hB]
  simp [Kernel.comap_apply]

/-- `hmmOneStepKernel a b t` is a Markov kernel whenever `a (t + 1)` and `b (t + 1)` are. -/
instance isMarkovKernel_hmmOneStepKernel (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] (t : ℕ) :
    IsMarkovKernel (hmmOneStepKernel a b t) := by
  rw [hmmOneStepKernel]
  infer_instance

/-- History-lifted Markov kernel for the discrete-time HMM on prefix trajectories
$\Pi_{i \le t} (E \times F)$. -/
def hmmHistoryKernel (a : ℕ → Kernel E E) (b : ℕ → Kernel E F) (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, E × F) (E × F) :=
  (hmmOneStepKernel a b t).comap
    (fun ω : Finset.Iic t → E × F ↦ ω ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

/-- `hmmHistoryKernel a b t` is a Markov kernel. -/
instance isMarkovKernel_hmmHistoryKernel (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] (t : ℕ) :
    IsMarkovKernel (hmmHistoryKernel a b t) := by
  rw [hmmHistoryKernel]
  infer_instance

/-- Joint law of the discrete-time HMM trajectory $((X_t, Y_t))_{t \ge 0}$ on
$\mathbb{N} \to E \times F$ constructed via Ionescu–Tulcea's theorem
(`ProbabilityTheory.Kernel.trajMeasure`), starting from $X_0 \sim \pi_0$ and
$Y_0 \sim \delta_{y_0}$ (`\eqref{eq:model}`). -/
def hmmTrajLaw (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] :
    Measure (ℕ → E × F) :=
  Kernel.trajMeasure ((π₀ : Measure E).prod (Measure.dirac y₀)) (hmmHistoryKernel a b)

/-- `hmmTrajLaw` is a probability measure on $\mathbb{N} \to E \times F$. -/
instance isProbabilityMeasure_hmmTrajLaw (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] :
    IsProbabilityMeasure (hmmTrajLaw π₀ y₀ a b) := by
  rw [hmmTrajLaw]
  infer_instance

/-- Hidden state coordinate process $X_t(\omega) = \omega(t)_1$. -/
def stateProcess (ω : ℕ → E × F) (t : ℕ) : E :=
  (ω t).1

/-- Observation coordinate process $Y_t(\omega) = \omega(t)_2$. -/
def obsProcess (ω : ℕ → E × F) (t : ℕ) : F :=
  (ω t).2

@[fun_prop]
lemma measurable_stateProcess (t : ℕ) : Measurable (fun ω : ℕ → E × F ↦ stateProcess ω t) :=
  measurable_fst.comp (measurable_pi_apply t)

@[fun_prop]
lemma measurable_obsProcess (t : ℕ) : Measurable (fun ω : ℕ → E × F ↦ obsProcess ω t) :=
  measurable_snd.comp (measurable_pi_apply t)

@[fun_prop]
lemma measurable_obsWindow (s w : ℕ) :
    Measurable (fun ω : ℕ → E × F ↦ obsWindow s w (obsProcess ω)) :=
  Measurable.of_eval fun i ↦ measurable_obsProcess (s + i.1 + 1)

@[fun_prop]
lemma measurable_obsHistory_process (t s : ℕ) :
    Measurable (fun ω : ℕ → E × F ↦ obsHistory t s (obsProcess ω)) :=
  measurable_obsWindow s (t - s)

/-- Time-0 joint marginal of `hmmTrajLaw π₀ y₀ a b` equals $\pi_0 \otimes \delta_{y_0}$. -/
theorem map_eval_zero_hmmTrajLaw (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] :
    (hmmTrajLaw π₀ y₀ a b).map (fun ω : ℕ → E × F ↦ ω 0) =
      (π₀ : Measure E).prod (Measure.dirac y₀) := by
  let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E × F)
  have h0 : (fun ω : ℕ → E × F ↦ ω 0) = e0 ∘ frestrictLe 0 := rfl
  rw [h0, ← Measure.map_map e0.measurable (measurable_frestrictLe 0),
    hmmTrajLaw, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map e0.measurable e0.symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- Time-0 state marginal of `hmmTrajLaw π₀ y₀ a b` equals $\pi_0$ (`\eqref{eq:model-dyn}`). -/
@[simp]
theorem map_stateProcess_zero (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] :
    (hmmTrajLaw π₀ y₀ a b).map (fun ω : ℕ → E × F ↦ stateProcess ω 0) = (π₀ : Measure E) := by
  have hfst : (fun ω : ℕ → E × F ↦ stateProcess ω 0) =
      Prod.fst ∘ (fun ω : ℕ → E × F ↦ ω 0) := rfl
  rw [hfst, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
    map_eval_zero_hmmTrajLaw, ← Measure.fst, Measure.fst_prod]

/-- One-step state marginal recursion under `hmmTrajLaw`:
$\mathrm{Law}(X_{t+1}) = a_{t+1} \circ_m \mathrm{Law}(X_t)$ (`\eqref{eq:model-dyn}`). -/
theorem map_stateProcess_succ (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] (t : ℕ) :
    (hmmTrajLaw π₀ y₀ a b).map (fun ω ↦ stateProcess ω (t + 1)) =
      a (t + 1) ∘ₘ ((hmmTrajLaw π₀ y₀ a b).map (fun ω ↦ stateProcess ω t)) := by
  let idx : Finset.Iic t := ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  have h1 : (fun ω : ℕ → E × F ↦ stateProcess ω (t + 1)) =
      Prod.fst ∘ Prod.snd ∘ (fun ω ↦ (frestrictLe t ω, ω (t + 1))) := rfl
  have h2 : (fun ω : ℕ → E × F ↦ stateProcess ω t) =
      (fun z : Finset.Iic t → E × F ↦ (z idx).1) ∘ frestrictLe t := rfl
  have h3 : (hmmHistoryKernel a b t).map Prod.fst =
      (a (t + 1)).comap (fun z : Finset.Iic t → E × F ↦ (z idx).1)
        (measurable_fst.comp (measurable_pi_apply idx)) := by
    ext z s hs
    rw [Kernel.map_apply' _ measurable_fst _ hs, Kernel.comap_apply, hmmHistoryKernel,
      Kernel.comap_apply, hmmOneStepKernel, Kernel.compProd_preimage_fst hs, Kernel.comap_apply]
  have hmap : (fun z ↦ Measure.map Prod.fst ((hmmHistoryKernel a b t) z)) =
      ⇑((hmmHistoryKernel a b t).map Prod.fst) := by
    ext z s hs
    rw [Measure.map_apply measurable_fst hs, Kernel.map_apply' _ measurable_fst z hs]
  have hmap_idx :
      Measure.map (fun z : Finset.Iic t → E × F ↦ (z idx).1)
        (Measure.map (frestrictLe t) (hmmTrajLaw π₀ y₀ a b)) =
      Measure.map (fun ω ↦ stateProcess ω t) (hmmTrajLaw π₀ y₀ a b) := by
    ext s hs
    have hm_idx : Measurable (fun z : Finset.Iic t → E × F ↦ (z idx).1) := by fun_prop
    rw [Measure.map_apply hm_idx hs, Measure.map_apply (measurable_frestrictLe t) (hm_idx hs),
      Measure.map_apply (measurable_stateProcess t) hs]
    rfl
  rw [h1, ← Measure.map_map measurable_fst (measurable_snd.comp (by fun_prop)),
    ← Measure.map_map measurable_snd (by fun_prop),
    hmmTrajLaw, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    ← Measure.snd, Measure.snd_compProd,
    Measure.map_bind (Kernel.aemeasurable _) measurable_fst.aemeasurable,
    hmap, h3, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, ← hmmTrajLaw, hmap_idx]

section BayesianFilteringProof

private noncomputable def likMass (G : F → E → ℝ) (y : F) (π : ProbabilityMeasure E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (G y x) ∂(π : Measure E)

private lemma measurable_likMass {G : F → E → ℝ} (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p : F × ProbabilityMeasure E ↦ likMass G p.1 p.2) := by
  have hm : Measurable (fun q : (F × ProbabilityMeasure E) × E ↦ ENNReal.ofReal (G q.1.1 q.2)) :=
    (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hk := Measurable.lintegral_kernel_prod_right
    (f := fun (p : F × ProbabilityMeasure E) (x : E) ↦ ENNReal.ofReal (G p.1 x))
    (κ := (TauCeti.Probability.samplingKernel E).comap Prod.snd measurable_snd) hm
  convert hk using 1
  ext ⟨y, π⟩
  simp [likMass, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]

private lemma measurable_setLikMass {G : F → E → ℝ} (hG : Measurable (Function.uncurry G))
    {s : Set E} (hs : MeasurableSet s) :
    Measurable (fun p : F × ProbabilityMeasure E ↦
      ∫⁻ x in s, ENNReal.ofReal (G p.1 x) ∂(p.2 : Measure E)) := by
  have h_eq : (fun p : F × ProbabilityMeasure E ↦
      ∫⁻ x in s, ENNReal.ofReal (G p.1 x) ∂(p.2 : Measure E)) =
      fun p ↦ ∫⁻ x, (univ ×ˢ s).indicator
        (fun q : (F × ProbabilityMeasure E) × E ↦ ENNReal.ofReal (G q.1.1 q.2)) (p, x)
          ∂(p.2 : Measure E) := by
    ext p
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h_eq]
  have hm : Measurable ((univ ×ˢ s).indicator
      (fun q : (F × ProbabilityMeasure E) × E ↦ ENNReal.ofReal (G q.1.1 q.2))) :=
    (hG.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).ennreal_ofReal.indicator (MeasurableSet.univ.prod hs)
  have hk := Measurable.lintegral_kernel_prod_right
    (f := fun (p : F × ProbabilityMeasure E) (x : E) ↦ (univ ×ˢ s).indicator
      (fun q : (F × ProbabilityMeasure E) × E ↦ ENNReal.ofReal (G q.1.1 q.2)) (p, x))
    (κ := (TauCeti.Probability.samplingKernel E).comap Prod.snd measurable_snd) hm
  convert hk using 1
  ext ⟨y, π⟩
  simp [Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]

private lemma isProbabilityMeasure_conditionOp_iff_likMass {G : F → E → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hG_nonneg : ∀ y x, 0 ≤ G y x)
    (y : F) (π : ProbabilityMeasure E) :
    IsProbabilityMeasure (conditionOp G y π) ↔ 0 < likMass G y π ∧ likMass G y π < ⊤ := by
  have hGy_meas : Measurable (G y) := hG_meas.comp measurable_prodMk_left
  constructor
  · intro hprob
    by_cases hpos : 0 < ∫ x, G y x ∂(π : Measure E)
    · have hint : Integrable (G y) (π : Measure E) := by
        by_contra hnot
        rw [integral_undef hnot] at hpos
        exact lt_irrefl 0 hpos
      have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hG_nonneg y))
      refine ⟨?_, ?_⟩
      · rw [likMass, ← heq]
        exact ENNReal.ofReal_pos.mpr hpos
      · rw [likMass, ← heq]
        exact ENNReal.ofReal_lt_top
    · exfalso
      have hzero : conditionOp G y π = 0 := boltzmannGibbs_of_nonpos (not_lt.mp hpos)
      have huniv : conditionOp G y π Set.univ = 1 := hprob.measure_univ
      rw [hzero, FunLike.coe_zero, Pi.zero_apply] at huniv
      exact zero_ne_one huniv
  · rintro ⟨h0, htop⟩
    have hint : Integrable (G y) (π : Measure E) := by
      refine ⟨hGy_meas.aestronglyMeasurable, ?_⟩
      have hnorm : (fun x ↦ (‖G y x‖ₑ : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (G y x) := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG_nonneg y x)]
      rw [HasFiniteIntegral, hnorm]
      exact htop
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hG_nonneg y))
    have hpos : 0 < ∫ x, G y x ∂(π : Measure E) := by
      rw [← ENNReal.ofReal_pos, heq]
      exact h0
    exact isProbabilityMeasure_conditionOp (hG_nonneg y) hint hpos

private lemma conditionProbOp_apply_of_likMass {G : F → E → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hG_nonneg : ∀ y x, 0 ≤ G y x)
    (y : F) (π : ProbabilityMeasure E) {s : Set E} (hs : MeasurableSet s) :
    ((conditionProbOp G y π : ProbabilityMeasure E) : Measure E) s =
      if 0 < likMass G y π ∧ likMass G y π < ⊤ then
        (likMass G y π)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (G y x) ∂(π : Measure E)
      else
        (π : Measure E) s := by
  classical
  have hiff := isProbabilityMeasure_conditionOp_iff_likMass hG_meas hG_nonneg y π
  by_cases hok : 0 < likMass G y π ∧ likMass G y π < ⊤
  · have hprob : IsProbabilityMeasure (conditionOp G y π) := hiff.mpr hok
    have hGy_meas : Measurable (G y) := hG_meas.comp measurable_prodMk_left
    have hint : Integrable (G y) (π : Measure E) := by
      refine ⟨hGy_meas.aestronglyMeasurable, ?_⟩
      have hnorm : (fun x ↦ (‖G y x‖ₑ : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (G y x) := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG_nonneg y x)]
      rw [HasFiniteIntegral, hnorm]
      exact hok.2
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hG_nonneg y))
    have hpos : 0 < ∫ x, G y x ∂(π : Measure E) := by
      rw [← ENNReal.ofReal_pos, heq]
      exact hok.1
    simp only [hok, and_self, ↓reduceIte, conditionProbOp, hprob, ↓reduceDIte]
    change conditionOp G y π s = _
    rw [conditionOp_def, boltzmannGibbs_of_pos hpos, smul_apply, withDensity_apply _ hs,
      smul_eq_mul, measureEval_apply, heq, likMass]
  · have hnprob : ¬ IsProbabilityMeasure (conditionOp G y π) := fun hp ↦ hok (hiff.mp hp)
    simp only [hok, ↓reduceIte, conditionProbOp, hnprob, ↓reduceDIte]

private lemma measurable_conditionProbOp {G : F → E → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hG_nonneg : ∀ y x, 0 ≤ G y x) :
    Measurable (fun p : F × ProbabilityMeasure E ↦ conditionProbOp G p.1 p.2) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_eq : (fun p : F × ProbabilityMeasure E ↦
      ((conditionProbOp G p.1 p.2 : ProbabilityMeasure E) : Measure E) s) =
      fun p ↦ if 0 < likMass G p.1 p.2 ∧ likMass G p.1 p.2 < ⊤ then
        (likMass G p.1 p.2)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (G p.1 x) ∂(p.2 : Measure E)
      else
        (p.2 : Measure E) s := by
    ext p
    exact conditionProbOp_apply_of_likMass hG_meas hG_nonneg p.1 p.2 hs
  change Measurable fun p : F × ProbabilityMeasure E ↦
    ((conditionProbOp G p.1 p.2 : ProbabilityMeasure E) : Measure E) s
  rw [h_eq]
  have hm_lik := measurable_likMass hG_meas
  have hm_set := measurable_setLikMass hG_meas hs
  have hm_pred : MeasurableSet {p : F × ProbabilityMeasure E |
      0 < likMass G p.1 p.2 ∧ likMass G p.1 p.2 < ⊤} :=
    (measurableSet_lt measurable_const hm_lik).inter (measurableSet_lt hm_lik measurable_const)
  have hm_base : Measurable (fun p : F × ProbabilityMeasure E ↦ (p.2 : Measure E) s) := by
    have hk := (Kernel.measurable_coe (TauCeti.Probability.samplingKernel E) hs).comp
      (measurable_snd : Measurable (Prod.snd : F × ProbabilityMeasure E → ProbabilityMeasure E))
    convert hk using 1
    ext p
    rw [Function.comp_apply, TauCeti.Probability.samplingKernel_apply]
  exact ((hm_lik.inv.mul hm_set).ite hm_pred hm_base)

private lemma measurable_propagateOp (κ : Kernel E E) [IsMarkovKernel κ] :
    Measurable (propagateOp κ) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_eq : (fun π : ProbabilityMeasure E ↦
      ((propagateOp κ π : ProbabilityMeasure E) : Measure E) s) =
      fun π : ProbabilityMeasure E ↦ ∫⁻ x, κ x s ∂(π : Measure E) := by
    ext π
    exact propagateOp_apply κ π hs
  change Measurable fun π : ProbabilityMeasure E ↦
    ((propagateOp κ π : ProbabilityMeasure E) : Measure E) s
  rw [h_eq]
  have hk := Measurable.lintegral_kernel_prod_right
    (f := fun (_ : ProbabilityMeasure E) (x : E) ↦ κ x s)
    (κ := TauCeti.Probability.samplingKernel E)
    ((Kernel.measurable_coe κ hs).comp
      (measurable_snd : Measurable (Prod.snd : ProbabilityMeasure E × E → E)))
  simpa [TauCeti.Probability.samplingKernel_apply] using hk

/-- Measurability of the recursive windowed filter `ys ↦ (windowFilterOp a h w ys π₀ : Measure E)`
with respect to the Giry $\sigma$-algebra. -/
theorem measurable_windowFilterOp (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x) (π₀ : ProbabilityMeasure E) (w : ℕ) :
    Measurable (fun ys : Fin w → F ↦ (windowFilterOp a h w ys π₀ : Measure E)) := by
  suffices hsub : Measurable (fun ys : Fin w → F ↦ windowFilterOp a h w ys π₀) from
    measurable_subtype_coe.comp hsub
  induction w with
  | zero => exact measurable_const
  | succ k ih =>
      let stepFn : F × ProbabilityMeasure E → ProbabilityMeasure E :=
        fun p ↦ conditionProbOp (h (k + 1)) p.1 (propagateOp (a (k + 1)) p.2)
      have hstep : Measurable stepFn :=
        (measurable_conditionProbOp (hh_meas (k + 1)) (hh_nonneg (k + 1))).comp
          (measurable_fst.prodMk ((measurable_propagateOp (a (k + 1))).comp measurable_snd))
      have harg : Measurable (fun ys : Fin (k + 1) → F ↦
          (ys (Fin.last k), windowFilterOp a h k (fun i ↦ ys i.castSucc) π₀)) :=
        (measurable_pi_apply (Fin.last k)).prodMk
          (ih.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)))
      have hcomp_eq : (fun ys : Fin (k + 1) → F ↦ windowFilterOp a h (k + 1) ys π₀) =
          stepFn ∘ fun ys : Fin (k + 1) → F ↦
            (ys (Fin.last k), windowFilterOp a h k (fun i ↦ ys i.castSucc) π₀) := rfl
      rw [hcomp_eq]
      exact hstep.comp harg

/-- Markov kernel mapping an observation history `ys : Fin w → F` to the recursive Bayesian
filter distribution `windowFilterOp a h w ys π₀`. -/
def filterKernel (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x) (π₀ : ProbabilityMeasure E) (w : ℕ) :
    Kernel (Fin w → F) E where
  toFun ys := (windowFilterOp a h w ys π₀ : Measure E)
  measurable' := measurable_windowFilterOp a hh_meas hh_nonneg π₀ w

@[simp]
lemma filterKernel_apply (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x) (π₀ : ProbabilityMeasure E) (w : ℕ) (ys : Fin w → F) :
    filterKernel a hh_meas hh_nonneg π₀ w ys = (windowFilterOp a h w ys π₀ : Measure E) :=
  rfl

instance isMarkovKernel_filterKernel (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x) (π₀ : ProbabilityMeasure E) (w : ℕ) :
    IsMarkovKernel (filterKernel a hh_meas hh_nonneg π₀ w) :=
  ⟨fun ys ↦ by
    rw [filterKernel_apply]
    exact (windowFilterOp a h w ys π₀).prop⟩

private def prefixProj (t : ℕ) (z : Finset.Iic t → E × F) : (Fin t → F) × E :=
  (fun i : Fin t ↦ (z ⟨i.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).2,
   (z ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1)

private lemma measurable_prefixProj (t : ℕ) : Measurable (prefixProj (E := E) (F := F) t) :=
  (Measurable.of_eval fun _ ↦ measurable_snd.comp (measurable_pi_apply _)).prodMk
    (measurable_fst.comp (measurable_pi_apply _))

private def stepStateObsKernel (a : ℕ → Kernel E E) (b : ℕ → Kernel E F) (t : ℕ) :
    Kernel E (E × F) :=
  (a (t + 1)) ⊗ₖ ((b (t + 1)).comap Prod.snd measurable_snd)

private instance isMarkovKernel_stepStateObsKernel (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] (t : ℕ) :
    IsMarkovKernel (stepStateObsKernel a b t) := by
  rw [stepStateObsKernel]
  infer_instance

private def stepRearrange (t : ℕ) (q : ((Fin t → F) × E) × (E × F)) : (Fin (t + 1) → F) × E :=
  (Fin.snoc q.1.1 q.2.2, q.2.1)

private lemma measurable_stepRearrange (t : ℕ) :
    Measurable (stepRearrange (E := E) (F := F) t) := by
  refine (Measurable.of_eval fun i ↦ ?_).prodMk (measurable_fst.comp measurable_snd)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd.comp measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)

private lemma map_prodMap_id_compProd_comap {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] {f : α → β} (hf : Measurable f)
    (κ : Kernel β γ) [IsSFiniteKernel κ] :
    (μ ⊗ₘ (κ.comap f hf)).map (Prod.map f id) = (μ.map f) ⊗ₘ κ := by
  ext S hS
  rw [Measure.map_apply (hf.prodMap measurable_id) hS,
    Measure.compProd_apply ((hf.prodMap measurable_id) hS),
    Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.comap_apply]
  rfl

/-- Joint law disintegration of `(obsWindow 0 t (obsProcess ·), stateProcess · t)` under
`hmmTrajLaw` (`\eqref{eq:exact-posterior-F}`). -/
theorem map_obsWindow_prod_stateProcess_eq_compProd (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1) (t : ℕ) :
    let b := fun k ↦ obsDensityKernel (h k) μ_ref
    let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
    let P := hmmTrajLaw π₀ y₀ a b
    P.map (fun ω ↦ (obsWindow 0 t (obsProcess ω), stateProcess ω t)) =
      (P.map (fun ω ↦ obsWindow 0 t (obsProcess ω))) ⊗ₘ
        filterKernel a hh_meas hh_nonneg π₀ t := by
  intro b inst_b P
  induction t with
  | zero =>
      have hhist0 : (fun ω : ℕ → E × F ↦ obsWindow 0 0 (obsProcess ω)) = fun _ ↦ Fin.elim0 := by
        ext ω i
        exact Fin.elim0 i
      have hmap0 : P.map (fun ω ↦ obsWindow 0 0 (obsProcess ω)) = Measure.dirac Fin.elim0 := by
        rw [hhist0, Measure.map_const, measure_univ, one_smul]
      have hjoint0 : P.map (fun ω ↦ (obsWindow 0 0 (obsProcess ω), stateProcess ω 0)) =
          (Measure.dirac Fin.elim0).prod (π₀ : Measure E) := by
        let embed0 : E → (Fin 0 → F) × E := fun x ↦ (Fin.elim0, x)
        have hembed0 : Measurable embed0 := measurable_const.prodMk measurable_id
        have hcomp : (fun ω : ℕ → E × F ↦ (obsWindow 0 0 (obsProcess ω), stateProcess ω 0)) =
            embed0 ∘ (fun ω ↦ stateProcess ω 0) := by
          ext ω i
          · exact Fin.elim0 i
          · rfl
        rw [hcomp, ← Measure.map_map hembed0 (measurable_stateProcess 0), map_stateProcess_zero]
        ext s hs
        rw [Measure.map_apply hembed0 hs, Measure.prod_apply hs, lintegral_dirac]
      rw [hjoint0, hmap0]
      ext s hs
      rw [Measure.prod_apply hs, Measure.compProd_apply hs, lintegral_dirac, lintegral_dirac]
      rfl
  | succ k ih =>
      let Φk := filterKernel a hh_meas hh_nonneg π₀ k
      let Φk1 := filterKernel a hh_meas hh_nonneg π₀ (k + 1)
      let νk := P.map (fun ω ↦ obsWindow 0 k (obsProcess ω))
      let Kstep : Kernel ((Fin k → F) × E) (E × F) :=
        (stepStateObsKernel a b k).comap Prod.snd measurable_snd
      have hprefix_eq : prefixProj k ∘ frestrictLe k =
          fun ω : ℕ → E × F ↦ (obsWindow 0 k (obsProcess ω), stateProcess ω k) := by
        ext ω i <;> simp [prefixProj, obsWindow, obsProcess, stateProcess]
      have hhist_ker : hmmHistoryKernel a b k =
          (stepStateObsKernel a b k).comap
            (fun z : Finset.Iic k → E × F ↦ (prefixProj k z).2)
            (measurable_snd.comp (measurable_prefixProj k)) := by
        ext z s hs
        rw [hmmHistoryKernel, Kernel.comap_apply, Kernel.comap_apply, hmmOneStepKernel,
          stepStateObsKernel, Kernel.compProd_apply hs, Kernel.compProd_apply hs]
        rfl
      have hhist_ker' : hmmHistoryKernel a b k =
          Kstep.comap (prefixProj k) (measurable_prefixProj k) := by
        ext z S hS
        rw [hhist_ker, Kernel.comap_apply, Kernel.comap_apply]
        rfl
      have htraj_step :
          P.map (fun ω ↦ ((obsWindow 0 k (obsProcess ω), stateProcess ω k), ω (k + 1))) =
          (νk ⊗ₘ Φk) ⊗ₘ Kstep := by
        have hm1 : (fun ω : ℕ → E × F ↦
              ((obsWindow 0 k (obsProcess ω), stateProcess ω k), ω (k + 1))) =
            Prod.map (prefixProj k) id ∘ fun ω ↦ (frestrictLe k ω, ω (k + 1)) := by
          ext ω i <;> simp [prefixProj, obsWindow, obsProcess, stateProcess]
        rw [hm1, ← Measure.map_map ((measurable_prefixProj k).prodMap measurable_id) (by fun_prop),
          show P = Kernel.trajMeasure ((π₀ : Measure E).prod (Measure.dirac y₀))
            (hmmHistoryKernel a b) from rfl,
          ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, hhist_ker',
          map_prodMap_id_compProd_comap _ (measurable_prefixProj k),
          ← show P = Kernel.trajMeasure ((π₀ : Measure E).prod (Measure.dirac y₀))
            (hmmHistoryKernel a b) from rfl,
          Measure.map_map (measurable_prefixProj k) (measurable_frestrictLe k),
          hprefix_eq, ih]
      have hjoint_eq :
          P.map (fun ω ↦ (obsWindow 0 (k + 1) (obsProcess ω), stateProcess ω (k + 1))) =
          ((νk ⊗ₘ Φk) ⊗ₘ Kstep).map (stepRearrange k) := by
        have hm2 : (fun ω : ℕ → E × F ↦
              (obsWindow 0 (k + 1) (obsProcess ω), stateProcess ω (k + 1))) =
            stepRearrange k ∘ fun ω ↦
              ((obsWindow 0 k (obsProcess ω), stateProcess ω k), ω (k + 1)) := by
          ext ω i
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [stepRearrange, obsWindow, obsProcess]
            · simp [stepRearrange, obsWindow]
          · rfl
        rw [hm2, ← Measure.map_map (measurable_stepRearrange k)
          (((measurable_obsWindow 0 k).prodMk (measurable_stateProcess k)).prodMk
            (measurable_pi_apply (k + 1))), htraj_step]
      have hobs_eq : P.map (fun ω ↦ obsWindow 0 (k + 1) (obsProcess ω)) =
          (((νk ⊗ₘ Φk) ⊗ₘ Kstep).map (stepRearrange k)).fst := by
        have hfst : (fun ω : ℕ → E × F ↦ obsWindow 0 (k + 1) (obsProcess ω)) =
            Prod.fst ∘ fun ω ↦ (obsWindow 0 (k + 1) (obsProcess ω), stateProcess ω (k + 1)) := rfl
        rw [hfst, ← Measure.map_map measurable_fst
          ((measurable_obsWindow 0 (k + 1)).prodMk (measurable_stateProcess (k + 1))),
          hjoint_eq, Measure.fst]
      rw [hjoint_eq, hobs_eq]
      ext S hS
      rw [Measure.map_apply (measurable_stepRearrange k) hS,
        Measure.compProd_apply ((measurable_stepRearrange k) hS),
        Measure.lintegral_compProd
          (Kernel.measurable_kernel_prodMk_left ((measurable_stepRearrange k) hS)),
        Measure.compProd_apply hS, Measure.fst,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_fst,
        lintegral_map (f := fun z : (Fin (k + 1) → F) × E ↦ Φk1 z.1 (Prod.mk z.1 ⁻¹' S))
          ((Kernel.measurable_kernel_prodMk_left hS).comp measurable_fst)
          (measurable_stepRearrange k),
        Measure.lintegral_compProd
          (f := fun q : ((Fin k → F) × E) × E × F ↦
            Φk1 (stepRearrange k q).1 (Prod.mk (stepRearrange k q).1 ⁻¹' S))
          ((Kernel.measurable_kernel_prodMk_left hS).comp
            (measurable_fst.comp (measurable_stepRearrange k))),
        Measure.lintegral_compProd
          (Measurable.lintegral_kernel_prod_right
            (f := fun (p : (Fin k → F) × E) (r : E × F) ↦
              Φk1 (stepRearrange k (p, r)).1 (Prod.mk (stepRearrange k (p, r)).1 ⁻¹' S))
            (κ := Kstep)
            ((Kernel.measurable_kernel_prodMk_left hS).comp
              (measurable_fst.comp (measurable_stepRearrange k))))]
      refine lintegral_congr fun y ↦ ?_
      let Sy : Set (F × E) := {p : F × E | (Fin.snoc y p.1, p.2) ∈ S}
      have hm_snoc1 : Measurable (fun p : F × E ↦ (Fin.snoc y p.1 : Fin (k + 1) → F)) :=
        Measurable.of_eval fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [measurable_fst]
          · simp [measurable_const]
      have hSy : MeasurableSet Sy := (hm_snoc1.prodMk measurable_snd) hS
      let ρ : ProbabilityMeasure E := propagateOp (a (k + 1)) (windowFilterOp a h k y π₀)
      have hρ_eq : (ρ : Measure E) = a (k + 1) ∘ₘ Φk y := rfl
      have hm_snoc2 : Measurable (fun p : E × F ↦ (Fin.snoc y p.2 : Fin (k + 1) → F)) :=
        Measurable.of_eval fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [measurable_snd]
          · simp [measurable_const]
      have hstep_eval : ∀ (g : (Fin (k + 1) → F) × E → ℝ≥0∞), Measurable g →
          ∫⁻ x, ∫⁻ r, g (stepRearrange k ((y, x), r)) ∂(Kstep (y, x)) ∂(Φk y) =
            ∫⁻ y1, ∫⁻ x1, g (Fin.snoc y y1, x1) *
              ENNReal.ofReal (h (k + 1) y1 x1) ∂(ρ : Measure E) ∂μ_ref := fun g hg ↦ by
        have hinner : ∀ x : E,
            ∫⁻ r, g (stepRearrange k ((y, x), r)) ∂(Kstep (y, x)) =
              ∫⁻ x1, ∫⁻ y1, g (Fin.snoc y y1, x1) *
                ENNReal.ofReal (h (k + 1) y1 x1) ∂μ_ref ∂(a (k + 1) x) := fun x ↦ by
          rw [Kernel.comap_apply, stepStateObsKernel]
          change ∫⁻ r : E × F, (g ∘ fun a : E × F ↦ (Fin.snoc y a.2, a.1)) r ∂_ = _
          rw [Kernel.lintegral_compProd _ _ _ (hg.comp (hm_snoc2.prodMk measurable_fst))]
          refine lintegral_congr fun x1 ↦ ?_
          rw [Kernel.comap_apply, obsDensityKernel_apply (hh_meas (k + 1)) μ_ref x1]
          dsimp only [Function.comp_apply]
          rw [lintegral_withDensity_eq_lintegral_mul
              (f := fun y ↦ ENNReal.ofReal (h (k + 1) y x1))
              (g := fun c : F ↦ g (Fin.snoc y c, x1)) _
              ((hh_meas (k + 1)).comp measurable_prodMk_right).ennreal_ofReal
              (hg.comp ((hm_snoc1.prodMk measurable_const).comp
                (measurable_id.prodMk measurable_const)))]
          · refine lintegral_congr fun y1 ↦ ?_
            rw [Pi.mul_apply, mul_comm]
          · exact x1
        simp_rw [hinner]
        have hm_swap : Measurable (fun p : E × F ↦
            g (Fin.snoc y p.2, p.1) * ENNReal.ofReal (h (k + 1) p.2 p.1)) :=
          (hg.comp (hm_snoc2.prodMk measurable_fst)).mul
            ((hh_meas (k + 1)).comp measurable_swap).ennreal_ofReal
        rw [← Measure.lintegral_bind (Kernel.aemeasurable (a (k + 1)))
          (hm_swap.lintegral_prod_right').aemeasurable, ← hρ_eq, ← lintegral_lintegral_swap]
        exact (hm_swap.comp measurable_swap).aemeasurable
      have h_lhs_conv :
          (∫⁻ x, (Kstep (y, x)) (Prod.mk (y, x) ⁻¹' stepRearrange k ⁻¹' S) ∂(Φk y)) =
            ∫⁻ x, ∫⁻ r, (S.indicator (1 : (Fin (k + 1) → F) × E → ℝ≥0∞))
              (stepRearrange k ((y, x), r)) ∂(Kstep (y, x)) ∂(Φk y) := by
        refine lintegral_congr fun x ↦ ?_
        have hpre_meas : MeasurableSet (Prod.mk (y, x) ⁻¹' stepRearrange k ⁻¹' S) :=
          ((measurable_stepRearrange k).comp (measurable_const.prodMk measurable_id)) hS
        rw [← lintegral_indicator_one hpre_meas]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : stepRearrange k ((y, x), r) ∈ S <;> simp [hr]
      rw [h_lhs_conv,
        hstep_eval (S.indicator 1) ((measurable_indicator_const_iff 1).mpr hS),
        hstep_eval (fun z ↦ Φk1 z.1 (Prod.mk z.1 ⁻¹' S))
          ((Kernel.measurable_kernel_prodMk_left hS).comp measurable_fst)]
      have hZ_meas : Measurable (fun y1 : F ↦ likMass (h (k + 1)) y1 ρ) :=
        (measurable_likMass (hh_meas (k + 1))).comp (measurable_id.prodMk measurable_const)
      have hZ_lint : ∫⁻ y1, likMass (h (k + 1)) y1 ρ ∂μ_ref = 1 := by
        simp only [likMass]
        rw [← lintegral_lintegral_swap]
        · have hall1 : ∀ x1 : E, ∫⁻ y1, ENNReal.ofReal (h (k + 1) y1 x1) ∂μ_ref = 1 := fun x1 ↦ by
            have hint1 := integrable_of_integral_eq_one (hh_int (k + 1) x1)
            rw [← ofReal_integral_eq_lintegral_ofReal hint1
              (Eventually.of_forall fun y1 ↦ hh_nonneg (k + 1) y1 x1),
              hh_int (k + 1) x1, ENNReal.ofReal_one]
          simp_rw [hall1]
          simp
        · exact ((hh_meas (k + 1)).comp measurable_swap).ennreal_ofReal.aemeasurable
      have hZ_ae_ne_top : ∀ᵐ y1 ∂μ_ref, likMass (h (k + 1)) y1 ρ ≠ ⊤ :=
        (ae_lt_top hZ_meas (by rw [hZ_lint]; exact ENNReal.one_ne_top)).mono fun _ h ↦ h.ne
      refine lintegral_congr_ae ?_
      filter_upwards [hZ_ae_ne_top] with y1 hy1_top
      have h_lhs_pt : ∫⁻ x1,
          (S.indicator (1 : (Fin (k + 1) → F) × E → ℝ≥0∞)) (Fin.snoc y y1, x1) *
            ENNReal.ofReal (h (k + 1) y1 x1) ∂(ρ : Measure E) =
          ∫⁻ x1 in Prod.mk y1 ⁻¹' Sy, ENNReal.ofReal (h (k + 1) y1 x1) ∂(ρ : Measure E) := by
        rw [← lintegral_indicator (measurable_prodMk_left hSy)]
        refine lintegral_congr fun x1 ↦ ?_
        by_cases hx1 : (Fin.snoc y y1, x1) ∈ S <;> simp [Sy, hx1]
      have h_rhs_pt : ∫⁻ x1,
          Φk1 (Fin.snoc y y1) (Prod.mk (Fin.snoc y y1) ⁻¹' S) *
            ENNReal.ofReal (h (k + 1) y1 x1) ∂(ρ : Measure E) =
          likMass (h (k + 1)) y1 ρ *
            (Φk1 (Fin.snoc y y1)) (Prod.mk (Fin.snoc y y1) ⁻¹' S) := by
        rw [lintegral_const_mul (f := fun x1 ↦ ENNReal.ofReal (h (k + 1) y1 x1)) _
          ((hh_meas (k + 1)).comp measurable_prodMk_left).ennreal_ofReal, likMass, mul_comm]
      rw [h_lhs_pt, h_rhs_pt]
      have hΦ_eval : (Φk1 (Fin.snoc y y1)) (Prod.mk (Fin.snoc y y1) ⁻¹' S) =
          ((conditionProbOp (h (k + 1)) y1 ρ : ProbabilityMeasure E) : Measure E)
            (Prod.mk y1 ⁻¹' Sy) := by
        rw [filterKernel_apply, windowFilterOp_succ, Fin.snoc_last]
        simp only [Fin.snoc_castSucc]
        rfl
      rw [hΦ_eval, conditionProbOp_apply_of_likMass (hh_meas (k + 1)) (hh_nonneg (k + 1)) y1 ρ
        (measurable_prodMk_left hSy)]
      by_cases hZ0 : likMass (h (k + 1)) y1 ρ = 0
      · have hI0 : ∫⁻ x1 in Prod.mk y1 ⁻¹' Sy,
            ENNReal.ofReal (h (k + 1) y1 x1) ∂(ρ : Measure E) = 0 :=
          le_antisymm ((setLIntegral_mono' (measurable_prodMk_left hSy) fun _ _ ↦ le_rfl).trans
            (hZ0 ▸ setLIntegral_le_lintegral _ _)) (by simp)
        simp [hZ0, hI0]
      · have hok : 0 < likMass (h (k + 1)) y1 ρ ∧ likMass (h (k + 1)) y1 ρ < ⊤ :=
          ⟨pos_iff_ne_zero.mpr hZ0, lt_top_iff_ne_top.mpr hy1_top⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hok)), ← mul_assoc,
          ENNReal.mul_inv_cancel hZ0 hy1_top, one_mul]

/-- **Exact posterior identity (`\eqref{eq:exact-posterior}`, `\eqref{eq:exact-posterior-F}`)**:
on a nonempty standard Borel state space $E$, the regular conditional distribution
$\pi_t(\cdot) = \mathbb{P}(X_t \in \cdot \mid Y_{t,0})$ under `hmmTrajLaw` agrees
almost everywhere under the observation history law with the recursive filter
$F_{t,0}(Y_{t,0})(\pi_0)$. -/
theorem condDistrib_stateProcess_obsHistory_eq_filterOp
    [StandardBorelSpace E] [Nonempty E]
    (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1) (t : ℕ) :
    let b := fun k ↦ obsDensityKernel (h k) μ_ref
    let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
    let P := hmmTrajLaw π₀ y₀ a b
    condDistrib (fun ω ↦ stateProcess ω t) (fun ω ↦ obsHistory t 0 (obsProcess ω)) P
      =ᵐ[P.map (fun ω ↦ obsHistory t 0 (obsProcess ω))]
        filterKernel a hh_meas hh_nonneg π₀ t := by
  intro b inst_b P
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_obsWindow 0 t) (measurable_stateProcess t)
    (map_obsWindow_prod_stateProcess_eq_compProd π₀ y₀ a hh_meas hh_nonneg hh_int t)

/-- Pointwise evaluation of `filterKernel` along `obsHistory t 0 ys` recovers
`filterOp a h t 0 ys π₀`. -/
lemma filterKernel_obsHistory_eq_filterOp
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x) (π₀ : ProbabilityMeasure E) (t : ℕ) (ys : ℕ → F) :
    filterKernel a hh_meas hh_nonneg π₀ t (obsHistory t 0 ys) =
      (filterOp a h t 0 ys π₀ : Measure E) := by
  rw [filterKernel_apply]
  congr 1
  induction t with
  | zero => rfl
  | succ k ih =>
      rw [filterOp_succ a h (Nat.zero_le k), windowFilterOp_succ, ← ih]
      congr 1
      simp [obsHistory, obsWindow]

/-- **Truncated posterior identity (`\eqref{eq:truncated-posterior}`,
`\eqref{eq:truncated-posterior-F}`)**: for $s \le t$ and any prior $\mu : \mathcal{P}(E)$ on $X_s$,
under the restarted HMM trajectory law $P^{\mu, s}$ starting from $X_s \sim \mu$ with shifted
transitions $(a_{s+k})_{k \ge 1}$ and likelihoods $(h_{s+k})_{k \ge 1}$, the conditional
distribution $\pi_{t,s}^\mu(\cdot) = \mathbb{P}_{X_s \sim \mu}(X_t \in \cdot \mid Y_{t,s})$ agrees
almost everywhere under the shifted observation law with $F_{t,s}(Y_{t,s})(\mu)$. -/
theorem condDistrib_truncated_stateProcess_eq_filterOp
    [StandardBorelSpace E] [Nonempty E]
    (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    {t s : ℕ} (_hst : s ≤ t) :
    let a_s : ℕ → Kernel E E := fun k ↦ a (s + k)
    let h_s : ℕ → F → E → ℝ := fun k ↦ h (s + k)
    let b_s := fun k ↦ obsDensityKernel (h_s k) μ_ref
    let _ := fun k ↦ isMarkovKernel_obsDensityKernel
      (hh_meas (s + k)) (hh_nonneg (s + k)) (hh_int (s + k))
    let P_s := hmmTrajLaw μ y₀ a_s b_s
    condDistrib (fun ω ↦ stateProcess ω (t - s))
        (fun ω ↦ obsHistory (t - s) 0 (obsProcess ω)) P_s
      =ᵐ[P_s.map (fun ω ↦ obsHistory (t - s) 0 (obsProcess ω))]
        filterKernel a_s (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) μ (t - s) := by
  intro a_s h_s b_s inst_bs P_s
  exact condDistrib_stateProcess_obsHistory_eq_filterOp
    μ y₀ a_s (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k))
    (t - s)

omit [MeasurableSpace F] in
/-- Shifted-trajectory consistency:
`filterOp a_s h_s (t - s) 0 ys μ = filterOp a h t s (fun idx ↦ ys (idx - s)) μ`. -/
lemma filterOp_shifted_eq {t s : ℕ} (hst : s ≤ t)
    (a : ℕ → Kernel E E) [∀ k, IsMarkovKernel (a k)]
    (h : ℕ → F → E → ℝ) (ys : ℕ → F) (μ : ProbabilityMeasure E) :
    filterOp (fun k ↦ a (s + k)) (fun k ↦ h (s + k)) (t - s) 0 ys μ =
      filterOp a h t s (fun idx ↦ ys (idx - s)) μ := by
  have hts : s + (t - s) = t := Nat.add_sub_of_le hst
  suffices hall : ∀ w : ℕ,
      filterOp (fun k ↦ a (s + k)) (fun k ↦ h (s + k)) w 0 ys μ =
        filterOp a h (s + w) s (fun idx ↦ ys (idx - s)) μ by
    simpa [hts] using hall (t - s)
  intro w
  induction w with
  | zero => simp
  | succ k ih =>
      rw [show s + (k + 1) = (s + k) + 1 by omega,
        filterOp_succ _ _ (Nat.zero_le k),
        filterOp_succ a h (Nat.le_add_right s k), ih]
      simp [filterStepProb, add_assoc]

end BayesianFilteringProof
end HMMTrajectory

/-! ### 4. Stationarity, Dual Bounded-Lipschitz Metric, Filter Stability, and Step 1 Truncation
Bound (`\label{assump:system_invariant}`, `\eqref{eq:metric}`,
`\eqref{eq:truncation-bound}`) -/

section AssumptionsAndTruncation

/-- **Assumption 1**: stationarity and time-invariance of the
hidden Markov model:
1. $a_t = a_1$ and $h_t = h_1$ for all $t \ge 1$;
2. $\pi_0$ is the unique stationary distribution of the propagation operator $\mathcal{A}_1$;
3. $\pi_0$ has finite second moment ($\int \|x\|^2\,\pi_0(\mathrm{d}x) < \infty$) and is
   absolutely continuous with respect to the reference measure `μ_ref` (`volume`). -/
structure IsStationaryHMM {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (π₀ : ProbabilityMeasure E)
    (μ_ref : Measure E := by volume_tac) : Prop where
  /-- Time-invariance of the transition kernels: $a_t = a_1$ for all $t \ge 1$. -/
  transition_timeInvariant : ∀ t ≥ 1, a t = a 1
  /-- Time-invariance of the observation likelihoods: $h_t = h 1$ for all $t \ge 1$. -/
  observation_timeInvariant : ∀ t ≥ 1, h t = h 1
  /-- Stationarity of $\pi_0$: $\mathcal{A}_1 \pi_0 = \pi_0$. -/
  stationary_prior : propagateOp (a 1) π₀ = π₀
  /-- Uniqueness of the stationary distribution of $\mathcal{A}_1$. -/
  unique_stationary : ∀ π : ProbabilityMeasure E, propagateOp (a 1) π = π → π = π₀
  /-- Finite second moment of $\pi_0$. -/
  memLp_two : MemLp (id : E → E) 2 (π₀ : Measure E)
  /-- Absolute continuity of $\pi_0$ with respect to `μ_ref` (Lebesgue measure). -/
  absolutelyContinuous : (π₀ : Measure E) ≪ μ_ref

/-- Under `IsStationaryHMM`, the multi-step filter satisfies $F_{t,s}(y) = F_{t-s,0}(y_{s+\cdot})$
for all $s \le t$ (`\eqref{eq:system_invariant}`). -/
theorem IsStationaryHMM.filterOp_timeInvariant {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    {a : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} {π₀ : ProbabilityMeasure E} {μ_ref : Measure E}
    (hstat : IsStationaryHMM a h π₀ μ_ref)
    {t s : ℕ} (hst : s ≤ t) (ys : ℕ → F) (π : ProbabilityMeasure E) :
    filterOp a h t s ys π = filterOp a h (t - s) 0 (fun k ↦ ys (s + k)) π :=
  windowFilterOp_timeInvariant a h hstat.transition_timeInvariant
    hstat.observation_timeInvariant hst ys π

/-- Under `IsStationaryHMM`, the state process $(X_s)_{s \ge 0}$ under `hmmTrajLaw` is
strictly stationary with marginal distribution $\pi_0$ at every time $s \ge 0$. -/
theorem IsStationaryHMM.map_stateProcess_eq {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
    {a : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} {π₀ : ProbabilityMeasure E} {μ_ref : Measure E}
    (hstat : IsStationaryHMM a h π₀ μ_ref) (y₀ : F)
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] (s : ℕ) :
    (hmmTrajLaw π₀ y₀ a b).map (fun ω ↦ stateProcess ω s) = (π₀ : Measure E) := by
  induction s with
  | zero => exact map_stateProcess_zero π₀ y₀ a b
  | succ k ih =>
      rw [map_stateProcess_succ, ih, hstat.transition_timeInvariant (k + 1) (by omega),
        ← coe_propagateOp, hstat.stationary_prior]

/-- Under `IsStationaryHMM` with time-invariant observation kernels $b_t = b_1$ ($t \ge 1$),
any finite observation window $(Y_{s+1}, \ldots, Y_{s+w})$ has the same law as
$(Y_1, \ldots, Y_w)$. -/
theorem IsStationaryHMM.map_obsWindow_shift_eq {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
    {a : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} {π₀ : ProbabilityMeasure E} {μ_ref : Measure E}
    (hstat : IsStationaryHMM a h π₀ μ_ref) (y₀ : F)
    {b : ℕ → Kernel E F} [∀ t, IsMarkovKernel (b t)]
    (hb : ∀ t ≥ 1, b t = b 1) (s w : ℕ) :
    (hmmTrajLaw π₀ y₀ a b).map (fun ω ↦ obsWindow s w (obsProcess ω)) =
      (hmmTrajLaw π₀ y₀ a b).map (fun ω ↦ obsWindow 0 w (obsProcess ω)) := by
  let P := hmmTrajLaw π₀ y₀ a b
  suffices hjoint : ∀ m : ℕ,
      P.map (fun ω ↦ (stateProcess ω (s + m), obsWindow s m (obsProcess ω))) =
        P.map (fun ω ↦ (stateProcess ω m, obsWindow 0 m (obsProcess ω))) by
    have hsnd : ∀ r : ℕ, (fun ω : ℕ → E × F ↦ obsWindow r w (obsProcess ω)) =
        Prod.snd ∘ fun ω ↦ (stateProcess ω (r + w), obsWindow r w (obsProcess ω)) := fun _ ↦ rfl
    rw [hsnd s, ← Measure.map_map measurable_snd
      ((measurable_stateProcess (s + w)).prodMk (measurable_obsWindow s w)),
      hjoint w, Measure.map_map measurable_snd
      ((measurable_stateProcess w).prodMk (measurable_obsWindow 0 w))]
    rfl
  intro m
  induction m with
  | zero =>
      let embed0 : E → E × (Fin 0 → F) := fun x ↦ (x, Fin.elim0)
      have hembed0 : Measurable embed0 := measurable_id.prodMk measurable_const
      have h0 : ∀ r : ℕ,
          (fun ω : ℕ → E × F ↦ (stateProcess ω (r + 0), obsWindow r 0 (obsProcess ω))) =
            embed0 ∘ fun ω ↦ stateProcess ω r := fun r ↦ by
        ext ω i
        · rfl
        · exact Fin.elim0 i
      rw [h0 s, h0 0, ← Measure.map_map hembed0 (measurable_stateProcess s),
        ← Measure.map_map hembed0 (measurable_stateProcess 0),
        hstat.map_stateProcess_eq y₀ b s, hstat.map_stateProcess_eq y₀ b 0]
  | succ k ih =>
      let baseKer : ∀ r : ℕ, Kernel (E × (Fin k → F)) (E × F) := fun r ↦
        (stepStateObsKernel a b r).comap Prod.fst measurable_fst
      let rearrange : (E × (Fin k → F)) × (E × F) → E × (Fin (k + 1) → F) :=
        fun q ↦ (q.2.1, Fin.snoc (α := fun _ ↦ F) q.1.2 q.2.2)
      have hm_rearr : Measurable rearrange := by
        refine (measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun i ↦ ?_)
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]
          exact measurable_snd.comp measurable_snd
        · simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
      have hbase_eq : baseKer (s + k) = baseKer k := by
        have ha_eq : a (s + k + 1) = a (k + 1) :=
          (hstat.transition_timeInvariant (s + k + 1) (by omega)).trans
            (hstat.transition_timeInvariant (k + 1) (by omega)).symm
        have hb_eq : b (s + k + 1) = b (k + 1) :=
          (hb (s + k + 1) (by omega)).trans (hb (k + 1) (by omega)).symm
        simp [baseKer, stepStateObsKernel, ha_eq, hb_eq]
      have hstep_law : ∀ r : ℕ,
          P.map (fun ω ↦ (stateProcess ω (r + (k + 1)), obsWindow r (k + 1) (obsProcess ω))) =
            ((P.map (fun ω ↦ (stateProcess ω (r + k), obsWindow r k (obsProcess ω)))) ⊗ₘ
              baseKer (r + k)).map rearrange := by
        intro r
        let projR : (Finset.Iic (r + k) → E × F) → E × (Fin k → F) := fun z ↦
          ((z ⟨r + k, Finset.mem_Iic.mpr le_rfl⟩).1,
           fun i : Fin k ↦ (z ⟨r + i.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).2)
        have hprojR : Measurable projR :=
          (measurable_fst.comp (measurable_pi_apply _)).prodMk
            (Measurable.of_eval fun _ ↦ measurable_snd.comp (measurable_pi_apply _))
        have hprojR_comp : projR ∘ frestrictLe (r + k) =
            fun ω : ℕ → E × F ↦ (stateProcess ω (r + k), obsWindow r k (obsProcess ω)) := rfl
        have hkerR : hmmHistoryKernel a b (r + k) =
            (stepStateObsKernel a b (r + k)).comap
              (fun z : Finset.Iic (r + k) → E × F ↦ (projR z).1)
              (measurable_fst.comp hprojR) := by
          ext z S hS
          rw [hmmHistoryKernel, Kernel.comap_apply, Kernel.comap_apply, hmmOneStepKernel,
            stepStateObsKernel, Kernel.compProd_apply hS, Kernel.compProd_apply hS]
          rfl
        have hkerR' : hmmHistoryKernel a b (r + k) =
            (baseKer (r + k)).comap projR hprojR := by
          ext z S hS
          rw [hkerR, Kernel.comap_apply, Kernel.comap_apply]
          rfl
        have hrearr : (fun ω : ℕ → E × F ↦
              (stateProcess ω (r + (k + 1)), obsWindow r (k + 1) (obsProcess ω))) =
            rearrange ∘ Prod.map projR id ∘ fun ω ↦ (frestrictLe (r + k) ω, ω (r + k + 1)) := by
          ext ω i
          · simp [rearrange, stateProcess, add_assoc]
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [rearrange, obsWindow, obsProcess, add_assoc]
            · simp [rearrange, obsWindow, obsProcess, projR, add_assoc]
        have hstep_meas :
            Measurable (fun ω : ℕ → E × F ↦ (frestrictLe (r + k) ω, ω (r + k + 1))) :=
          (measurable_frestrictLe (r + k)).prodMk (measurable_pi_apply (r + k + 1))
        rw [hrearr, ← Measure.map_map hm_rearr ((hprojR.prodMap measurable_id).comp hstep_meas),
          ← Measure.map_map (hprojR.prodMap measurable_id) hstep_meas,
          show P = Kernel.trajMeasure ((π₀ : Measure E).prod (Measure.dirac y₀))
            (hmmHistoryKernel a b) from rfl,
          ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, hkerR',
          map_prodMap_id_compProd_comap _ hprojR,
          Measure.map_map hprojR (measurable_frestrictLe (r + k)), hprojR_comp]
      have h0_eq :
          (fun ω : ℕ → E × F ↦ (stateProcess ω (k + 1), obsWindow 0 (k + 1) (obsProcess ω))) =
          fun ω ↦ (stateProcess ω (0 + (k + 1)), obsWindow 0 (k + 1) (obsProcess ω)) := by
        simp only [zero_add]
      have hk0 : (fun ω : ℕ → E × F ↦ (stateProcess ω (0 + k), obsWindow 0 k (obsProcess ω))) =
          fun ω ↦ (stateProcess ω k, obsWindow 0 k (obsProcess ω)) := by
        simp only [zero_add]
      rw [hstep_law s, h0_eq, hstep_law 0, hk0, ih, zero_add, hbase_eq]

/-- Deterministic dual bounded-Lipschitz metric on `ProbabilityMeasure E` (`\eqref{eq:metric}`). -/
abbrev dualBLDist {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ ν : ProbabilityMeasure E) : ℝ :=
  MeasureTheory.boundedLipschitzDist μ ν

/-- Random $L^2(P)$ dual bounded-Lipschitz metric on random probability measures
$\mu, \nu : \Omega \to \mathcal{P}(E)$ (`\eqref{eq:metric}`):
$d(\mu, \nu) := \sup_{g \in \mathcal{G}} \sqrt{\mathbb{E}|\int g\,d\mu - \int g\,d\nu|^2}$. -/
abbrev randomDualBLDist {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Measure Ω) (μ ν : Ω → ProbabilityMeasure E) : ℝ :=
  MeasureTheory.randomBoundedLipschitzDist P μ ν

/-- **Assumption 2 (`\label{assump:stability}`, `\eqref{eq:stability}`)**: uniform geometric
stability of the nonlinear filter in the random dual bounded-Lipschitz metric:
$\exists \lambda \in (0, 1)$ and $C > 0$ such that for all $\mu, \nu$ and $t > s \ge 0$,
$d(F_{t,s}(Y_{t,s})(\mu), F_{t,s}(Y_{t,s})(\nu)) \le C \lambda^{t-s} d(\mu, \nu)$. -/
def IsUniformlyGeometricallyStable {Ω E F : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Measure Ω) (Y : Ω → ℕ → F) (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) : Prop :=
  ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
    ∀ (t s : ℕ), s < t → ∀ (μ ν : Ω → ProbabilityMeasure E),
      randomDualBLDist P (fun ω ↦ filterOp a h t s (Y ω) (μ ω))
        (fun ω ↦ filterOp a h t s (Y ω) (ν ω)) ≤ C * lam ^ (t - s) * randomDualBLDist P μ ν

/-- Exact posterior filter trajectory $\pi_t = F_{t,0}(Y_{t,0})(\pi_0)$
(`\eqref{eq:exact-posterior-F}`). -/
def exactPosteriorFlow {E F : Type*} [MeasurableSpace E]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (π₀ : ProbabilityMeasure E) (ys : ℕ → F) (t : ℕ) :
    ProbabilityMeasure E :=
  filterOp a h t 0 ys π₀

/-- Truncated posterior filter trajectory $\pi_{t,s}^\mu = F_{t,s}(Y_{t,s})(\mu)$
(`\eqref{eq:truncated-posterior-F}`). -/
def truncatedPosteriorFlow {E F : Type*} [MeasurableSpace E]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (μ : ProbabilityMeasure E) (t s : ℕ) (ys : ℕ → F) :
    ProbabilityMeasure E :=
  filterOp a h t s ys μ

/-- Semigroup flow identity $F_{t,s}(Y_{t,s})(\pi_s) = \pi_t$ for $s \le t$ (`OTDDF.tex:54`). -/
theorem filterOp_exactPosteriorFlow_eq {E F : Type*} [MeasurableSpace E]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (π₀ : ProbabilityMeasure E) {t s : ℕ} (hst : s ≤ t) (ys : ℕ → F) :
    filterOp a h t s ys (exactPosteriorFlow a h π₀ ys s) = exactPosteriorFlow a h π₀ ys t :=
  filterOp_comp a h (Nat.zero_le s) hst ys π₀

/-- **Step 1 Truncation Error Bound (explicit rate form, `\eqref{eq:truncation-bound}`)**:
for fixed stability constants $\lambda \in (0, 1)$ and $C > 0$,
$d(\pi_{t,s}^\mu, \pi_t) \le C \lambda^{t-s} d(\mu, \pi_s)$ for all $t > s \ge 0$. -/
theorem truncation_bound_of_bound {Ω E F : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    {P : Measure Ω} {Y : Ω → ℕ → F} {a : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} {lam C : ℝ}
    (hbound : ∀ (t s : ℕ), s < t → ∀ (μ ν : Ω → ProbabilityMeasure E),
      randomDualBLDist P (fun ω ↦ filterOp a h t s (Y ω) (μ ω))
        (fun ω ↦ filterOp a h t s (Y ω) (ν ω)) ≤ C * lam ^ (t - s) * randomDualBLDist P μ ν)
    (π₀ μ : ProbabilityMeasure E) {t s : ℕ} (hst : s < t) :
    randomDualBLDist P (fun ω ↦ truncatedPosteriorFlow a h μ t s (Y ω))
      (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) t) ≤
        C * lam ^ (t - s) *
          randomDualBLDist P (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) s) := by
  have hflow : (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) t) =
      fun ω ↦ filterOp a h t s (Y ω) (exactPosteriorFlow a h π₀ (Y ω) s) := by
    ext ω : 1
    exact (filterOp_exactPosteriorFlow_eq a h π₀ (le_of_lt hst) (Y ω)).symm
  rw [hflow]
  exact hbound t s hst (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) s)

/-- **Step 1 Truncation Error Bound (`\eqref{eq:truncation-bound}`)**: under uniform geometric
filter stability (`IsUniformlyGeometricallyStable`), there exist $\lambda \in (0, 1)$ and $C > 0$
such that for all $t > s \ge 0$ and all prior distributions $\mu \in \mathcal{P}(E)$,
$$d(\pi_{t,s}^\mu, \pi_t) \le C \lambda^{t-s} d(\mu, \pi_s).$$ -/
theorem truncation_bound {Ω E F : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    {P : Measure Ω} {Y : Ω → ℕ → F} {a : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hstab : IsUniformlyGeometricallyStable P Y a h)
    (π₀ μ : ProbabilityMeasure E) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (t s : ℕ), s < t →
      randomDualBLDist P (fun ω ↦ truncatedPosteriorFlow a h μ t s (Y ω))
        (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) t) ≤
          C * lam ^ (t - s) *
            randomDualBLDist P (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) s) := by
  rcases hstab with ⟨lam, hlam, C, hC, hbound⟩
  exact ⟨lam, hlam, C, hC, fun t s hst ↦ truncation_bound_of_bound hbound π₀ μ hst⟩

/-- **Window-size truncation bound (`OTDDF.tex:59`)**: if $d(\mu, \pi_s) \le M$ uniformly in $s$,
then for any window size $w \ge 1$ and $t \ge w$,
$d(\pi_{t, t-w}^\mu, \pi_t) \le C \lambda^w M$. -/
theorem truncation_bound_window {Ω E F : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    {P : Measure Ω} {Y : Ω → ℕ → F} {a : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} {lam C M : ℝ} (hlam0 : 0 ≤ lam) (hC : 0 < C)
    (hbound : ∀ (t s : ℕ), s < t → ∀ (μ ν : Ω → ProbabilityMeasure E),
      randomDualBLDist P (fun ω ↦ filterOp a h t s (Y ω) (μ ω))
        (fun ω ↦ filterOp a h t s (Y ω) (ν ω)) ≤ C * lam ^ (t - s) * randomDualBLDist P μ ν)
    (π₀ μ : ProbabilityMeasure E)
    (hunif : ∀ s : ℕ,
      randomDualBLDist P (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) s) ≤ M)
    {w t : ℕ} (hw : 1 ≤ w) (ht : w ≤ t) :
    randomDualBLDist P (fun ω ↦ truncatedPosteriorFlow a h μ t (t - w) (Y ω))
      (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) t) ≤ C * lam ^ w * M := by
  have hst : t - w < t := by omega
  have hdiff : t - (t - w) = w := by omega
  have hstep := truncation_bound_of_bound hbound π₀ μ hst
  rw [hdiff] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left (hunif (t - w))
    (mul_nonneg hC.le (pow_nonneg hlam0 w)))

/-- **Arbitrary smallness for large window size (`OTDDF.tex:59`)**: for any $\varepsilon > 0$ and
uniform prior discrepancy bound $M > 0$, there exists a window size $W \ge 1$ such that for all
$w \ge W$ and all $t \ge w$, $d(\pi_{t, t-w}^\mu, \pi_t) < \varepsilon$. -/
theorem exists_window_truncation_bound_lt {Ω E F : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    {P : Measure Ω} {Y : Ω → ℕ → F} {a : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hstab : IsUniformlyGeometricallyStable P Y a h)
    (π₀ μ : ProbabilityMeasure E) {M : ℝ} (hM : 0 < M)
    (hunif : ∀ s : ℕ,
      randomDualBLDist P (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) s) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ (w t : ℕ), W ≤ w → w ≤ t →
      randomDualBLDist P (fun ω ↦ truncatedPosteriorFlow a h μ t (t - w) (Y ω))
        (fun ω ↦ exactPosteriorFlow a h π₀ (Y ω) t) < ε := by
  rcases hstab with ⟨lam, ⟨hlam0, hlam1⟩, C, hC, hbound⟩
  have hCM : 0 < C * M := mul_pos hC hM
  obtain ⟨W₀, hW₀⟩ := exists_pow_lt_of_lt_one (div_pos hε hCM) hlam1
  refine ⟨max W₀ 1, le_max_right W₀ 1, fun w t hw ht ↦ ?_⟩
  have hw1 : 1 ≤ w := (le_max_right W₀ 1).trans hw
  have hwW₀ : W₀ ≤ w := (le_max_left W₀ 1).trans hw
  have hpow_le : lam ^ w ≤ lam ^ W₀ := pow_le_pow_of_le_one hlam0.le hlam1.le hwW₀
  have htr := truncation_bound_window hlam0.le hC hbound π₀ μ hunif hw1 ht
  have hlt : C * lam ^ w * M < ε := by
    calc C * lam ^ w * M = (C * M) * lam ^ w := by ring
      _ ≤ (C * M) * lam ^ W₀ := mul_le_mul_of_nonneg_left hpow_le hCM.le
      _ < (C * M) * (ε / (C * M)) := mul_lt_mul_of_pos_left hW₀ hCM
      _ = ε := mul_div_cancel₀ ε hCM.ne'
  exact htr.trans_lt hlt

/-- Specialization of `truncation_bound` to the Euclidean state space `StateSpace n`
($\mathbb{R}^n$) and Euclidean observation space `ObsSpace m` ($\mathbb{R}^m$) under
`hmmTrajLaw` (`\eqref{eq:model}`, `\eqref{eq:truncation-bound}`). -/
theorem truncation_bound_euclidean {n m : ℕ}
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel (StateSpace n) (ObsSpace m)) [∀ t, IsMarkovKernel (b t)]
    (h : ℕ → ObsSpace m → StateSpace n → ℝ)
    (hstab : IsUniformlyGeometricallyStable (hmmTrajLaw π₀ y₀ a b) obsProcess a h) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (t s : ℕ), s < t →
      randomDualBLDist (hmmTrajLaw π₀ y₀ a b)
        (fun ω ↦ truncatedPosteriorFlow a h μ t s (obsProcess ω))
        (fun ω ↦ exactPosteriorFlow a h π₀ (obsProcess ω) t) ≤
          C * lam ^ (t - s) *
            randomDualBLDist (hmmTrajLaw π₀ y₀ a b)
              (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (obsProcess ω) s) :=
  truncation_bound hstab π₀ μ

end AssumptionsAndTruncation

end Papers.arxiv_2403_15630
