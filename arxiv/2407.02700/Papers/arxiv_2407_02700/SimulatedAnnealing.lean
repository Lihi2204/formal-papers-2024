module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Nilton Rojas, Espinoza J. B.,
   Luis Huamanchumo, "A simple algorithm for output range analysis for deep neural networks",
   arXiv:2407.02700 (v1), https://arxiv.org/abs/2407.02700. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Inhomogeneous
public import Papers.arxiv_2407_02700.NeuralNetRange
public import Papers.arxiv_2407_02700.ReflectedGaussian

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Constrained Simulated Annealing, Invariance, and Total-Variation Cooling Analysis

This module formalizes the constrained simulated annealing Markov kernel, equilibrium theory,
algorithmic sampling equivalence, and total-variation convergence vs geometric-cooling analysis:

1. **Acceptance probabilities, box extrema, and Boltzmann equilibrium targets**: `acceptProb`,
   `boxMinVal`, `boxMaxVal`, `boltzmannTarget`, `boltzmannTarget_eq_sub`, and
   `boltzmannTarget_eq_sub_boxMinVal`.
2. **Simulated annealing transition kernels and Algorithm 1 equivalence**: `saKernel`,
   `saKernel_apply'`, `saKernel_apply_of_mem`, `saKernel_apply_of_notMem`,
   `isMarkovKernel_saKernel`, `saAlgoStep`, `map_saAlgoStep_prod_eq_saKernel`, `saProcessLaw`,
   `saMarginal`, and instantaneous Boltzmann stationarity `invariant_saKernel_boltzmannTarget`.
3. **Logarithmic-cooling total-variation tracking and geometric-cooling counterexample**: the
   repaired inhomogeneous Doeblin convergence theorem `tendsto_tvDist_saMarginal_log` under
   logarithmic cooling $T_i = c / \log(i + 2)$ with $c > \mathcal{F}_{\max} - \mathcal{F}_{\min}$,
   contrasted with the explicit ReLU ResNet counterexample
   `exists_geomCooling_not_tendsto_tvDist_saMarginal` on `unitBoxIdentityResNet 1` showing that
   total variation convergence to the instantaneous Boltzmann equilibrium fails for every geometric
   schedule $T_i = T_0 \delta^i$ with $T_0 > 0$ and $0 < \delta < 1$.

## Main declarations

* `Papers.«arxiv-2407.02700».acceptProb`, `Papers.«arxiv-2407.02700».boxMinVal`,
  `Papers.«arxiv-2407.02700».boxMaxVal`, `Papers.«arxiv-2407.02700».boltzmannTarget`,
  `Papers.«arxiv-2407.02700».boltzmannTarget_eq_sub`,
  `Papers.«arxiv-2407.02700».boltzmannTarget_eq_sub_boxMinVal`.
* `Papers.«arxiv-2407.02700».saKernel`, `Papers.«arxiv-2407.02700».saKernel_apply'`,
  `Papers.«arxiv-2407.02700».saKernel_apply_of_mem`,
  `Papers.«arxiv-2407.02700».saKernel_apply_of_notMem`,
  `Papers.«arxiv-2407.02700».isMarkovKernel_saKernel`, `Papers.«arxiv-2407.02700».saAlgoStep`,
  `Papers.«arxiv-2407.02700».map_saAlgoStep_prod_eq_saKernel`,
  `Papers.«arxiv-2407.02700».saProcessLaw`, `Papers.«arxiv-2407.02700».saMarginal`,
  `Papers.«arxiv-2407.02700».isProbabilityMeasure_saMarginal`,
  `Papers.«arxiv-2407.02700».invariant_saKernel_boltzmannTarget`.
* `Papers.«arxiv-2407.02700».tendsto_tvDist_saMarginal_log`,
  `Papers.«arxiv-2407.02700».exists_geomCooling_not_tendsto_tvDist_saMarginal`.

## Source correspondence

* `arXiv:2407.02700v1` (`main__1_.tex`):
  * Section `\label{SA}`: Acceptance Probability (`acceptProb`), Definition `\label{X}` and
    `\eqref{Kernel}` (`saKernel`, `saKernel_apply'`, `saKernel_apply_of_mem`,
    `saKernel_apply_of_notMem`, `saProcessLaw`, `saMarginal`), Theorem `\label{mainresult}` Part 1
    (`\eqref{resul1}`, `boltzmannTarget`, `boltzmannTarget_eq_sub`,
    `boltzmannTarget_eq_sub_boxMinVal`, `invariant_saKernel_boltzmannTarget`), and Theorem
    `\label{mainresult}` Part 2 (`\eqref{resul2}`, repaired logarithmic cooling
    `tendsto_tvDist_saMarginal_log` and geometric counterexample
    `exists_geomCooling_not_tendsto_tvDist_saMarginal`).
  * Section `\label{Derivation}` and Algorithm `\label{alg:algorithm}`: `saAlgoStep`,
    `map_saAlgoStep_prod_eq_saKernel`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_02700

/-! ### 1. Acceptance Probabilities, Box Extrema, and Boltzmann Targets -/

section AcceptanceAndBoltzmann

/-- Simulated annealing acceptance probability
$q_T(x, y) = \exp\bigl(\frac{1}{T} \min\{0, F(x) - F(y)\}\bigr)$. -/
noncomputable def acceptProb {α : Type*} (F : α → ℝ) (T : ℝ) (x y : α) : ℝ :=
  Real.exp ((1 / T) * min 0 (F x - F y))

/-- Definitional unfolding of `acceptProb`. -/
theorem acceptProb_def {α : Type*} (F : α → ℝ) (T : ℝ) (x y : α) :
    acceptProb F T x y = Real.exp ((1 / T) * min 0 (F x - F y)) :=
  rfl

/-- Strict positivity of the simulated annealing acceptance probability `acceptProb F T x y`. -/
theorem acceptProb_pos {α : Type*} (F : α → ℝ) (T : ℝ) (x y : α) :
    0 < acceptProb F T x y :=
  Real.exp_pos _

/-- At nonnegative temperatures `0 ≤ T`, `acceptProb F T x y` is bounded above by `1`. -/
theorem acceptProb_le_one {α : Type*} (F : α → ℝ) {T : ℝ} (hT : 0 ≤ T) (x y : α) :
    acceptProb F T x y ≤ 1 := by
  rw [acceptProb_def, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT) (min_le_left _ _)

/-- Descent steps (`F y ≤ F x`) are always accepted with probability `1`. -/
theorem acceptProb_eq_one_of_le {α : Type*} (F : α → ℝ) (T : ℝ) {x y : α} (hxy : F y ≤ F x) :
    acceptProb F T x y = 1 := by
  rw [acceptProb_def, min_eq_left (sub_nonneg.mpr hxy), mul_zero, Real.exp_zero]

/-- Joint measurability of `Function.uncurry (acceptProb F T)` when `F` is measurable. -/
@[fun_prop]
theorem measurable_uncurry_acceptProb {α : Type*} [MeasurableSpace α] {F : α → ℝ}
    (hF : Measurable F) (T : ℝ) : Measurable (Function.uncurry (acceptProb F T)) := by
  change Measurable fun p : α × α ↦ Real.exp ((1 / T) * min 0 (F p.1 - F p.2))
  have h1 : Measurable fun p : α × α ↦ F p.1 := hF.comp measurable_fst
  have h2 : Measurable fun p : α × α ↦ F p.2 := hF.comp measurable_snd
  exact Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_const.min (h1.sub h2)))

/-- Identification of the Metropolis–Hastings target-ratio acceptance probability for the
Boltzmann weight `exp (-(1 / T) * F ·)` with `ENNReal.ofReal (acceptProb F T x y)` when `0 < T`.
-/
theorem targetRatioAcceptProb_exp_neg_eq_acceptProb {α : Type*} (F : α → ℝ) {T : ℝ} (hT : 0 < T)
    (x y : α) :
    ProbabilityTheory.targetRatioAcceptProb
        (fun z ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F z))) x y =
      ENNReal.ofReal (acceptProb F T x y) := by
  have hxpos : 0 < Real.exp (-(1 / T) * F x) := Real.exp_pos _
  have hne : ENNReal.ofReal (Real.exp (-(1 / T) * F x)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hxpos).ne'
  rw [targetRatioAcceptProb_of_ne_zero (π := fun z ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F z)))
      hne,
    ← ENNReal.ofReal_div_of_pos hxpos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, acceptProb_def]
  congr 1
  have hdiv : Real.exp (-(1 / T) * F y) / Real.exp (-(1 / T) * F x) =
      Real.exp ((1 / T) * (F x - F y)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc min 1 (Real.exp (-(1 / T) * F y) / Real.exp (-(1 / T) * F x))
    _ = min (Real.exp 0) (Real.exp ((1 / T) * (F x - F y))) := by rw [Real.exp_zero, hdiv]
    _ = Real.exp (min 0 ((1 / T) * (F x - F y))) :=
        (Monotone.map_min (fun _ _ h ↦ Real.exp_le_exp.mpr h)).symm
    _ = Real.exp ((1 / T) * min 0 (F x - F y)) := by
        rw [mul_min_of_nonneg (0 : ℝ) (F x - F y) (one_div_nonneg.mpr hT.le), mul_zero]

/-- Global minimum value $\mathcal{F}_{\min} = \inf_{x \in E} \mathcal{F}(x)$ on `BoxState l u`.
-/
noncomputable def boxMinVal {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) : ℝ :=
  sInf (F '' Set.univ)

/-- Definitional unfolding of `boxMinVal`. -/
theorem boxMinVal_def {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) :
    boxMinVal F = sInf (F '' Set.univ) :=
  rfl

/-- Global maximum value $\mathcal{F}_{\max} = \sup_{x \in E} \mathcal{F}(x)$ on `BoxState l u`.
-/
noncomputable def boxMaxVal {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) : ℝ :=
  sSup (F '' Set.univ)

/-- Definitional unfolding of `boxMaxVal`. -/
theorem boxMaxVal_def {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) :
    boxMaxVal F = sSup (F '' Set.univ) :=
  rfl

/-- For any continuous `F : BoxState l u → ℝ`, `boxMinVal F ≤ F x` at every point `x`. -/
theorem boxMinVal_le {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ} (hF : Continuous F)
    (x : BoxState l u) : boxMinVal F ≤ F x := by
  have hbd : BddBelow (F '' Set.univ) := (isCompact_univ.image hF).bddBelow
  exact csInf_le hbd (mem_image_of_mem F (mem_univ x))

/-- For any continuous `F : BoxState l u → ℝ`, `F x ≤ boxMaxVal F` at every point `x`. -/
theorem le_boxMaxVal {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ} (hF : Continuous F)
    (x : BoxState l u) : F x ≤ boxMaxVal F := by
  have hbd : BddAbove (F '' Set.univ) := (isCompact_univ.image hF).bddAbove
  exact le_csSup hbd (mem_image_of_mem F (mem_univ x))

/-- Attainment of `boxMinVal F` on any nonempty compact hypercube (`∀ j, l j ≤ u j`). -/
theorem exists_eq_boxMinVal {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) : ∃ xmin : BoxState l u, F xmin = boxMinVal F := by
  have hne : Nonempty (BoxState l u) := nonempty_boxState hlu
  have himg : IsCompact (F '' Set.univ) := isCompact_univ.image hF
  obtain ⟨xmin, _, hmin⟩ := himg.sInf_mem (Set.univ_nonempty.image F)
  exact ⟨xmin, hmin⟩

/-- Attainment of `boxMaxVal F` on any nonempty compact hypercube (`∀ j, l j ≤ u j`). -/
theorem exists_eq_boxMaxVal {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) : ∃ xmax : BoxState l u, F xmax = boxMaxVal F := by
  have hne : Nonempty (BoxState l u) := nonempty_boxState hlu
  have himg : IsCompact (F '' Set.univ) := isCompact_univ.image hF
  obtain ⟨xmax, _, hmax⟩ := himg.sSup_mem (Set.univ_nonempty.image F)
  exact ⟨xmax, hmax⟩

/-- On any nonempty hypercube, `boxMinVal F ≤ boxMaxVal F` for every continuous `F`. -/
theorem boxMinVal_le_boxMaxVal {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) : boxMinVal F ≤ boxMaxVal F := by
  obtain ⟨x⟩ := nonempty_boxState hlu
  exact (boxMinVal_le hF x).trans (le_boxMaxVal hF x)

/-- Identification of `boxMinVal` for a restricted function `F ∘ Subtype.val` with
`sInf (F '' boxSet l u)`. -/
theorem boxMinVal_comp_val {d : ℕ} {l u : Fin d → ℝ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    boxMinVal (fun x : BoxState l u ↦ F x.1) = sInf (F '' boxSet l u) := by
  rw [boxMinVal_def]
  congr 1
  ext y
  simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]

/-- Identification of `boxMaxVal` for a restricted function `F ∘ Subtype.val` with
`sSup (F '' boxSet l u)`. -/
theorem boxMaxVal_comp_val {d : ℕ} {l u : Fin d → ℝ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    boxMaxVal (fun x : BoxState l u ↦ F x.1) = sSup (F '' boxSet l u) := by
  rw [boxMaxVal_def]
  congr 1
  ext y
  simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]

/-- Normalized Boltzmann equilibrium distribution on `BoxState l u` at temperature `T`:
$\pi_T(y) = C_T \exp\bigl(-(\mathcal{F}(y) - \mathcal{F}_{\min}) / T\bigr)$. -/
noncomputable def boltzmannTarget {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) (T : ℝ) :
    Measure (BoxState l u) :=
  ProbabilityTheory.normalizedDensityMeasure (volumeBox l u)
    (fun y ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F y)))

/-- Definitional unfolding of `boltzmannTarget`. -/
theorem boltzmannTarget_def {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) (T : ℝ) :
    boltzmannTarget F T =
      ProbabilityTheory.normalizedDensityMeasure (volumeBox l u)
        (fun y ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F y))) :=
  rfl

/-- Shift invariance of `boltzmannTarget`, showing equality with the normalized density of
$y \mapsto \exp\bigl(-(F(y) - c)/T\bigr)$ for any reference constant `c`. -/
theorem boltzmannTarget_eq_sub {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (T c : ℝ) :
    ProbabilityTheory.normalizedDensityMeasure (volumeBox l u)
        (fun y ↦ ENNReal.ofReal (Real.exp (-(F y - c) / T))) =
      boltzmannTarget F T := by
  let p : BoxState l u → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F y))
  have hp : Measurable p :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hF) |>.ennreal_ofReal
  let k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c / T))
  have hk0 : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hktop : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : (fun y ↦ ENNReal.ofReal (Real.exp (-(F y - c) / T))) = fun y ↦ k * p y := by
    ext y
    dsimp only [k, p]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [heq, boltzmannTarget_def]
  ext s hs
  rw [normalizedDensityMeasure_apply _ _ hs, normalizedDensityMeasure_apply _ _ hs,
    lintegral_const_mul k hp, lintegral_const_mul (μ := (volumeBox l u).restrict s) k hp,
    ENNReal.mul_inv (Or.inl hk0) (Or.inl hktop), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hk0 hktop, one_mul]

/-- Exact form `\eqref{resul1}` of the instantaneous Boltzmann equilibrium distribution centered
at `boxMinVal F`:
$\pi_T(y) = C_T \exp\bigl(-(\mathcal{F}(y) - \mathcal{F}_{\min}) / T\bigr)$. -/
theorem boltzmannTarget_eq_sub_boxMinVal {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (T : ℝ) :
    ProbabilityTheory.normalizedDensityMeasure (volumeBox l u)
        (fun y ↦ ENNReal.ofReal (Real.exp (-(F y - boxMinVal F) / T))) =
      boltzmannTarget F T :=
  boltzmannTarget_eq_sub hF T (boxMinVal F)

/-- On a nondegenerate hypercube, `boltzmannTarget F T` is a probability measure for every
continuous `F` and every `T`. -/
theorem isProbabilityMeasure_boltzmannTarget {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) {F : BoxState l u → ℝ} (hF : Continuous F) (T : ℝ) :
    IsProbabilityMeasure (boltzmannTarget F T) := by
  have hle : ∀ j, l j ≤ u j := fun j ↦ (hlu j).le
  have : Nonempty (BoxState l u) := nonempty_boxState hle
  rw [boltzmannTarget_def]
  exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure_exp_neg
    (volumeBox_univ_pos hlu) (boxMinVal_le hF) (le_boxMaxVal hF) (1 / T)

end AcceptanceAndBoltzmann

/-! ### 2. Simulated Annealing Kernel, Algorithm 1 Equivalence, and Stationarity -/

section SimulatedAnnealingKernel

/-- Simulated annealing Markov transition kernel on `BoxState l u` combining the reflected
Gaussian proposal `foldedGaussianDensity l u σ` and Boltzmann acceptance weight
`exp(-(1 / T) * F x)`. -/
noncomputable def saKernel {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) (σ : ℝ≥0)
    (T : ℝ) : Kernel (BoxState l u) (BoxState l u) :=
  ProbabilityTheory.mhKernel (volumeBox l u)
    (fun x ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F x))) (foldedGaussianDensity l u σ)

/-- Definitional unfolding of `saKernel`. -/
theorem saKernel_def {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) (σ : ℝ≥0) (T : ℝ) :
    saKernel F σ T =
      ProbabilityTheory.mhKernel (volumeBox l u)
        (fun x ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F x))) (foldedGaussianDensity l u σ) :=
  rfl

/-- On a nondegenerate hypercube with `σ ≠ 0`, `proposalDensityKernel` for `foldedGaussianDensity`
recovers `reflectedGaussianMeasure hlu σ x`. -/
theorem proposalDensityKernel_foldedGaussianDensity_apply {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) (x : BoxState l u) :
    ProbabilityTheory.proposalDensityKernel (volumeBox l u) (foldedGaussianDensity l u σ) x =
      reflectedGaussianMeasure hlu σ x := by
  rw [proposalDensityKernel_apply (volumeBox l u) (measurable_uncurry_foldedGaussianDensity l u σ),
    reflectedGaussianMeasure_eq_withDensity hlu hσ x]

/-- Exact accept–reject representation of `saKernel F σ T` driven by `acceptProb F T` when
`0 < T`. -/
theorem saKernel_eq_acceptRejectKernel {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (σ : ℝ≥0) {T : ℝ} (hT : 0 < T) :
    saKernel F σ T =
      ProbabilityTheory.acceptRejectKernel
        (ProbabilityTheory.proposalDensityKernel (volumeBox l u) (foldedGaussianDensity l u σ))
        (fun x y ↦ ENNReal.ofReal (acceptProb F T x y)) := by
  have hπ : Measurable (fun x : BoxState l u ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F x))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hF)).ennreal_ofReal
  rw [saKernel_def, mhKernel_eq_acceptRejectKernel_of_symm (volumeBox l u) hπ
    (measurable_uncurry_foldedGaussianDensity l u σ) (foldedGaussianDensity_symm l u σ)
    (foldedGaussianDensity_ne_top l u σ)]
  congr 1
  ext x y
  exact targetRatioAcceptProb_exp_neg_eq_acceptProb F hT x y

/-- Markov kernel instance for `saKernel F σ T`. -/
theorem isMarkovKernel_saKernel {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℝ) :
    IsMarkovKernel (saKernel F σ T) := by
  have hπ : Measurable (fun x : BoxState l u ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F x))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hF)).ennreal_ofReal
  exact isMarkovKernel_mhKernel (volumeBox l u) hπ
    (measurable_uncurry_foldedGaussianDensity l u σ) (lintegral_foldedGaussianDensity_eq_one hlu hσ)

/-- Integral-piecewise formula for `saKernel F σ T x B`, matching the defining transition kernel
formula on `B` with indicator on `x ∈ B`. -/
theorem saKernel_apply' {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℝ} (hT : 0 < T)
    (x : BoxState l u) {B : Set (BoxState l u)} (hB : MeasurableSet B) :
    saKernel F σ T x B =
      (∫⁻ y in B, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
          ∂(volumeBox l u)) +
        B.indicator 1 x *
          (1 - ∫⁻ y, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
            ∂(volumeBox l u)) := by
  have hP : IsMarkovKernel
      (ProbabilityTheory.proposalDensityKernel (volumeBox l u) (foldedGaussianDensity l u σ)) :=
    isMarkovKernel_proposalDensityKernel (volumeBox l u)
      (measurable_uncurry_foldedGaussianDensity l u σ)
      (lintegral_foldedGaussianDensity_eq_one hlu hσ)
  have hα : Measurable (Function.uncurry (fun x y ↦ ENNReal.ofReal (acceptProb F T x y))) :=
    (measurable_uncurry_acceptProb hF T).ennreal_ofReal
  have hα_le : ∀ x' y', ENNReal.ofReal (acceptProb F T x' y') ≤ 1 := fun x' y' ↦
    ENNReal.ofReal_le_one.mpr (acceptProb_le_one F hT.le x' y')
  have hacc : ∀ (S : Set (BoxState l u)), MeasurableSet S →
      (∫⁻ y in S, ENNReal.ofReal (acceptProb F T x y)
        ∂(ProbabilityTheory.proposalDensityKernel (volumeBox l u)
          (foldedGaussianDensity l u σ) x)) =
      ∫⁻ y in S, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
        ∂(volumeBox l u) := fun S hS ↦ by
    have hg : Measurable fun y : BoxState l u ↦ ENNReal.ofReal (acceptProb F T x y) :=
      hα.comp (measurable_const.prodMk measurable_id)
    rw [proposalDensityKernel_apply (volumeBox l u)
      (measurable_uncurry_foldedGaussianDensity l u σ) x,
      setLIntegral_withDensity_eq_setLIntegral_mul (volumeBox l u)
        (measurable_foldedGaussianDensity l u σ x) hg hS]
    refine setLIntegral_congr_fun hS fun y _ ↦ ?_
    rw [mul_comm]
    rfl
  have hrej : (∫⁻ y, 1 - ENNReal.ofReal (acceptProb F T x y)
      ∂(ProbabilityTheory.proposalDensityKernel (volumeBox l u)
        (foldedGaussianDensity l u σ) x)) =
      1 - ∫⁻ y, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
        ∂(volumeBox l u) := by
    rw [← acceptRejectRejectionProb_apply
      (ProbabilityTheory.proposalDensityKernel (volumeBox l u) (foldedGaussianDensity l u σ))
      (fun a b ↦ ENNReal.ofReal (acceptProb F T a b)) x,
      acceptRejectRejectionProb_eq_one_sub _ hα x (hα_le x), ← setLIntegral_univ,
      hacc Set.univ MeasurableSet.univ, setLIntegral_univ]
  rw [saKernel_eq_acceptRejectKernel hF σ hT, acceptRejectKernel_apply' _ hα x hB, hacc B hB, hrej]

/-- Explicit `x ∈ B` branch of the transition kernel formula `\eqref{Kernel}`. -/
theorem saKernel_apply_of_mem {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℝ} (hT : 0 < T)
    {x : BoxState l u} {B : Set (BoxState l u)} (hB : MeasurableSet B) (hx : x ∈ B) :
    saKernel F σ T x B =
      (∫⁻ y in B, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
          ∂(volumeBox l u)) +
        (1 - ∫⁻ y, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
          ∂(volumeBox l u)) := by
  rw [saKernel_apply' hF hlu hσ hT x hB, indicator_of_mem hx, Pi.one_apply, one_mul]

/-- Explicit `x ∉ B` branch of the transition kernel formula `\eqref{Kernel}`. -/
theorem saKernel_apply_of_notMem {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℝ} (hT : 0 < T)
    {x : BoxState l u} {B : Set (BoxState l u)} (hB : MeasurableSet B) (hx : x ∉ B) :
    saKernel F σ T x B =
      ∫⁻ y in B, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
        ∂(volumeBox l u) := by
  rw [saKernel_apply' hF hlu hσ hT x hB, indicator_of_notMem hx, zero_mul, add_zero]

/-- Single algorithmic proposal-reflection-acceptance step in Algorithm 1: given current state `x`
and auxiliary random draw `(y, u)` from `N(x, σI) × Unif(0, 1)`, reflects `y` via `reflectBox hlu`
and accepts the reflected candidate with probability `acceptProb F T x (reflectBox hlu y)`. -/
noncomputable def saAlgoStep {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    (F : BoxState l u → ℝ) (T : ℝ) (x : BoxState l u)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : BoxState l u :=
  ProbabilityTheory.acceptRejectStep
    (fun a b ↦ ENNReal.ofReal (acceptProb F T a b)) x (reflectBox hlu p.1, p.2)

/-- Definitional unfolding of `saAlgoStep`. -/
theorem saAlgoStep_def {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    (F : BoxState l u → ℝ) (T : ℝ) (x : BoxState l u)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    saAlgoStep hlu F T x p =
      ProbabilityTheory.acceptRejectStep
        (fun a b ↦ ENNReal.ofReal (acceptProb F T a b)) x (reflectBox hlu p.1, p.2) :=
  rfl

/-- Equivalence between one iteration of Algorithm 1 (`saAlgoStep` pushed forward from
`gaussianProposalMeasure x.1 σ × Unif(0, 1)`) and the transition kernel `saKernel F σ T x`. -/
theorem map_saAlgoStep_prod_eq_saKernel {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Measurable F) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℝ} (hT : 0 < T)
    (x : BoxState l u) :
    Measure.map (saAlgoStep hlu F T x)
        ((gaussianProposalMeasure x.1 σ).prod (TauCeti.Probability.uniformMeasure 0 1)) =
      saKernel F σ T x := by
  let α : BoxState l u → BoxState l u → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (acceptProb F T a b)
  have hα : Measurable (Function.uncurry α) := (measurable_uncurry_acceptProb hF T).ennreal_ofReal
  have hα_le : ∀ a b, α a b ≤ 1 := fun a b ↦
    ENNReal.ofReal_le_one.mpr (acceptProb_le_one F hT.le a b)
  have hP : IsMarkovKernel
      (ProbabilityTheory.proposalDensityKernel (volumeBox l u) (foldedGaussianDensity l u σ)) :=
    isMarkovKernel_proposalDensityKernel (volumeBox l u)
      (measurable_uncurry_foldedGaussianDensity l u σ)
      (lintegral_foldedGaussianDensity_eq_one hlu hσ)
  have hcomp : saAlgoStep hlu F T x =
      ProbabilityTheory.acceptRejectStep α x ∘ Prod.map (reflectBox hlu) id :=
    rfl
  have hm_prod : Measurable (Prod.map (reflectBox hlu) (id : ℝ → ℝ)) :=
    (measurable_reflectBox hlu).prodMap measurable_id
  calc
    Measure.map (saAlgoStep hlu F T x)
        ((gaussianProposalMeasure x.1 σ).prod (TauCeti.Probability.uniformMeasure 0 1))
      = (Measure.map (Prod.map (reflectBox hlu) id)
          ((gaussianProposalMeasure x.1 σ).prod (TauCeti.Probability.uniformMeasure 0 1))).map
          (ProbabilityTheory.acceptRejectStep α x) := by
          rw [hcomp, Measure.map_map (measurable_acceptRejectStep hα x) hm_prod]
    _ = ((reflectedGaussianMeasure hlu σ x).prod (TauCeti.Probability.uniformMeasure 0 1)).map
          (ProbabilityTheory.acceptRejectStep α x) := by
          rw [← Measure.map_prod_map _ _ (measurable_reflectBox hlu) measurable_id,
            Measure.map_id, reflectedGaussianMeasure_def]
    _ = (ProbabilityTheory.acceptRejectKernel
          (ProbabilityTheory.proposalDensityKernel (volumeBox l u) (foldedGaussianDensity l u σ))
          α) x := by
          rw [← proposalDensityKernel_foldedGaussianDensity_apply hlu hσ x]
          exact map_acceptRejectStep_prod_eq_acceptRejectKernel _ hα hα_le x
    _ = saKernel F σ T x := by
          rw [saKernel_eq_acceptRejectKernel hF σ hT]

/-- Inhomogeneous trajectory law on `ℕ → BoxState l u` of the constrained simulated annealing
Markov process with initial law `μ₀`, objective `F`, proposal variance `σ`, and temperature
schedule `T : ℕ → ℝ`. -/
noncomputable def saProcessLaw {d : ℕ} {l u : Fin d → ℝ} (μ₀ : Measure (BoxState l u))
    (F : BoxState l u → ℝ) (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (T : ℕ → ℝ) : Measure (ℕ → BoxState l u) :=
  let _ : ∀ i, IsMarkovKernel (saKernel F σ (T i)) :=
    fun i ↦ isMarkovKernel_saKernel hF hlu hσ (T i)
  ProbabilityTheory.inhomMarkovChainLaw μ₀ (fun i ↦ saKernel F σ (T i))

/-- Definitional unfolding of `saProcessLaw`. -/
theorem saProcessLaw_def {d : ℕ} {l u : Fin d → ℝ} (μ₀ : Measure (BoxState l u))
    (F : BoxState l u → ℝ) (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (T : ℕ → ℝ) :
    let _ : ∀ i, IsMarkovKernel (saKernel F σ (T i)) :=
      fun i ↦ isMarkovKernel_saKernel hF hlu hσ (T i)
    saProcessLaw μ₀ F hF hlu hσ T =
      ProbabilityTheory.inhomMarkovChainLaw μ₀ (fun i ↦ saKernel F σ (T i)) :=
  rfl

/-- Time-`i` marginal distribution $\mu_i$ of the simulated annealing chain. -/
noncomputable def saMarginal {d : ℕ} {l u : Fin d → ℝ} (μ₀ : Measure (BoxState l u))
    (F : BoxState l u → ℝ) (σ : ℝ≥0) (T : ℕ → ℝ) (i : ℕ) : Measure (BoxState l u) :=
  ProbabilityTheory.inhomMarginal μ₀ (fun k ↦ saKernel F σ (T k)) i

/-- Definitional unfolding of `saMarginal`. -/
theorem saMarginal_def {d : ℕ} {l u : Fin d → ℝ} (μ₀ : Measure (BoxState l u))
    (F : BoxState l u → ℝ) (σ : ℝ≥0) (T : ℕ → ℝ) (i : ℕ) :
    saMarginal μ₀ F σ T i = ProbabilityTheory.inhomMarginal μ₀ (fun k ↦ saKernel F σ (T k)) i :=
  rfl

/-- At time `0`, `saMarginal` reduces to the initial distribution `μ₀`. -/
@[simp, grind =]
theorem saMarginal_zero {d : ℕ} {l u : Fin d → ℝ} (μ₀ : Measure (BoxState l u))
    (F : BoxState l u → ℝ) (σ : ℝ≥0) (T : ℕ → ℝ) :
    saMarginal μ₀ F σ T 0 = μ₀ :=
  inhomMarginal_zero μ₀ _

/-- One-step Markov evolution `saMarginal ... (i + 1) = saKernel F σ (T i) ∘ₘ saMarginal ... i`.
-/
@[simp, grind =]
theorem saMarginal_succ {d : ℕ} {l u : Fin d → ℝ} (μ₀ : Measure (BoxState l u))
    (F : BoxState l u → ℝ) (σ : ℝ≥0) (T : ℕ → ℝ) (i : ℕ) :
    saMarginal μ₀ F σ T (i + 1) = saKernel F σ (T i) ∘ₘ saMarginal μ₀ F σ T i :=
  inhomMarginal_succ μ₀ _ i

/-- A probability initial distribution `μ₀` induces a probability path law `saProcessLaw`. -/
instance instIsProbabilityMeasureSaProcessLaw {d : ℕ} {l u : Fin d → ℝ}
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀] (F : BoxState l u → ℝ)
    (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ → ℝ) :
    IsProbabilityMeasure (saProcessLaw μ₀ F hF hlu hσ T) := by
  have : ∀ i, IsMarkovKernel (saKernel F σ (T i)) :=
    fun i ↦ isMarkovKernel_saKernel hF hlu hσ (T i)
  rw [saProcessLaw_def]
  infer_instance

/-- Every time-`i` marginal `saMarginal` of a simulated annealing process started from a probability
measure `μ₀` is a probability measure. -/
theorem isProbabilityMeasure_saMarginal {d : ℕ} {l u : Fin d → ℝ}
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀] (F : BoxState l u → ℝ)
    (hF : Measurable F) (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ → ℝ) (i : ℕ) :
    IsProbabilityMeasure (saMarginal μ₀ F σ T i) := by
  have : ∀ k, IsMarkovKernel (saKernel F σ (T k)) :=
    fun k ↦ isMarkovKernel_saKernel hF hlu hσ (T k)
  rw [saMarginal_def]
  infer_instance

/-- Pushing forward `saProcessLaw` to coordinate `i` recovers `saMarginal ... i`. -/
@[simp]
theorem saProcessLaw_map_eval {d : ℕ} {l u : Fin d → ℝ} (μ₀ : Measure (BoxState l u))
    [SFinite μ₀] (F : BoxState l u → ℝ) (hF : Measurable F) (hlu : ∀ j, l j < u j)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ → ℝ) (i : ℕ) :
    (saProcessLaw μ₀ F hF hlu hσ T).map (fun ω ↦ ω i) = saMarginal μ₀ F σ T i := by
  have : ∀ k, IsMarkovKernel (saKernel F σ (T k)) :=
    fun k ↦ isMarkovKernel_saKernel hF hlu hσ (T k)
  rw [saProcessLaw_def, saMarginal_def]
  exact inhomMarkovChainLaw_map_eval μ₀ (fun k ↦ saKernel F σ (T k)) i

/-- Instantaneous detailed balance (`IsReversible`) of `saKernel F σ T` with respect to
`boltzmannTarget F T`. -/
theorem isReversible_saKernel_boltzmannTarget {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Measurable F) (σ : ℝ≥0) (T : ℝ) :
    (saKernel F σ T).IsReversible (boltzmannTarget F T) := by
  have hπ : Measurable (fun x : BoxState l u ↦ ENNReal.ofReal (Real.exp (-(1 / T) * F x))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hF)).ennreal_ofReal
  exact isReversible_mhKernel_normalizedDensityMeasure (volumeBox l u) hπ
    (measurable_uncurry_foldedGaussianDensity l u σ) (fun _ ↦ ENNReal.ofReal_ne_top)
    (foldedGaussianDensity_ne_top l u σ)

/-- **Theorem 1, Part 1 (`\eqref{resul1}`)**: for every temperature `T : ℝ`, the Boltzmann
equilibrium distribution `boltzmannTarget F T` is invariant for the simulated annealing kernel
`saKernel F σ T`. -/
theorem invariant_saKernel_boltzmannTarget {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Measurable F) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℝ) :
    (saKernel F σ T).Invariant (boltzmannTarget F T) := by
  have : IsMarkovKernel (saKernel F σ T) := isMarkovKernel_saKernel hF hlu hσ T
  exact (isReversible_saKernel_boltzmannTarget hF σ T).invariant

end SimulatedAnnealingKernel

/-! ### 3. Theorem 1, Part 2: Logarithmic Cooling Convergence vs Geometric Counterexample -/

section TotalVariationConvergenceAndCounterexample

private lemma saKernel_isDoeblinMinorized_uniform {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀_le : ∀ x z : BoxState l u, ENNReal.ofReal c₀ ≤ foldedGaussianDensity l u σ x z)
    {T : ℝ} (hT : 0 < T) :
    let Δ := boxMaxVal F - boxMinVal F
    let unifBox := ProbabilityTheory.normalizedDensityMeasure (volumeBox l u) (fun _ ↦ 1)
    let α := c₀ * (volumeBox l u Set.univ).toReal * Real.exp (-Δ / T)
    0 < α ∧
      ProbabilityTheory.IsDoeblinMinorized (saKernel F σ T) α unifBox := by
  intro Δ unifBox α
  have hle : ∀ j, l j ≤ u j := fun j ↦ (hlu j).le
  have : Nonempty (BoxState l u) := nonempty_boxState hle
  have hV_pos : 0 < volumeBox l u Set.univ := volumeBox_univ_pos hlu
  have hV_ne_top : volumeBox l u Set.univ ≠ ⊤ := measure_ne_top (volumeBox l u) Set.univ
  have hV_real_pos : 0 < (volumeBox l u Set.univ).toReal :=
    ENNReal.toReal_pos hV_pos.ne' hV_ne_top
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (boxMinVal_le_boxMaxVal hle hF)
  have hexp_pos : 0 < Real.exp (-Δ / T) := Real.exp_pos _
  have hα_pos : 0 < α := by positivity
  have hunif_prob : IsProbabilityMeasure unifBox :=
    isProbabilityMeasure_normalizedDensityMeasure
      (by simpa using hV_pos) (by simpa using hV_ne_top)
  refine ⟨hα_pos, isDoeblinMinorized_iff.mpr ⟨hα_pos.le, hunif_prob, fun x B hB ↦ ?_⟩⟩
  have hacc_ge : ∀ y : BoxState l u,
      ENNReal.ofReal (Real.exp (-Δ / T)) ≤ ENNReal.ofReal (acceptProb F T x y) := fun y ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hFx_min : boxMinVal F ≤ F x := boxMinVal_le hF x
    have hFy_max : F y ≤ boxMaxVal F := le_boxMaxVal hF y
    have hmin_ge : -Δ ≤ min 0 (F x - F y) := le_min (neg_nonpos.mpr hΔ_nn) (by linarith)
    calc -Δ / T = (1 / T) * (-Δ) := by ring
      _ ≤ (1 / T) * min 0 (F x - F y) :=
          mul_le_mul_of_nonneg_left hmin_ge (one_div_nonneg.mpr hT.le)
  have hstep : ENNReal.ofReal (c₀ * Real.exp (-Δ / T)) * volumeBox l u B ≤
      saKernel F σ T x B := by
    rw [saKernel_apply' hF.measurable hlu hσ hT x hB]
    refine le_trans ?_ le_self_add
    calc ENNReal.ofReal (c₀ * Real.exp (-Δ / T)) * volumeBox l u B
      _ = ∫⁻ _ in B, ENNReal.ofReal (c₀ * Real.exp (-Δ / T)) ∂(volumeBox l u) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
            ∂(volumeBox l u) := by
          have hm_int : Measurable fun y ↦
              ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y :=
            ((measurable_uncurry_acceptProb hF.measurable T).comp
              (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul
              (measurable_foldedGaussianDensity l u σ x)
          refine setLIntegral_mono_ae hm_int.aemeasurable (ae_of_all _ fun y _ ↦ ?_)
          rw [mul_comm c₀ _, ENNReal.ofReal_mul hexp_pos.le]
          exact mul_le_mul' (hacc_ge y) (hc₀_le x y)
  have hnorm_eq : ENNReal.ofReal α * unifBox B =
      ENNReal.ofReal (c₀ * Real.exp (-Δ / T)) * volumeBox l u B := by
    have hunif_B : unifBox B = (volumeBox l u Set.univ)⁻¹ * volumeBox l u B := by
      dsimp only [unifBox]
      rw [normalizedDensityMeasure_apply _ _ hB, lintegral_one, setLIntegral_one]
    rw [hunif_B, ← mul_assoc]
    congr 1
    rw [show α = (c₀ * Real.exp (-Δ / T)) * (volumeBox l u Set.univ).toReal by dsimp [α]; ring,
      ENNReal.ofReal_mul (mul_nonneg hc₀_pos.le hexp_pos.le), ENNReal.ofReal_toReal hV_ne_top,
      mul_assoc, ENNReal.mul_inv_cancel hV_pos.ne' hV_ne_top, mul_one]
  rwa [hnorm_eq]

/-- **Repaired Theorem 1, Part 2 (Logarithmic Cooling)**: for any continuous objective `F` on a
nondegenerate hypercube `BoxState l u`, any positive proposal variance `σ ≠ 0`, any initial
probability distribution `μ₀`, and any logarithmic temperature schedule $T_i = c / \log(i + 2)$
with $c > \mathcal{F}_{\max} - \mathcal{F}_{\min}$, the simulated annealing marginals track the
instantaneous Boltzmann equilibrium measures in total variation:
$$\lim_{i \to \infty} \lVert \mu_i - \pi_i \rVert_{\mathrm{TV}} = 0.$$ -/
theorem tendsto_tvDist_saMarginal_log {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {c : ℝ} (hc : boxMaxVal F - boxMinVal F < c) :
    let T : ℕ → ℝ := fun i ↦ c / Real.log ((i : ℝ) + 2)
    Tendsto (fun i ↦ tvDist (saMarginal μ₀ F σ T i) (boltzmannTarget F (T i)))
      atTop (𝓝 0) := by
  intro T
  have hle : ∀ j, l j ≤ u j := fun j ↦ (hlu j).le
  have : Nonempty (BoxState l u) := nonempty_boxState hle
  set Δ : ℝ := boxMaxVal F - boxMinVal F
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (boxMinVal_le_boxMaxVal hle hF)
  have hc_pos : 0 < c := hΔ_nn.trans_lt hc
  have hlog_pos : ∀ i : ℕ, 0 < Real.log ((i : ℝ) + 2) := fun i ↦
    Real.log_pos (by linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity])
  have hT_pos : ∀ i : ℕ, 0 < T i := fun i ↦ div_pos hc_pos (hlog_pos i)
  have : ∀ i, IsMarkovKernel (saKernel F σ (T i)) :=
    fun i ↦ isMarkovKernel_saKernel hF.measurable hlu hσ (T i)
  let π : ℕ → Measure (BoxState l u) := fun i ↦ boltzmannTarget F (T i)
  have : ∀ i, IsProbabilityMeasure (π i) := fun i ↦
    isProbabilityMeasure_boltzmannTarget hlu hF (T i)
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_le_foldedGaussianDensity hlu hσ
  have hV_pos : 0 < volumeBox l u Set.univ := volumeBox_univ_pos hlu
  have hV_ne_top : volumeBox l u Set.univ ≠ ⊤ := measure_ne_top (volumeBox l u) Set.univ
  have hV_real_pos : 0 < (volumeBox l u Set.univ).toReal :=
    ENNReal.toReal_pos hV_pos.ne' hV_ne_top
  let p₀ : ℝ := c₀ * (volumeBox l u Set.univ).toReal
  have hp₀_pos : 0 < p₀ := mul_pos hc₀_pos hV_real_pos
  let unifBox := ProbabilityTheory.normalizedDensityMeasure (volumeBox l u) (fun _ ↦ 1)
  let α : ℕ → ℝ := fun i ↦ p₀ * Real.exp (-Δ / T i)
  have hα_form : ∀ i : ℕ, α i = p₀ * ((i : ℝ) + 2) ^ (-(Δ / c)) := fun i ↦ by
    dsimp only [α, T]
    have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    rw [Real.rpow_def_of_pos hi2]
    congr 2
    field_simp [hc_pos.ne']
  have hdoeb : ∀ i : ℕ, ∃ ν : Measure (BoxState l u),
      ProbabilityTheory.IsDoeblinMinorized (saKernel F σ (T i)) (α i) ν := fun i ↦
    ⟨unifBox, (saKernel_isDoeblinMinorized_uniform hlu hF hσ hc₀_pos hc₀_le (hT_pos i)).2⟩
  have hα_pos : ∀ i : ℕ, 0 < α i := fun i ↦
    (saKernel_isDoeblinMinorized_uniform hlu hF hσ hc₀_pos hc₀_le (hT_pos i)).1
  have hα_ns : ¬ Summable α := by
    intro hsum
    have hdiv : Summable (fun i : ℕ ↦ ((i : ℝ) + 2)⁻¹) := by
      have hscaled : Summable (fun i : ℕ ↦ p₀⁻¹ * α i) := hsum.mul_left p₀⁻¹
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hscaled
      rw [hα_form i, ← mul_assoc, inv_mul_cancel₀ hp₀_pos.ne', one_mul]
      have hi2 : (1 : ℝ) ≤ (i : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
      have hexp : (-1 : ℝ) ≤ -(Δ / c) := by
        rw [neg_le_neg_iff, div_le_one hc_pos]
        exact hc.le
      simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hi2 hexp
    have hnat : Summable (fun i : ℕ ↦ ((i : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 2]
      exact hdiv.congr fun i ↦ by push_cast; ring_nf
    exact Real.not_summable_natCast_inv hnat
  have hπ_drift : ∀ i : ℕ, tvDist (π i) (π (i + 1)) ≤ 2 * Δ / c * ((i : ℝ) + 2)⁻¹ := fun i ↦ by
    have hβ₁ : 0 ≤ 1 / T i := (one_div_pos.mpr (hT_pos i)).le
    have hβ₂ : 0 ≤ 1 / T (i + 1) := (one_div_pos.mpr (hT_pos (i + 1))).le
    have hbound := tvDist_normalizedDensityMeasure_exp_neg_le_of_bounds hV_pos hF.measurable
      (boxMinVal_le hF) (le_boxMaxVal hF) hβ₁ hβ₂
    have hmonoT : 1 / T i ≤ 1 / T (i + 1) := by
      dsimp only [T]
      rw [one_div_div, one_div_div]
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hc_pos.le
      push_cast
      linarith
    have hlog_step :
        Real.log (((i : ℝ) + 1) + 2) - Real.log ((i : ℝ) + 2) ≤ ((i : ℝ) + 2)⁻¹ := by
      have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hdiv_pos : (0 : ℝ) < (((i : ℝ) + 1) + 2) / ((i : ℝ) + 2) := by positivity
      rw [← Real.log_div (by positivity) hi2.ne']
      calc Real.log ((((i : ℝ) + 1) + 2) / ((i : ℝ) + 2))
        _ ≤ (((i : ℝ) + 1) + 2) / ((i : ℝ) + 2) - 1 := Real.log_le_sub_one_of_pos hdiv_pos
        _ = ((i : ℝ) + 2)⁻¹ := by field_simp [hi2.ne']; ring
    have hdiff : |1 / T (i + 1) - 1 / T i| ≤ ((i : ℝ) + 2)⁻¹ / c := by
      rw [abs_of_nonneg (sub_nonneg.mpr hmonoT)]
      dsimp only [T]
      rw [one_div_div, one_div_div, ← sub_div]
      push_cast
      exact div_le_div_of_nonneg_right hlog_step hc_pos.le
    calc tvDist (π i) (π (i + 1))
      _ ≤ 2 * |1 / T (i + 1) - 1 / T i| * Δ := hbound
      _ ≤ 2 * (((i : ℝ) + 2)⁻¹ / c) * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff zero_le_two) hΔ_nn
      _ = 2 * Δ / c * ((i : ℝ) + 2)⁻¹ := by ring
  have hdiv_tendsto : Tendsto (fun i ↦ tvDist (π i) (π (i + 1)) / α i) atTop (𝓝 0) := by
    let C : ℝ := 2 * Δ / (c * p₀)
    have hle_div : ∀ i : ℕ, tvDist (π i) (π (i + 1)) / α i ≤
        C * ((i : ℝ) + 2) ^ (-(1 - Δ / c)) := fun i ↦ by
      have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      calc tvDist (π i) (π (i + 1)) / α i
        _ ≤ (2 * Δ / c * ((i : ℝ) + 2)⁻¹) / (p₀ * ((i : ℝ) + 2) ^ (-(Δ / c))) := by
            rw [hα_form i]
            exact div_le_div_of_nonneg_right (hπ_drift i)
              (mul_nonneg hp₀_pos.le (Real.rpow_nonneg hi2.le _))
        _ = C * (((i : ℝ) + 2) ^ (-1 : ℝ) * ((i : ℝ) + 2) ^ (Δ / c)) := by
            rw [Real.rpow_neg_one, Real.rpow_neg hi2.le, div_eq_mul_inv, mul_inv, inv_inv]
            dsimp only [C]
            ring
        _ = C * ((i : ℝ) + 2) ^ (-(1 - Δ / c)) := by
            rw [← Real.rpow_add hi2]
            congr 2
            ring
    have hq_pos : 0 < 1 - Δ / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hc)
    have hlim_rhs : Tendsto (fun i : ℕ ↦ C * ((i : ℝ) + 2) ^ (-(1 - Δ / c))) atTop (𝓝 0) := by
      have hcast : Tendsto (fun i : ℕ ↦ (i : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
      simpa only [Function.comp_apply, mul_zero] using
        ((_root_.tendsto_rpow_neg_atTop hq_pos).comp hcast).const_mul C
    exact squeeze_zero (fun i ↦ div_nonneg tvDist_nonneg (hα_pos i).le) hle_div hlim_rhs
  simp_rw [saMarginal_def]
  exact tendsto_tvDist_inhomMarginal_of_tendsto_div μ₀ (fun i ↦ saKernel F σ (T i)) π
    (fun i ↦ invariant_saKernel_boltzmannTarget hlu hF.measurable hσ (T i))
    hdoeb (Eventually.of_forall hα_pos) hα_ns hdiv_tendsto

private lemma unitBox_one_boxSet_eq (r : ℝ) (hr1 : r ≤ 1) :
    let l : Fin 1 → ℝ := fun _ ↦ 0
    let u : Fin 1 → ℝ := fun _ ↦ 1
    (Subtype.val '' {x : BoxState l u | x.1 0 ≤ r}) = boxSet (fun _ ↦ 0) (fun _ ↦ r) := by
  intro l u
  ext y
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_boxSet_iff, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨hy, hyr⟩ j
    fin_cases j
    exact ⟨(hy 0).1, hyr⟩
  · intro hy
    exact ⟨fun j ↦ ⟨(hy j).1, (hy j).2.trans hr1⟩, (hy 0).2⟩

private lemma saKernel_step_prob_le {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Measurable F) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℝ} (hT : 0 < T)
    {C₀ : ℝ}
    (hC₀ : ∀ x z : BoxState l u, foldedGaussianDensity l u σ x z ≤ ENNReal.ofReal C₀)
    (μ : Measure (BoxState l u)) [IsProbabilityMeasure μ]
    {A : Set (BoxState l u)} (hA : MeasurableSet A) :
    (saKernel F σ T ∘ₘ μ) A ≤ μ A + ENNReal.ofReal C₀ * volumeBox l u A := by
  have : IsMarkovKernel (saKernel F σ T) := isMarkovKernel_saKernel hF hlu hσ T
  rw [Measure.bind_apply hA (saKernel F σ T).aemeasurable]
  have hpt : ∀ x : BoxState l u,
      saKernel F σ T x A ≤ A.indicator 1 x + ENNReal.ofReal C₀ * volumeBox l u A := fun x ↦ by
    rw [saKernel_apply' hF hlu hσ hT x hA]
    have hacc_le :
        (∫⁻ y in A, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
            ∂(volumeBox l u)) ≤ ENNReal.ofReal C₀ * volumeBox l u A := by
      calc (∫⁻ y in A, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
              ∂(volumeBox l u))
        _ ≤ ∫⁻ _ in A, 1 * ENNReal.ofReal C₀ ∂(volumeBox l u) :=
            setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y _ ↦
              mul_le_mul' (ENNReal.ofReal_le_one.mpr (acceptProb_le_one F hT.le x y)) (hC₀ x y))
        _ = ENNReal.ofReal C₀ * volumeBox l u A := by rw [one_mul, setLIntegral_const]
    have hrej_le :
        A.indicator 1 x *
            (1 - ∫⁻ y, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
              ∂(volumeBox l u)) ≤ A.indicator 1 x := by
      calc A.indicator 1 x *
            (1 - ∫⁻ y, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
              ∂(volumeBox l u))
        _ ≤ A.indicator 1 x * 1 := mul_le_mul' le_rfl tsub_le_self
        _ = A.indicator 1 x := mul_one _
    rw [add_comm (A.indicator 1 x)]
    exact add_le_add hacc_le hrej_le
  calc ∫⁻ x, saKernel F σ T x A ∂μ
    _ ≤ ∫⁻ x, (A.indicator 1 x + ENNReal.ofReal C₀ * volumeBox l u A) ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, A.indicator 1 x ∂μ) + ∫⁻ _, ENNReal.ofReal C₀ * volumeBox l u A ∂μ :=
        lintegral_add_right _ measurable_const
    _ = μ A + ENNReal.ofReal C₀ * volumeBox l u A := by
        rw [lintegral_indicator_one hA, lintegral_const, measure_univ, mul_one]

private lemma saMarginal_measure_le {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Measurable F) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ → ℝ}
    (hT : ∀ i, 0 < T i) {C₀ : ℝ}
    (hC₀ : ∀ x z : BoxState l u, foldedGaussianDensity l u σ x z ≤ ENNReal.ofReal C₀)
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {A : Set (BoxState l u)} (hA : MeasurableSet A) (n : ℕ) :
    saMarginal μ₀ F σ T n A ≤ μ₀ A + (n : ℝ≥0∞) * (ENNReal.ofReal C₀ * volumeBox l u A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : IsProbabilityMeasure (saMarginal μ₀ F σ T n) :=
      isProbabilityMeasure_saMarginal μ₀ F hF hlu hσ T n
    rw [saMarginal_succ]
    calc (saKernel F σ (T n) ∘ₘ saMarginal μ₀ F σ T n) A
      _ ≤ saMarginal μ₀ F σ T n A + ENNReal.ofReal C₀ * volumeBox l u A :=
          saKernel_step_prob_le hlu hF hσ (hT n) hC₀ _ hA
      _ ≤ (μ₀ A + (n : ℝ≥0∞) * (ENNReal.ofReal C₀ * volumeBox l u A)) +
            ENNReal.ofReal C₀ * volumeBox l u A := add_le_add_left ih _
      _ = μ₀ A + (((n : ℝ≥0∞) + 1) * (ENNReal.ofReal C₀ * volumeBox l u A)) := by
          have hadd : (n : ℝ≥0∞) * (ENNReal.ofReal C₀ * volumeBox l u A) +
              ENNReal.ofReal C₀ * volumeBox l u A =
              ((n : ℝ≥0∞) + 1) * (ENNReal.ofReal C₀ * volumeBox l u A) := by
            rw [add_mul, one_mul]
          rw [add_assoc, hadd]
      _ = μ₀ A + ((↑(n + 1) : ℝ≥0∞) * (ENNReal.ofReal C₀ * volumeBox l u A)) := by
          push_cast; rfl

private lemma tendsto_natCast_mul_rpow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) := by
  have hb : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hlim :=
    (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log r) hb).comp
      tendsto_natCast_atTop_atTop
  refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, Real.rpow_one]
  congr 1
  rw [neg_neg, Real.exp_mul, Real.exp_log hr0, Real.rpow_natCast]

/-- **Counterexample refuting Theorem 1, Part 2 (`\eqref{resul2}`) for geometric cooling**:
on the concrete 1-dimensional ReLU ResNet `unitBoxIdentityResNet 1` over $[0, 1]$ with proposal
variance $\sigma = 1$ and Dirac initialization $\mu_0 = \delta_1$, for **every** geometric
temperature schedule $T_i = T_0 \delta^i$ ($T_0 > 0$, $0 < \delta < 1$), the marginal total
variation distance $\lVert \mu_i - \pi_i \rVert_{\mathrm{TV}}$ fails to converge to $0$. -/
theorem exists_geomCooling_not_tendsto_tvDist_saMarginal :
    let l : Fin 1 → ℝ := fun _ ↦ 0
    let u : Fin 1 → ℝ := fun _ ↦ 1
    let F : BoxState l u → ℝ := (unitBoxIdentityResNet 1).evalOnBox relu
    let σ : ℝ≥0 := 1
    let x₁ : BoxState l u :=
      ⟨WithLp.toLp 2 (fun _ ↦ 1), (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
    let μ₀ : Measure (BoxState l u) := Measure.dirac x₁
    ∀ {T₀ δ : ℝ}, 0 < T₀ → 0 < δ → δ < 1 →
      let T : ℕ → ℝ := fun i ↦ T₀ * δ ^ i
      ¬ Tendsto (fun i ↦ tvDist (saMarginal μ₀ F σ T i) (boltzmannTarget F (T i)))
        atTop (𝓝 0) := by
  intro l u F σ x₁ μ₀ T₀ δ hT₀ hδ0 hδ1 T htend
  have hlu : ∀ j : Fin 1, l j < u j := fun _ ↦ zero_lt_one
  have hσ : σ ≠ 0 := one_ne_zero
  have hF_cont : Continuous F := (unitBoxIdentityResNet 1).continuous_evalOnBox continuous_relu l u
  have hF_eval : ∀ x : BoxState l u, F x = x.1 0 := fun x ↦ by
    dsimp only [F]
    rw [ResNet.evalOnBox_def, unitBoxIdentityResNet_eval]
  have hT_pos : ∀ i : ℕ, 0 < T i := fun i ↦ mul_pos hT₀ (pow_pos hδ0 i)
  have hT_lim : Tendsto T atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).const_mul T₀
  obtain ⟨C₀, hC₀_pos, hC₀_le⟩ := exists_foldedGaussianDensity_le hlu hσ
  have hm0 : Measurable (fun x : BoxState l u ↦ x.1 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).measurable
  let r : ℕ → ℝ := fun i ↦ min (1 / 2) (Real.sqrt (T i))
  let A : ℕ → Set (BoxState l u) := fun i ↦ {x | x.1 0 ≤ r i}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ measurableSet_le hm0 measurable_const
  have hr_pos : ∀ i, 0 < r i := fun i ↦ lt_min (by norm_num) (Real.sqrt_pos.mpr (hT_pos i))
  have hr_half : ∀ i, r i ≤ 1 / 2 := fun i ↦ min_le_left _ _
  have hμ₀_A : ∀ i, μ₀ (A i) = 0 := fun i ↦ by
    rw [Measure.dirac_apply' x₁ (hA_meas i), Set.indicator_of_notMem]
    simp only [A, mem_ofPred_eq, not_le]
    have hx₁0 : x₁.1 0 = 1 := rfl
    linarith [hr_half i]
  have hvol_A : ∀ i, volumeBox l u (A i) = ENNReal.ofReal (r i) := fun i ↦ by
    rw [volumeBox_apply, unitBox_one_boxSet_eq (r i) ((hr_half i).trans (by norm_num)),
      volume_boxSet, Fin.prod_univ_one, sub_zero]
  have hsq_pow : ∀ i : ℕ, Real.sqrt (δ ^ i) = (Real.sqrt δ) ^ i := fun i ↦ by
    induction i with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hδ0.le k), ih]
  have hμ_bound : ∀ i : ℕ, (saMarginal μ₀ F σ T i).real (A i) ≤
      (i : ℝ) * C₀ * Real.sqrt T₀ * (Real.sqrt δ) ^ i := fun i ↦ by
    have henn := saMarginal_measure_le hlu hF_cont.measurable hσ hT_pos hC₀_le μ₀ (hA_meas i) i
    rw [hμ₀_A i, zero_add, hvol_A i] at henn
    have hne : (i : ℝ≥0∞) * (ENNReal.ofReal C₀ * ENNReal.ofReal (r i)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top i)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have htr := ENNReal.toReal_mono hne henn
    rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC₀_pos.le, ENNReal.toReal_ofReal (hr_pos i).le] at htr
    have hr_le : r i ≤ Real.sqrt T₀ * (Real.sqrt δ) ^ i := by
      calc r i ≤ Real.sqrt (T i) := min_le_right _ _
        _ = Real.sqrt (T₀ * δ ^ i) := rfl
        _ = Real.sqrt T₀ * Real.sqrt (δ ^ i) := Real.sqrt_mul hT₀.le _
        _ = Real.sqrt T₀ * (Real.sqrt δ) ^ i := by rw [hsq_pow]
    calc (saMarginal μ₀ F σ T i).real (A i)
      _ ≤ (i : ℝ) * (C₀ * r i) := htr
      _ ≤ (i : ℝ) * (C₀ * (Real.sqrt T₀ * (Real.sqrt δ) ^ i)) := by gcongr
      _ = (i : ℝ) * C₀ * Real.sqrt T₀ * (Real.sqrt δ) ^ i := by ring
  have hμ_tendsto : Tendsto (fun i ↦ (saMarginal μ₀ F σ T i).real (A i)) atTop (𝓝 0) := by
    have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have hsq_lt1 : Real.sqrt δ < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hδ1)
    have hrhs : Tendsto (fun i : ℕ ↦ (i : ℝ) * C₀ * Real.sqrt T₀ * (Real.sqrt δ) ^ i) atTop
        (𝓝 0) := by
      have hcore := tendsto_natCast_mul_rpow_zero hsq_pos hsq_lt1
      have hmul : Tendsto (fun i : ℕ ↦ (C₀ * Real.sqrt T₀) * ((i : ℝ) * (Real.sqrt δ) ^ i))
          atTop (𝓝 ((C₀ * Real.sqrt T₀) * 0)) := hcore.const_mul (C₀ * Real.sqrt T₀)
      simpa only [mul_zero] using hmul.congr fun i ↦ by ring
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hμ_bound hrhs
  have hπ_compl_le : ∀ i : ℕ,
      (boltzmannTarget F (T i)).real (A i)ᶜ ≤ (2 / r i) * Real.exp (-r i / (2 * T i)) := fun i ↦ by
    let B : Set (BoxState l u) := {x | x.1 0 ≤ r i / 2}
    have hB_meas : MeasurableSet B := measurableSet_le hm0 measurable_const
    have hvol_B : volumeBox l u B = ENNReal.ofReal (r i / 2) := by
      rw [volumeBox_apply, unitBox_one_boxSet_eq (r i / 2) (by linarith [hr_half i]),
        volume_boxSet, Fin.prod_univ_one, sub_zero]
    let w : BoxState l u → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-(1 / T i) * F y))
    have hnum_le :
        ∫⁻ y in (A i)ᶜ, w y ∂(volumeBox l u) ≤ ENNReal.ofReal (Real.exp (-r i / T i)) := by
      calc ∫⁻ y in (A i)ᶜ, w y ∂(volumeBox l u)
        _ ≤ ∫⁻ _ in (A i)ᶜ, ENNReal.ofReal (Real.exp (-r i / T i)) ∂(volumeBox l u) := by
            refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_)
            have hy_gt : r i < y.1 0 := not_le.mp hy
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            rw [hF_eval y]
            have hinv : 0 ≤ (T i)⁻¹ := (inv_pos.mpr (hT_pos i)).le
            calc -(1 / T i) * y.1 0 = -(y.1 0 * (T i)⁻¹) := by ring
              _ ≤ -(r i * (T i)⁻¹) := neg_le_neg (mul_le_mul_of_nonneg_right hy_gt.le hinv)
              _ = -r i / T i := by ring
        _ = ENNReal.ofReal (Real.exp (-r i / T i)) * volumeBox l u (A i)ᶜ := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp (-r i / T i)) * volumeBox l u Set.univ :=
            mul_le_mul' le_rfl (measure_mono (subset_univ _))
        _ = ENNReal.ofReal (Real.exp (-r i / T i)) := by
            rw [volumeBox_univ, Fin.prod_univ_one, sub_zero, ENNReal.ofReal_one, mul_one]
    have hden_ge : ENNReal.ofReal (Real.exp (-r i / (2 * T i)) * (r i / 2)) ≤
        ∫⁻ y, w y ∂(volumeBox l u) := by
      calc ENNReal.ofReal (Real.exp (-r i / (2 * T i)) * (r i / 2))
        _ = ENNReal.ofReal (Real.exp (-r i / (2 * T i))) * volumeBox l u B := by
            rw [hvol_B, ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ = ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-r i / (2 * T i))) ∂(volumeBox l u) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in B, w y ∂(volumeBox l u) := by
            refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_)
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            rw [hF_eval y]
            have hinv : 0 ≤ (T i)⁻¹ := (inv_pos.mpr (hT_pos i)).le
            have hy_le : y.1 0 ≤ r i / 2 := hy
            calc -r i / (2 * T i) = -(r i / 2 * (T i)⁻¹) := by ring
              _ ≤ -(y.1 0 * (T i)⁻¹) := neg_le_neg (mul_le_mul_of_nonneg_right hy_le hinv)
              _ = -(1 / T i) * y.1 0 := by ring
        _ ≤ ∫⁻ y, w y ∂(volumeBox l u) := setLIntegral_le_lintegral _ _
    have hpi_enn : (boltzmannTarget F (T i)) (A i)ᶜ ≤
        ENNReal.ofReal ((2 / r i) * Real.exp (-r i / (2 * T i))) := by
      rw [boltzmannTarget_def, normalizedDensityMeasure_apply _ _ (hA_meas i).compl]
      calc (∫⁻ y, w y ∂(volumeBox l u))⁻¹ * ∫⁻ y in (A i)ᶜ, w y ∂(volumeBox l u)
        _ ≤ (ENNReal.ofReal (Real.exp (-r i / (2 * T i)) * (r i / 2)))⁻¹ *
              ENNReal.ofReal (Real.exp (-r i / T i)) :=
            mul_le_mul' (ENNReal.inv_le_inv.mpr hden_ge) hnum_le
        _ = ENNReal.ofReal ((2 / r i) * Real.exp (-r i / (2 * T i))) := by
            rw [← ENNReal.ofReal_inv_of_pos (mul_pos (Real.exp_pos _) (half_pos (hr_pos i))),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos (Real.exp_pos _)
                (half_pos (hr_pos i))).le)]
            congr 1
            have hexp_ratio :
                Real.exp (-r i / T i) / Real.exp (-r i / (2 * T i)) =
                  Real.exp (-r i / (2 * T i)) := by
              rw [← Real.exp_sub]
              congr 1
              field_simp [(hT_pos i).ne']
              ring
            calc (Real.exp (-r i / (2 * T i)) * (r i / 2))⁻¹ * Real.exp (-r i / T i)
              _ = (2 / r i) * (Real.exp (-r i / T i) / Real.exp (-r i / (2 * T i))) := by
                  field_simp [(hr_pos i).ne', (Real.exp_pos _).ne']
              _ = (2 / r i) * Real.exp (-r i / (2 * T i)) := by rw [hexp_ratio]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpi_enn
    rwa [← measureReal_def,
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg zero_le_two (hr_pos i).le)
        (Real.exp_pos _).le)] at htr
  have hpi_compl_tendsto :
      Tendsto (fun i ↦ (boltzmannTarget F (T i)).real (A i)ᶜ) atTop (𝓝 0) := by
    have hsqrt_tendsto : Tendsto (fun i ↦ Real.sqrt (T i)) atTop (𝓝 0) := by
      have h0 : Tendsto ((fun x ↦ Real.sqrt x) ∘ T) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hT_lim
      exact h0
    have hsqrt_le : ∀ᶠ i in atTop, Real.sqrt (T i) ≤ 1 / 2 :=
      hsqrt_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hu_top : Tendsto (fun i ↦ (Real.sqrt (T i))⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hsqrt_tendsto (Eventually.of_forall fun i ↦ Real.sqrt_pos.mpr (hT_pos i))
    have hlim_u :
        Tendsto (fun i ↦ 2 * ((Real.sqrt (T i))⁻¹ ^ (1 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (T i))⁻¹))) atTop (𝓝 0) := by
      have hcore :=
        (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2) (by norm_num)).comp hu_top
      have h2 := hcore.const_mul 2
      rw [mul_zero] at h2
      exact h2
    have hev_le : ∀ᶠ i in atTop, (boltzmannTarget F (T i)).real (A i)ᶜ ≤
        2 * ((Real.sqrt (T i))⁻¹ ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (T i))⁻¹)) := by
      filter_upwards [hsqrt_le] with i hi
      have hr_eq : r i = Real.sqrt (T i) := min_eq_right hi
      have h1 := hπ_compl_le i
      rw [hr_eq] at h1
      refine h1.trans_eq ?_
      rw [Real.rpow_one]
      have hTi_sq : (Real.sqrt (T i)) ^ 2 = T i := Real.sq_sqrt (hT_pos i).le
      have hspos : Real.sqrt (T i) ≠ 0 := (Real.sqrt_pos.mpr (hT_pos i)).ne'
      calc (2 / Real.sqrt (T i)) * Real.exp (-Real.sqrt (T i) / (2 * T i))
        _ = 2 * (Real.sqrt (T i))⁻¹ * Real.exp (-Real.sqrt (T i) / (2 * Real.sqrt (T i) ^ 2)) := by
            rw [hTi_sq, div_eq_mul_inv]
        _ = 2 * ((Real.sqrt (T i))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (T i))⁻¹)) := by
            rw [mul_assoc]
            congr 3
            field_simp [hspos]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_u
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le
  have hpi_tendsto : Tendsto (fun i ↦ (boltzmannTarget F (T i)).real (A i)) atTop (𝓝 1) := by
    have : ∀ i, IsProbabilityMeasure (boltzmannTarget F (T i)) := fun i ↦
      isProbabilityMeasure_boltzmannTarget hlu hF_cont (T i)
    have hsplit : ∀ i : ℕ, (boltzmannTarget F (T i)).real (A i) =
        1 - (boltzmannTarget F (T i)).real (A i)ᶜ := fun i ↦ by
      rw [measureReal_compl (hA_meas i), probReal_univ, sub_sub_cancel]
    simp_rw [hsplit]
    simpa only [sub_zero] using tendsto_const_nhds.sub hpi_compl_tendsto
  have hdiff_tendsto : Tendsto (fun i ↦
      |(saMarginal μ₀ F σ T i).real (A i) - (boltzmannTarget F (T i)).real (A i)|)
      atTop (𝓝 1) := by
    simpa only [zero_sub, abs_neg, abs_one] using (hμ_tendsto.sub hpi_tendsto).abs
  have hge_half : ∀ᶠ i in atTop,
      (1 / 2 : ℝ) ≤ tvDist (saMarginal μ₀ F σ T i) (boltzmannTarget F (T i)) := by
    filter_upwards [hdiff_tendsto.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with i hi
    have : IsProbabilityMeasure (saMarginal μ₀ F σ T i) :=
      isProbabilityMeasure_saMarginal μ₀ F hF_cont.measurable hlu hσ T i
    have : IsProbabilityMeasure (boltzmannTarget F (T i)) :=
      isProbabilityMeasure_boltzmannTarget hlu hF_cont (T i)
    exact hi.trans (abs_measureReal_sub_le_tvDist (hA_meas i))
  have hev_lt : ∀ᶠ i in atTop,
      tvDist (saMarginal μ₀ F σ T i) (boltzmannTarget F (T i)) < (1 / 2 : ℝ) :=
    htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨i, hi1, hi2⟩ := (hge_half.and hev_lt).exists
  linarith

end TotalVariationConvergenceAndCounterexample

end Papers.arxiv_2407_02700
