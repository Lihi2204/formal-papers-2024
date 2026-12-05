module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Austin Brown, "A non-asymptotic error analysis for parallel Monte Carlo estimation from many short
Markov chains", arXiv:2401.17963, https://arxiv.org/abs/2401.17963. Original paper copyright (c)
2024 Austin Brown, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Filtration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Many-Short-Chains Monte Carlo Estimator, Return-Time Kernel, and Drift Conditions

Foundational constructions for the many-short-chains Monte Carlo (MSC) estimator, its joint
probability law, return-time path sums and conditional return kernel operator $\mathcal{K}_C$, and
additive and multiplicative drift conditions with their sublevel sets and error-bound constants.

## Main declarations

* `Papers.arxiv_2401_17963.rawSelfNormWeight`, `Papers.arxiv_2401_17963.selfNormWeight`,
  `Papers.arxiv_2401_17963.selfNormInitMeasure`, `Papers.arxiv_2401_17963.selfNormInitKernel`,
  `Papers.arxiv_2401_17963.integral_selfNormInitMeasure`,
  `Papers.arxiv_2401_17963.integral_selfNormInitKernel`,
  `Papers.arxiv_2401_17963.ae_sum_weight_pos`.
* `Papers.arxiv_2401_17963.piFinKernel`, `Papers.arxiv_2401_17963.piFinKernel_apply`,
  `Papers.arxiv_2401_17963.mscChainsKernel`, `Papers.arxiv_2401_17963.mscJointMeasure`,
  `Papers.arxiv_2401_17963.mscJointMeasure_fst`,
  `Papers.arxiv_2401_17963.integral_mscJointMeasure`,
  `Papers.arxiv_2401_17963.mscJointMeasure_map_chain`,
  `Papers.arxiv_2401_17963.condExp_fst_mscJointMeasure`.
* `Papers.arxiv_2401_17963.firstReturnTime`, `Papers.arxiv_2401_17963.pathReturnSumUpTo`,
  `Papers.arxiv_2401_17963.pathReturnSum`, `Papers.arxiv_2401_17963.tendsto_pathReturnSumUpTo`,
  `Papers.arxiv_2401_17963.tendsto_pathReturnSumUpTo_of_summable`,
  `Papers.arxiv_2401_17963.tendsto_ofReal_pathReturnSumUpTo_of_nonneg`,
  `Papers.arxiv_2401_17963.mscEstimator`, `Papers.arxiv_2401_17963.mscJointEstimator`,
  `Papers.arxiv_2401_17963.returnKernelOp`, `Papers.arxiv_2401_17963.measurable_returnKernelOp`.
* `Papers.arxiv_2401_17963.DriftCondition`, `Papers.arxiv_2401_17963.MultDriftCondition`,
  `Papers.arxiv_2401_17963.driftSublevelSet`, `Papers.arxiv_2401_17963.gammaR`,
  `Papers.arxiv_2401_17963.driftBiasConst`, `Papers.arxiv_2401_17963.multDriftConst`.

## Source correspondence

* Section 2: `rawSelfNormWeight`, `selfNormWeight`,
  `selfNormInitMeasure`, `selfNormInitKernel`, `piFinKernel`, `mscChainsKernel`, `mscJointMeasure`,
  `firstReturnTime`, `pathReturnSumUpTo`, `pathReturnSum`, `mscEstimator`, `mscJointEstimator`.
* Section 3: `DriftCondition`, `driftSublevelSet`, `returnKernelOp`, `gammaR`,
  `driftBiasConst`.
* Section 4: `MultDriftCondition`, `multDriftConst`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
attribute [local instance 10] Classical.propDecidable
open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2401_17963

/-! ### 1. Self-normalized importance sampling and initial distribution -/
section SelfNormInit
variable {X : Type*} {N : ℕ}

/-- Raw self-normalized importance weight $w(y_i) / \sum_{j=1}^N w(y_j)$. -/
def rawSelfNormWeight (w : X → ℝ) (y : Fin N → X) (i : Fin N) : ℝ := w (y i) / ∑ j : Fin N, w (y j)
lemma rawSelfNormWeight_def (w : X → ℝ) (y : Fin N → X) (i : Fin N) :
    rawSelfNormWeight w y i = w (y i) / ∑ j : Fin N, w (y j) := rfl
lemma rawSelfNormWeight_nonneg {w : X → ℝ} {y : Fin N → X} (hw : ∀ j, 0 ≤ w (y j)) (i : Fin N) :
    0 ≤ rawSelfNormWeight w y i := div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hw j)
lemma sum_rawSelfNormWeight {w : X → ℝ} {y : Fin N → X} (hpos : 0 < ∑ j : Fin N, w (y j)) :
    ∑ i : Fin N, rawSelfNormWeight w y i = 1 := by
  simp only [rawSelfNormWeight, ← Finset.sum_div]; exact div_self hpos.ne'

/-- Guarded self-normalized weight $w^N_y(y_i)$, equal to $N^{-1}$ when $\sum_j w(y_j) \le 0$. -/
def selfNormWeight (w : X → ℝ) (y : Fin N → X) (i : Fin N) : ℝ :=
  if 0 < ∑ j : Fin N, w (y j) then w (y i) / ∑ j : Fin N, w (y j) else (N : ℝ)⁻¹
lemma selfNormWeight_def (w : X → ℝ) (y : Fin N → X) (i : Fin N) : selfNormWeight w y i =
    if 0 < ∑ j : Fin N, w (y j) then w (y i) / ∑ j : Fin N, w (y j) else (N : ℝ)⁻¹ := rfl
@[simp, grind =] lemma selfNormWeight_of_pos {w : X → ℝ} {y : Fin N → X}
    (hpos : 0 < ∑ j : Fin N, w (y j)) (i : Fin N) :
    selfNormWeight w y i = rawSelfNormWeight w y i := by rw [selfNormWeight, ite_eq_left hpos]; rfl
lemma selfNormWeight_of_not_pos {w : X → ℝ} {y : Fin N → X} (h : ¬ 0 < ∑ j : Fin N, w (y j))
    (i : Fin N) : selfNormWeight w y i = (N : ℝ)⁻¹ := by rw [selfNormWeight, ite_eq_right h]
lemma selfNormWeight_nonneg {w : X → ℝ} {y : Fin N → X} (hw : ∀ j, 0 ≤ w (y j)) (i : Fin N) :
    0 ≤ selfNormWeight w y i := by
  rw [selfNormWeight]; split_ifs with hpos; exacts [div_nonneg (hw i) hpos.le, by positivity]
/-- For $N \neq 0$, the guarded self-normalized weights sum to $1$. -/
@[simp, grind =] lemma sum_selfNormWeight [NeZero N] {w : X → ℝ} {y : Fin N → X} :
    ∑ i : Fin N, selfNormWeight w y i = 1 := by
  by_cases hpos : 0 < ∑ j : Fin N, w (y j)
  · simp only [selfNormWeight_of_pos hpos]; exact sum_rawSelfNormWeight hpos
  · simp only [selfNormWeight_of_not_pos hpos, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))

section MeasurableX
variable [MeasurableSpace X]

lemma measurable_rawSelfNormWeight {w : X → ℝ} (hw : Measurable w) (i : Fin N) :
    Measurable (fun y : Fin N → X ↦ rawSelfNormWeight w y i) :=
  (hw.comp (measurable_pi_apply i)).div
    (Finset.measurable_sum Finset.univ fun j _ ↦ hw.comp (measurable_pi_apply j))
lemma measurable_selfNormWeight {w : X → ℝ} (hw : Measurable w) (i : Fin N) :
    Measurable (fun y : Fin N → X ↦ selfNormWeight w y i) :=
  Measurable.ite (measurableSet_lt measurable_const
    (Finset.measurable_sum Finset.univ fun j _ ↦ hw.comp (measurable_pi_apply j)))
    (measurable_rawSelfNormWeight hw i) measurable_const

/-- Empirical self-normalized initial measure $\Pi^N_y = \sum_{i=1}^N w^N_y(y_i) \delta_{y_i}$. -/
def selfNormInitMeasure (w : X → ℝ) (y : Fin N → X) : Measure X :=
  ∑ i : Fin N, ENNReal.ofReal (rawSelfNormWeight w y i) • Measure.dirac (y i)
lemma selfNormInitMeasure_def (w : X → ℝ) (y : Fin N → X) : selfNormInitMeasure w y =
    ∑ i : Fin N, ENNReal.ofReal (rawSelfNormWeight w y i) • Measure.dirac (y i) := rfl
@[simp, grind =] lemma selfNormInitMeasure_apply (w : X → ℝ) (y : Fin N → X) {s : Set X}
    (hs : MeasurableSet s) : selfNormInitMeasure w y s =
      ∑ i : Fin N, ENNReal.ofReal (rawSelfNormWeight w y i) * s.indicator 1 (y i) := by
  simp [selfNormInitMeasure, Measure.dirac_apply' _ hs]
/-- When $w \ge 0$ on $y$ with positive sum, `selfNormInitMeasure` is a probability measure. -/
lemma isProbabilityMeasure_selfNormInitMeasure {w : X → ℝ} {y : Fin N → X}
    (hw : ∀ j, 0 ≤ w (y j)) (hpos : 0 < ∑ j : Fin N, w (y j)) :
    IsProbabilityMeasure (selfNormInitMeasure w y) := by
  refine ⟨?_⟩; rw [selfNormInitMeasure_apply w y MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ rawSelfNormWeight_nonneg hw i),
    sum_rawSelfNormWeight hpos, ENNReal.ofReal_one]
/-- Bochner integral of a strongly measurable real-valued function against `selfNormInitMeasure`. -/
@[simp] lemma integral_selfNormInitMeasure {w : X → ℝ} {y : Fin N → X} {g : X → ℝ}
    (hg : StronglyMeasurable g) :
    ∫ x, g x ∂selfNormInitMeasure w y = ∑ i : Fin N, max (rawSelfNormWeight w y i) 0 * g (y i) := by
  rw [selfNormInitMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, integral_dirac' _ _ hg, smul_eq_mul, ENNReal.toReal_ofReal']
  · exact fun i _ ↦ (integrable_dirac' hg (by simp)).smul_measure ENNReal.ofReal_ne_top
lemma integral_selfNormInitMeasure_of_nonneg {w : X → ℝ} {y : Fin N → X} (hw : ∀ j, 0 ≤ w (y j))
    {g : X → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g x ∂selfNormInitMeasure w y = ∑ i : Fin N, rawSelfNormWeight w y i * g (y i) := by
  rw [integral_selfNormInitMeasure hg]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_left (rawSelfNormWeight_nonneg hw i)]

private lemma measurable_sum_ofReal_dirac {α : Type*} [MeasurableSpace α]
    {c : (Fin N → α) → Fin N → ℝ} (hc : ∀ i, Measurable fun y ↦ c y i) :
    Measurable fun y : Fin N → α ↦ ∑ i : Fin N, ENNReal.ofReal (c y i) • Measure.dirac (y i) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    exact (hc i).ennreal_ofReal.mul ((measurable_one.indicator hs).comp (measurable_pi_apply i))

/-- Self-normalized importance-sampling initial Markov kernel on $X^N$: agrees with
`selfNormInitMeasure w y` when $w \ge 0$ on $y$ and $\sum_j w(y_j) > 0$, falling back to uniform. -/
def selfNormInitKernel {w : X → ℝ} (hw : Measurable w) : Kernel (Fin N → X) X where
  toFun y := if (∀ j : Fin N, 0 ≤ w (y j)) ∧ 0 < ∑ j : Fin N, w (y j) then
      ∑ i : Fin N, ENNReal.ofReal (rawSelfNormWeight w y i) • Measure.dirac (y i)
    else ∑ i : Fin N, ENNReal.ofReal (N : ℝ)⁻¹ • Measure.dirac (y i)
  measurable' := by
    refine Measurable.ite ?_ (measurable_sum_ofReal_dirac (measurable_rawSelfNormWeight hw))
      (measurable_sum_ofReal_dirac fun _ ↦ measurable_const)
    rw [show {y : Fin N → X | (∀ j : Fin N, 0 ≤ w (y j)) ∧ 0 < ∑ j : Fin N, w (y j)} =
      (⋂ j : Fin N, {y : Fin N → X | 0 ≤ w (y j)}) ∩
        {y : Fin N → X | 0 < ∑ j : Fin N, w (y j)} by ext; simp]
    exact (MeasurableSet.iInter fun j ↦
      measurableSet_le measurable_const (hw.comp (measurable_pi_apply j))).inter
      (measurableSet_lt measurable_const
        (Finset.measurable_sum Finset.univ fun j _ ↦ hw.comp (measurable_pi_apply j)))
lemma selfNormInitKernel_def {w : X → ℝ} (hw : Measurable w) (y : Fin N → X) :
    selfNormInitKernel hw y =
      if (∀ j : Fin N, 0 ≤ w (y j)) ∧ 0 < ∑ j : Fin N, w (y j) then selfNormInitMeasure w y
      else ∑ i : Fin N, ENNReal.ofReal (N : ℝ)⁻¹ • Measure.dirac (y i) := rfl
/-- `selfNormInitKernel` is a Markov kernel for every measurable weight function $w$. -/
instance instIsMarkovKernelSelfNormInitKernel [NeZero N] {w : X → ℝ} (hw : Measurable w) :
    IsMarkovKernel (selfNormInitKernel (N := N) hw) := by
  refine ⟨fun y ↦ ?_⟩; rw [selfNormInitKernel_def]; split_ifs with h
  · exact isProbabilityMeasure_selfNormInitMeasure h.1 h.2
  · refine ⟨?_⟩
    simp only [sum_apply, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hN.ne', ENNReal.ofReal_one]
/-- When $w \ge 0$ on $y$ and $\sum_j w(y_j) > 0$, `selfNormInitKernel` equals
`selfNormInitMeasure`. -/
lemma selfNormInitKernel_eq_selfNormInitMeasure {w : X → ℝ} (hw : Measurable w)
    {y : Fin N → X} (hnonneg : ∀ j, 0 ≤ w (y j)) (hpos : 0 < ∑ j : Fin N, w (y j)) :
    selfNormInitKernel hw y = selfNormInitMeasure w y := by
  rw [selfNormInitKernel_def, ite_eq_left ⟨hnonneg, hpos⟩]
/-- If $w > 0$ holds $Q$-a.e. and $N \neq 0$, then under $Q^{\otimes N}$ we a.s. have
$w(Y_j) \ge 0$ and $\sum_{j=1}^N w(Y_j) > 0$. -/
lemma ae_sum_weight_pos [NeZero N] {Q : Measure X} [SigmaFinite Q] {w : X → ℝ}
    (hw_pos : ∀ᵐ x ∂Q, 0 < w x) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin N ↦ Q),
      (∀ j : Fin N, 0 ≤ w (y j)) ∧ 0 < ∑ j : Fin N, w (y j) := by
  filter_upwards [eventually_all.mpr fun j ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ Q) j).tendsto_ae.eventually
      hw_pos] with y hy
  exact ⟨fun j ↦ (hy j).le, Finset.sum_pos (fun j _ ↦ hy j)
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩⟩
/-- If $w > 0$ holds $Q$-a.e., `selfNormInitKernel` agrees $Q^{\otimes N}$-a.e. with
`selfNormInitMeasure`. -/
lemma ae_selfNormInitKernel_eq_selfNormInitMeasure [NeZero N] {Q : Measure X} [SigmaFinite Q]
    {w : X → ℝ} (hw : Measurable w) (hw_pos : ∀ᵐ x ∂Q, 0 < w x) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin N ↦ Q), selfNormInitKernel hw y = selfNormInitMeasure w y := by
  filter_upwards [ae_sum_weight_pos (N := N) hw_pos] with y hy
  exact selfNormInitKernel_eq_selfNormInitMeasure hw hy.1 hy.2
/-- Bochner integral of a strongly measurable function against `selfNormInitKernel`. -/
@[simp] lemma integral_selfNormInitKernel {w : X → ℝ} (hw : Measurable w)
    (y : Fin N → X) {g : X → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g x ∂selfNormInitKernel hw y =
      if (∀ j : Fin N, 0 ≤ w (y j)) ∧ 0 < ∑ j : Fin N, w (y j) then
        ∑ i : Fin N, rawSelfNormWeight w y i * g (y i)
      else ∑ i : Fin N, (N : ℝ)⁻¹ * g (y i) := by
  rw [selfNormInitKernel_def]; split_ifs with h
  · exact integral_selfNormInitMeasure_of_nonneg h.1 hg
  · rw [integral_finsetSum_measure]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, integral_dirac' _ _ hg, smul_eq_mul,
          ENNReal.toReal_ofReal (by positivity)]
    · exact fun i _ ↦ (integrable_dirac' hg (by simp)).smul_measure ENNReal.ofReal_ne_top
lemma integral_selfNormInitKernel_of_nonneg {w : X → ℝ} (hw : Measurable w)
    {y : Fin N → X} (hnonneg : ∀ j, 0 ≤ w (y j)) {g : X → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g x ∂selfNormInitKernel hw y = ∑ i : Fin N, selfNormWeight w y i * g (y i) := by
  rw [integral_selfNormInitKernel hw y hg]; by_cases hpos : 0 < ∑ j : Fin N, w (y j)
  · rw [ite_eq_left ⟨hnonneg, hpos⟩]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [selfNormWeight_of_pos hpos]
  · rw [ite_eq_right (fun h ↦ hpos h.2)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [selfNormWeight_of_not_pos hpos]

end MeasurableX
end SelfNormInit

/-! ### 2. Product-of-kernels and joint MSC probability space -/
section JointSpace

/-- Finite $M$-fold independent product kernel $\kappa^{\otimes M} :
\mathrm{Kernel}\,\alpha\,(\mathrm{Fin}\,M \to \beta)$. -/
def piFinKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] : (M : ℕ) → Kernel α (Fin M → β)
  | 0 => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | M + 1 => (κ ×ₖ piFinKernel κ M).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ β) 0).symm
lemma piFinKernel_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    piFinKernel κ 0 = Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const := rfl
lemma piFinKernel_succ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (M : ℕ) : piFinKernel κ (M + 1) =
    (κ ×ₖ piFinKernel κ M).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ β) 0).symm :=
  rfl
/-- `piFinKernel κ M` is a Markov kernel for every $M \in \mathbb{N}$. -/
instance instIsMarkovKernelPiFinKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (M : ℕ) : IsMarkovKernel (piFinKernel κ M) := by
  induction M with
  | zero => rw [piFinKernel_zero]; infer_instance
  | succ M ih =>
    rw [piFinKernel_succ]
    exact Kernel.IsMarkovKernel.map (κ ×ₖ piFinKernel κ M) (MeasurableEquiv.measurable _)
/-- Evaluating `piFinKernel κ M` at $a$ gives $\bigotimes_{m \in \mathrm{Fin}\,M} \kappa(a)$. -/
@[simp, grind =] lemma piFinKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (M : ℕ) (a : α) :
    piFinKernel κ M a = Measure.pi (fun _ : Fin M ↦ κ a) := by
  induction M with
  | zero =>
    rw [piFinKernel_zero, Kernel.deterministic_apply]; symm
    convert Measure.pi_of_empty (fun _ : Fin 0 ↦ κ a) Fin.elim0
  | succ M ih =>
    rw [piFinKernel_succ, Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.prod_apply, ih]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ κ a) 0).symm.map_eq

section MSCMeasure
variable {X : Type*} [MeasurableSpace X]

/-- Conditional Markov kernel of $M$ independent homogeneous Markov chains initialized from
`selfNormInitKernel hw y` with transition kernel $P$. -/
def mscChainsKernel (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ} (hw : Measurable w)
    (N M : ℕ) [NeZero N] : Kernel (Fin N → X) (Fin M → ℕ → X) :=
  piFinKernel (P.markovChainKernel ∘ₖ selfNormInitKernel hw) M
lemma mscChainsKernel_def (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ} (hw : Measurable w)
    (N M : ℕ) [NeZero N] :
    mscChainsKernel P hw N M = piFinKernel (P.markovChainKernel ∘ₖ selfNormInitKernel hw) M := rfl
/-- `mscChainsKernel` is a Markov kernel. -/
instance instIsMarkovKernelMscChainsKernel (P : Kernel X X) [IsMarkovKernel P]
    {w : X → ℝ} (hw : Measurable w) (N M : ℕ) [NeZero N] :
    IsMarkovKernel (mscChainsKernel P hw N M) := by rw [mscChainsKernel_def]; infer_instance
/-- Evaluating `mscChainsKernel` at $y \in X^N$ yields the $M$-fold product of
`markovChainLaw (selfNormInitKernel hw y) P`. -/
@[grind =] lemma mscChainsKernel_apply (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ}
    (hw : Measurable w) (N M : ℕ) [NeZero N] (y : Fin N → X) : mscChainsKernel P hw N M y =
      Measure.pi (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw y) P) := by
  rw [mscChainsKernel_def, piFinKernel_apply]; congr 1; ext m
  rw [Kernel.comp_apply, Measure.markovChainLaw_eq_comp]
/-- Pushing `mscChainsKernel` forward along coordinate $m \in \mathrm{Fin}\,M$ yields
`markovChainLaw (selfNormInitKernel hw y) P`. -/
@[simp] lemma mscChainsKernel_map_eval (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ}
    (hw : Measurable w) (N M : ℕ) [NeZero N] (y : Fin N → X) (m : Fin M) :
    (mscChainsKernel P hw N M y).map (Function.eval m) =
      markovChainLaw (selfNormInitKernel hw y) P := by
  rw [mscChainsKernel_apply]
  exact (measurePreserving_eval
    (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw y) P) m).map_eq

/-- Joint probability measure of the MSC simulation on $(X^N) \times ((X^{\mathbb{N}})^M)$. -/
def mscJointMeasure (Q : Measure X) (P : Kernel X X) [IsMarkovKernel P]
    {w : X → ℝ} (hw : Measurable w) (N M : ℕ) [NeZero N] :
    Measure ((Fin N → X) × (Fin M → ℕ → X)) :=
  Measure.pi (fun _ : Fin N ↦ Q) ⊗ₘ mscChainsKernel P hw N M
lemma mscJointMeasure_def (Q : Measure X)
    (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ} (hw : Measurable w) (N M : ℕ) [NeZero N] :
    mscJointMeasure Q P hw N M = Measure.pi (fun _ : Fin N ↦ Q) ⊗ₘ mscChainsKernel P hw N M := rfl
/-- `mscJointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMscJointMeasure (Q : Measure X) [IsProbabilityMeasure Q]
    (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ} (hw : Measurable w) (N M : ℕ) [NeZero N] :
    IsProbabilityMeasure (mscJointMeasure Q P hw N M) := by rw [mscJointMeasure_def]; infer_instance
/-- First marginal of `mscJointMeasure`: the proposal sample $Y$ has law $Q^{\otimes N}$. -/
@[simp, grind =] theorem mscJointMeasure_fst (Q : Measure X) [IsProbabilityMeasure Q]
    (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ} (hw : Measurable w) (N M : ℕ) [NeZero N] :
    (mscJointMeasure Q P hw N M).map Prod.fst = Measure.pi (fun _ : Fin N ↦ Q) := by
  rw [mscJointMeasure_def, ← Measure.fst, Measure.fst_compProd]
/-- Iterated expectation under `mscJointMeasure`. -/
theorem integral_mscJointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure X) [IsProbabilityMeasure Q] (P : Kernel X X) [IsMarkovKernel P]
    {w : X → ℝ} (hw : Measurable w) (N M : ℕ) [NeZero N]
    {F : (Fin N → X) × (Fin M → ℕ → X) → E} (hF : Integrable F (mscJointMeasure Q P hw N M)) :
    ∫ ω, F ω ∂mscJointMeasure Q P hw N M = ∫ y, ∫ xs, F (y, xs)
      ∂Measure.pi (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw y) P)
      ∂Measure.pi (fun _ : Fin N ↦ Q) := by
  rw [mscJointMeasure_def] at hF ⊢
  rw [Measure.integral_compProd hF]; simp_rw [mscChainsKernel_apply]
/-- Joint law of $(Y, X^m)$ for a single chain index $m \in \mathrm{Fin}\,M$. -/
theorem mscJointMeasure_map_chain (Q : Measure X) [IsProbabilityMeasure Q]
    (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ} (hw : Measurable w)
    (N M : ℕ) [NeZero N] (m : Fin M) :
    (mscJointMeasure Q P hw N M).map (fun ω ↦ (ω.1, ω.2 m)) =
      Measure.pi (fun _ : Fin N ↦ Q) ⊗ₘ (P.markovChainKernel ∘ₖ selfNormInitKernel hw) := by
  have hm : Measurable (Function.eval m : (Fin M → ℕ → X) → (ℕ → X)) := measurable_pi_apply m
  rw [mscJointMeasure_def, show (fun ω : (Fin N → X) × (Fin M → ℕ → X) ↦ (ω.1, ω.2 m)) =
    Prod.map id (Function.eval m) from rfl, ← Measure.compProd_map hm]; congr 1; ext1 y
  rw [Kernel.map_apply _ hm, mscChainsKernel_map_eval, Kernel.comp_apply,
    Measure.markovChainLaw_eq_comp]
/-- Conditional expectation of an integrable joint observable $F(Y, X^1, \dots, X^M)$ given
$\sigma(Y)$ under `mscJointMeasure`. -/
theorem condExp_fst_mscJointMeasure (Q : Measure X) [IsProbabilityMeasure Q]
    (P : Kernel X X) [IsMarkovKernel P] {w : X → ℝ} (hw : Measurable w) (N M : ℕ) [NeZero N]
    {F : (Fin N → X) × (Fin M → ℕ → X) → ℝ}
    (hF_meas : StronglyMeasurable F) (hF_int : Integrable F (mscJointMeasure Q P hw N M)) :
    (mscJointMeasure Q P hw N M)[F |
        MeasurableSpace.comap Prod.fst (inferInstanceAs (MeasurableSpace (Fin N → X)))]
      =ᵐ[mscJointMeasure Q P hw N M]
      fun ω ↦ ∫ xs, F (ω.1, xs)
        ∂Measure.pi (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw ω.1) P) := by
  let μY := Measure.pi (fun _ : Fin N ↦ Q); let κ := mscChainsKernel P hw N M
  let mY : MeasurableSpace (Fin N → X) := inferInstance
  let mΩ : MeasurableSpace ((Fin N → X) × (Fin M → ℕ → X)) := inferInstance
  let g : (Fin N → X) → ℝ := fun y ↦ ∫ xs, F (y, xs) ∂κ y
  have hg_sm : StronglyMeasurable g := hF_meas.integral_kernel_prod_right'
  have hF_comp : Integrable F (μY ⊗ₘ κ) := hF_int
  have hg_int_Y : Integrable g μY :=
    Integrable.mono (((Measure.integrable_compProd_iff hF_comp.aestronglyMeasurable).mp hF_comp).2)
      hg_sm.aestronglyMeasurable (Eventually.of_forall fun y ↦
        (norm_integral_le_integral_norm _).trans_eq
          (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm)
  have hg_int : Integrable (fun ω : (Fin N → X) × (Fin M → ℕ → X) ↦ g ω.1) (μY ⊗ₘ κ) := by
    have hf := mscJointMeasure_fst Q P hw N M; rw [mscJointMeasure_def] at hf
    exact (integrable_map_measure hg_sm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hf.symm ▸ hg_int_Y)
  have hle : MeasurableSpace.comap (Prod.fst : (Fin N → X) × (Fin M → ℕ → X) → (Fin N → X)) mY ≤
      mΩ := measurable_fst.comap_le
  symm
  convert ae_eq_condExp_of_forall_setIntegral_eq hle hF_int (fun _ _ _ ↦ hg_int.integrableOn) ?_
    (hg_sm.comp_measurable (comap_measurable Prod.fst)).aestronglyMeasurable using 1
  · ext1 ω; simp only [g, κ, mscChainsKernel_apply]
  · rintro _ ⟨s, hs, rfl⟩ _
    change ∫ ω in Prod.fst ⁻¹' s, g ω.1 ∂(μY ⊗ₘ κ) = ∫ ω in Prod.fst ⁻¹' s, F ω ∂(μY ⊗ₘ κ)
    rw [show (Prod.fst : (Fin N → X) × (Fin M → ℕ → X) → (Fin N → X)) ⁻¹' s = s ×ˢ Set.univ by
        ext; simp,
      Measure.setIntegral_compProd hs .univ hg_int.integrableOn,
      Measure.setIntegral_compProd hs .univ hF_comp.integrableOn]
    exact setIntegral_congr_fun hs fun y _ ↦ by simp [g]

end MSCMeasure
end JointSpace

/-! ### 3. First return time, return path sum, MSC estimator, and operator $\mathcal{K}_C$ -/
section ReturnEstimator
variable {X : Type*}

/-- First positive return time $\tau_C(\omega) = \inf \{t \ge 1 : \omega_t \in C\}$. -/
def firstReturnTime (C : Set X) (ω : ℕ → X) : WithTop ℕ := hittingAfter (fun k x ↦ x k) C 1 ω
lemma firstReturnTime_def (C : Set X) (ω : ℕ → X) :
    firstReturnTime C ω = hittingAfter (fun k x ↦ x k) C 1 ω := rfl
/-- Every first return time $\tau_C(\omega)$ satisfies $1 \le \tau_C(\omega)$. -/
theorem one_le_firstReturnTime (C : Set X) (ω : ℕ → X) :
    (1 : WithTop ℕ) ≤ firstReturnTime C ω := le_hittingAfter ω
@[simp, grind =] lemma firstReturnTime_empty (ω : ℕ → X) :
    firstReturnTime (∅ : Set X) ω = ⊤ := by simp [firstReturnTime]
@[simp, grind =] lemma firstReturnTime_univ (ω : ℕ → X) :
    firstReturnTime (Set.univ : Set X) ω = 1 := by simp [firstReturnTime]
lemma firstReturnTime_le_iff {C : Set X} {ω : ℕ → X} {n : ℕ} :
    firstReturnTime C ω ≤ (n : WithTop ℕ) ↔ ∃ j ∈ Set.Icc 1 n, ω j ∈ C := hittingAfter_le_iff
lemma firstReturnTime_eq_top_iff {C : Set X} {ω : ℕ → X} :
    firstReturnTime C ω = ⊤ ↔ ∀ j, 1 ≤ j → ω j ∉ C := hittingAfter_eq_top_iff

/-- Finite truncation $S_{\tau_C \wedge n}(\varphi)$ of the return-path sum up to horizon $n$. -/
def pathReturnSumUpTo (C : Set X) (φ : X → ℝ) (n : ℕ) (ω : ℕ → X) : ℝ :=
  if ω 0 ∈ C then
    ∑ k ∈ Finset.Icc 1 n, if (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0
  else 0
lemma pathReturnSumUpTo_def (C : Set X) (φ : X → ℝ) (n : ℕ) (ω : ℕ → X) :
    pathReturnSumUpTo C φ n ω = if ω 0 ∈ C then
      ∑ k ∈ Finset.Icc 1 n, if (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0
    else 0 := rfl
@[simp, grind =] lemma pathReturnSumUpTo_zero (C : Set X) (φ : X → ℝ) (ω : ℕ → X) :
    pathReturnSumUpTo C φ 0 ω = 0 := by simp [pathReturnSumUpTo]
@[simp, grind =] lemma pathReturnSumUpTo_of_notMem {C : Set X} {φ : X → ℝ} {n : ℕ} {ω : ℕ → X}
    (h : ω 0 ∉ C) : pathReturnSumUpTo C φ n ω = 0 := by rw [pathReturnSumUpTo_def, ite_eq_right h]
@[simp] lemma pathReturnSumUpTo_zero_fun (C : Set X) (n : ℕ) (ω : ℕ → X) :
    pathReturnSumUpTo C (fun _ ↦ (0 : ℝ)) n ω = 0 := by simp [pathReturnSumUpTo]
lemma pathReturnSumUpTo_add (C : Set X) (φ ψ : X → ℝ) (n : ℕ) (ω : ℕ → X) :
    pathReturnSumUpTo C (fun x ↦ φ x + ψ x) n ω =
      pathReturnSumUpTo C φ n ω + pathReturnSumUpTo C ψ n ω := by
  by_cases h0 : ω 0 ∈ C
  · simp only [pathReturnSumUpTo, h0, ↓reduceIte, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  · simp [pathReturnSumUpTo, h0]
lemma pathReturnSumUpTo_smul (C : Set X) (c : ℝ) (φ : X → ℝ) (n : ℕ) (ω : ℕ → X) :
    pathReturnSumUpTo C (fun x ↦ c * φ x) n ω = c * pathReturnSumUpTo C φ n ω := by
  by_cases h0 : ω 0 ∈ C
  · simp only [pathReturnSumUpTo, h0, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  · simp [pathReturnSumUpTo, h0]
lemma pathReturnSumUpTo_nonneg {C : Set X} {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) (n : ℕ) (ω : ℕ → X) :
    0 ≤ pathReturnSumUpTo C φ n ω := by
  rw [pathReturnSumUpTo]; split_ifs with h0
  · refine Finset.sum_nonneg fun k _ ↦ ?_; split_ifs; exacts [hφ (ω k), le_rfl]
  · exact le_rfl
lemma pathReturnSumUpTo_mono_horizon {C : Set X} {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) (ω : ℕ → X) :
    Monotone (fun n ↦ pathReturnSumUpTo C φ n ω) := by
  intro m n hmn; by_cases h0 : ω 0 ∈ C
  · simp only [pathReturnSumUpTo, h0, ↓reduceIte]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun k _ _ ↦ ?_
    split_ifs; exacts [hφ (ω k), le_rfl]
  · simp [pathReturnSumUpTo, h0]

/-- Return-path sum $S_{\tau_C}(\varphi)(\omega)$: if $\omega_0 \in C$, sums $\varphi(\omega_k)$
over $1 \le k \le \tau_C(\omega)$; if $\omega_0 \notin C$, equals $0$. -/
def pathReturnSum (C : Set X) (φ : X → ℝ) (ω : ℕ → X) : ℝ :=
  if ω 0 ∈ C then
    ∑' k : ℕ, if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0
  else 0
lemma pathReturnSum_def (C : Set X) (φ : X → ℝ) (ω : ℕ → X) :
    pathReturnSum C φ ω = if ω 0 ∈ C then
      ∑' k : ℕ, if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0
    else 0 := rfl
@[simp, grind =] lemma pathReturnSum_of_notMem {C : Set X} {φ : X → ℝ} {ω : ℕ → X} (h : ω 0 ∉ C) :
    pathReturnSum C φ ω = 0 := by rw [pathReturnSum_def, ite_eq_right h]
@[simp] lemma pathReturnSum_zero_fun (C : Set X) (ω : ℕ → X) :
    pathReturnSum C (fun _ ↦ (0 : ℝ)) ω = 0 := by simp [pathReturnSum]
/-- When $\tau_C(\omega) \le m$, `pathReturnSum` agrees with `pathReturnSumUpTo` for $n \ge m$. -/
theorem pathReturnSum_eq_pathReturnSumUpTo_of_le {C : Set X} {φ : X → ℝ} {ω : ℕ → X}
    {m n : ℕ} (hτ : firstReturnTime C ω ≤ (m : WithTop ℕ)) (hmn : m ≤ n) :
    pathReturnSum C φ ω = pathReturnSumUpTo C φ n ω := by
  by_cases h0 : ω 0 ∈ C
  · simp only [pathReturnSum, pathReturnSumUpTo, h0, ↓reduceIte]
    rw [tsum_eq_sum (s := Finset.Icc 1 n)]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
    · intro k hk; rcases not_and_or.mp (Finset.mem_Icc.not.mp hk) with hk1 | hkn
      · simp [hk1]
      · simp [show ¬ (k : WithTop ℕ) ≤ firstReturnTime C ω from fun hkle ↦
          hkn ((WithTop.coe_le_coe.mp (hkle.trans hτ)).trans hmn)]
  · simp [pathReturnSum, pathReturnSumUpTo, h0]
/-- When $\tau_C(\omega) = m$, `pathReturnSum C φ ω` equals $\sum_{k=1}^m \varphi(\omega_k)$ if
$\omega_0 \in C$, and $0$ otherwise. -/
theorem pathReturnSum_of_firstReturnTime_eq_coe {C : Set X} {φ : X → ℝ} {ω : ℕ → X} {m : ℕ}
    (hτ : firstReturnTime C ω = (m : WithTop ℕ)) :
    pathReturnSum C φ ω = if ω 0 ∈ C then ∑ k ∈ Finset.Icc 1 m, φ (ω k) else 0 := by
  rw [pathReturnSum_eq_pathReturnSumUpTo_of_le hτ.le le_rfl, pathReturnSumUpTo]
  by_cases h0 : ω 0 ∈ C
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hτ, (Finset.mem_Icc.mp hk).2]
  · rw [ite_eq_right h0, ite_eq_right h0]
/-- Scalar multiplication of `pathReturnSum` in $\varphi$. -/
theorem pathReturnSum_smul (C : Set X) (c : ℝ) (φ : X → ℝ) (ω : ℕ → X) :
    pathReturnSum C (fun x ↦ c * φ x) ω = c * pathReturnSum C φ ω := by
  by_cases h0 : ω 0 ∈ C
  · simp only [pathReturnSum, h0, ↓reduceIte]
    rw [show (fun k : ℕ ↦
          if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then c * φ (ω k) else 0) =
        fun k : ℕ ↦
          c * (if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0) by
      ext k; split_ifs <;> ring, tsum_mul_left]
  · simp [pathReturnSum, h0]
@[simp] theorem pathReturnSum_neg (C : Set X) (φ : X → ℝ) (ω : ℕ → X) :
    pathReturnSum C (fun x ↦ -φ x) ω = -pathReturnSum C φ ω := by
  simpa using pathReturnSum_smul C (-1) φ ω
/-- Linearity of `pathReturnSum` in $\varphi$ whenever $\tau_C(\omega) < \infty$. -/
theorem pathReturnSum_add_of_lt_top {C : Set X} (φ ψ : X → ℝ) {ω : ℕ → X}
    (hτ : firstReturnTime C ω < ⊤) :
    pathReturnSum C (fun x ↦ φ x + ψ x) ω = pathReturnSum C φ ω + pathReturnSum C ψ ω := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
  rw [pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le le_rfl,
    pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le le_rfl,
    pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le le_rfl, pathReturnSumUpTo_add]
/-- Nonnegativity of `pathReturnSum` for $\varphi \ge 0$. -/
theorem pathReturnSum_nonneg {C : Set X} {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) (ω : ℕ → X) :
    0 ≤ pathReturnSum C φ ω := by
  rw [pathReturnSum]; split_ifs with h0
  · refine tsum_nonneg fun k ↦ ?_; split_ifs; exacts [hφ (ω k), le_rfl]
  · exact le_rfl
/-- Monotonicity of `pathReturnSum` in $\varphi$ when $\tau_C(\omega) < \infty$. -/
theorem pathReturnSum_mono_of_lt_top {C : Set X} {φ ψ : X → ℝ} (hφψ : ∀ x, φ x ≤ ψ x)
    {ω : ℕ → X} (hτ : firstReturnTime C ω < ⊤) :
    pathReturnSum C φ ω ≤ pathReturnSum C ψ ω := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
  rw [pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le le_rfl,
    pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le le_rfl,
    pathReturnSumUpTo, pathReturnSumUpTo]
  split_ifs with h0
  · refine Finset.sum_le_sum fun k _ ↦ ?_; split_ifs; exacts [hφψ (ω k), le_rfl]
  · exact le_rfl
/-- Absolute value bound `|pathReturnSum C φ ω| ≤ pathReturnSum C |φ| ω` when
$\tau_C(\omega) < \infty$. -/
theorem abs_pathReturnSum_le_of_lt_top {C : Set X} (φ : X → ℝ) {ω : ℕ → X}
    (hτ : firstReturnTime C ω < ⊤) :
    |pathReturnSum C φ ω| ≤ pathReturnSum C (fun x ↦ |φ x|) ω := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
  rw [pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le le_rfl,
    pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le le_rfl,
    pathReturnSumUpTo, pathReturnSumUpTo]
  split_ifs with h0
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp)
  · simp
/-- When $\tau_C(\omega) < \infty$, `pathReturnSumUpTo C φ n ω` stabilizes and converges to
`pathReturnSum C φ ω`. -/
theorem tendsto_pathReturnSumUpTo {C : Set X} (φ : X → ℝ) {ω : ℕ → X}
    (hτ : firstReturnTime C ω < ⊤) :
    Tendsto (fun n ↦ pathReturnSumUpTo C φ n ω) atTop (𝓝 (pathReturnSum C φ ω)) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hmn
  exact pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le hmn

private lemma sum_Icc_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (τ : WithTop ℕ)
    (g : ℕ → α) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, if (k : WithTop ℕ) ≤ τ then g k else 0) =
      ∑ k ∈ Finset.range (n + 1), if 1 ≤ k ∧ (k : WithTop ℕ) ≤ τ then g k else 0 := by
  rw [← Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
  · intro k hk hnot; rcases not_and_or.mp (Finset.mem_Icc.not.mp hnot) with hk1 | hkn
    · simp [hk1]
    · exact absurd (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkn

/-- Whenever the excursion terms are summable (in particular when $\varphi \ge 0$ has bounded
partial sums), `pathReturnSumUpTo C φ n ω` converges to `pathReturnSum C φ ω`. -/
theorem tendsto_pathReturnSumUpTo_of_summable {C : Set X} {φ : X → ℝ} {ω : ℕ → X}
    (hsumm : Summable (fun k : ℕ ↦
      if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0)) :
    Tendsto (fun n ↦ pathReturnSumUpTo C φ n ω) atTop (𝓝 (pathReturnSum C φ ω)) := by
  by_cases h0 : ω 0 ∈ C
  · simp only [pathReturnSum, h0, ↓reduceIte]
    have heq : (fun n ↦ pathReturnSumUpTo C φ n ω) = fun n ↦ ∑ k ∈ Finset.range (n + 1),
        if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0 := by
      ext n; simp only [pathReturnSumUpTo, h0, ↓reduceIte, sum_Icc_eq_sum_range_succ]
    rw [heq]; exact hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  · simp only [pathReturnSum_of_notMem h0, pathReturnSumUpTo_of_notMem h0]; exact tendsto_const_nhds
/-- For $\varphi \ge 0$, `ENNReal.ofReal (pathReturnSumUpTo C φ n ω)` converges monotonically in
`ℝ≥0∞` to the extended excursion sum without any finiteness hypothesis on $\tau_C(\omega)$. -/
theorem tendsto_ofReal_pathReturnSumUpTo_of_nonneg {C : Set X} {φ : X → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (ω : ℕ → X) :
    Tendsto (fun n ↦ ENNReal.ofReal (pathReturnSumUpTo C φ n ω)) atTop
      (𝓝 (if ω 0 ∈ C then
          ∑' k : ℕ, if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then
            ENNReal.ofReal (φ (ω k)) else 0
        else 0)) := by
  by_cases h0 : ω 0 ∈ C
  · rw [ite_eq_left h0]
    have heq : (fun n ↦ ENNReal.ofReal (pathReturnSumUpTo C φ n ω)) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1),
          if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then
            ENNReal.ofReal (φ (ω k)) else 0 := by
      ext n; rw [pathReturnSumUpTo, ite_eq_left h0, ENNReal.ofReal_sum_of_nonneg]
      · rw [← sum_Icc_eq_sum_range_succ]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      · intro k _; split_ifs; exacts [hφ (ω k), le_rfl]
    rw [heq]; exact CompleteLattice.summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  · rw [ite_eq_right h0]; simp only [pathReturnSumUpTo_of_notMem h0, ENNReal.ofReal_zero]
    exact tendsto_const_nhds

/-- Empirical MSC estimator $M^{-1} \sum_{m=1}^M S^m_{\tau_C}(\varphi)$ on $M$ Markov chains. -/
def mscEstimator (C : Set X) (φ : X → ℝ) (M : ℕ) (xs : Fin M → ℕ → X) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, pathReturnSum C φ (xs m)
lemma mscEstimator_def (C : Set X) (φ : X → ℝ) (M : ℕ) (xs : Fin M → ℕ → X) :
    mscEstimator C φ M xs = (M : ℝ)⁻¹ * ∑ m : Fin M, pathReturnSum C φ (xs m) := rfl
@[simp] lemma mscEstimator_zero_chains (C : Set X) (φ : X → ℝ) (xs : Fin 0 → ℕ → X) :
    mscEstimator C φ 0 xs = 0 := by simp [mscEstimator]
@[simp] lemma mscEstimator_zero_fun (C : Set X) (M : ℕ) (xs : Fin M → ℕ → X) :
    mscEstimator C (fun _ ↦ (0 : ℝ)) M xs = 0 := by simp [mscEstimator]
theorem mscEstimator_smul (C : Set X) (c : ℝ) (φ : X → ℝ) (M : ℕ) (xs : Fin M → ℕ → X) :
    mscEstimator C (fun x ↦ c * φ x) M xs = c * mscEstimator C φ M xs := by
  simp only [mscEstimator, pathReturnSum_smul, ← Finset.mul_sum]; ring
theorem mscEstimator_add_of_lt_top {C : Set X} (φ ψ : X → ℝ) {M : ℕ} {xs : Fin M → ℕ → X}
    (hτ : ∀ m, firstReturnTime C (xs m) < ⊤) :
    mscEstimator C (fun x ↦ φ x + ψ x) M xs = mscEstimator C φ M xs + mscEstimator C ψ M xs := by
  simp only [mscEstimator]; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ pathReturnSum_add_of_lt_top φ ψ (hτ m)
theorem mscEstimator_nonneg {C : Set X} {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (M : ℕ) (xs : Fin M → ℕ → X) : 0 ≤ mscEstimator C φ M xs :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ pathReturnSum_nonneg hφ (xs m))

/-- Joint-space MSC estimator reading the $M$ Markov chain trajectories off $\omega_2$. -/
def mscJointEstimator (C : Set X) (φ : X → ℝ) (N M : ℕ)
    (ω : (Fin N → X) × (Fin M → ℕ → X)) : ℝ := mscEstimator C φ M ω.2
@[simp, grind =] lemma mscJointEstimator_apply (C : Set X) (φ : X → ℝ) (N M : ℕ)
    (ω : (Fin N → X) × (Fin M → ℕ → X)) :
    mscJointEstimator C φ N M ω = mscEstimator C φ M ω.2 := rfl
theorem mscJointEstimator_smul (C : Set X) (c : ℝ) (φ : X → ℝ) (N M : ℕ)
    (ω : (Fin N → X) × (Fin M → ℕ → X)) :
    mscJointEstimator C (fun x ↦ c * φ x) N M ω = c * mscJointEstimator C φ N M ω :=
  mscEstimator_smul C c φ M ω.2
theorem mscJointEstimator_add_of_lt_top {C : Set X} (φ ψ : X → ℝ) {N M : ℕ}
    {ω : (Fin N → X) × (Fin M → ℕ → X)} (hτ : ∀ m, firstReturnTime C (ω.2 m) < ⊤) :
    mscJointEstimator C (fun x ↦ φ x + ψ x) N M ω =
      mscJointEstimator C φ N M ω + mscJointEstimator C ψ N M ω :=
  mscEstimator_add_of_lt_top φ ψ hτ

section MeasurableReturn
variable [MeasurableSpace X]

/-- When $C$ is measurable, `firstReturnTime C` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_firstReturnTime {C : Set X} (hC : MeasurableSet C) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ X)) (firstReturnTime C) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter hC
/-- When $C$ is measurable, `firstReturnTime C` is measurable on path space $X^{\mathbb{N}}$. -/
theorem measurable_firstReturnTime {C : Set X} (hC : MeasurableSet C) :
    Measurable (firstReturnTime C) := (isStoppingTime_firstReturnTime hC).measurable'
/-- Measurability of the finite-horizon return sum `pathReturnSumUpTo C φ n`. -/
theorem measurable_pathReturnSumUpTo {C : Set X} (hC : MeasurableSet C)
    {φ : X → ℝ} (hφ : Measurable φ) (n : ℕ) : Measurable (pathReturnSumUpTo C φ n) :=
  Measurable.ite (hC.preimage (measurable_pi_apply (0 : ℕ)))
    (Finset.measurable_sum (Finset.Icc 1 n) fun k _ ↦
      Measurable.ite (Filtration.le _ k _ ((isStoppingTime_firstReturnTime hC).measurableSet_ge k))
        (hφ.comp (measurable_pi_apply k)) measurable_const) measurable_const
/-- Measurability of the excursion return sum `pathReturnSum C φ`. -/
theorem measurable_pathReturnSum {C : Set X} (hC : MeasurableSet C)
    {φ : X → ℝ} (hφ : Measurable φ) : Measurable (pathReturnSum C φ) :=
  Measurable.ite (hC.preimage (measurable_pi_apply (0 : ℕ)))
    (Measurable.tsum fun k ↦ Measurable.ite ((MeasurableSet.const (1 ≤ k)).inter
      (Filtration.le _ k _ ((isStoppingTime_firstReturnTime hC).measurableSet_ge k)))
      (hφ.comp (measurable_pi_apply k)) measurable_const) measurable_const
/-- Measurability of `mscEstimator C φ M` on $(X^{\mathbb{N}})^M$. -/
theorem measurable_mscEstimator {C : Set X} (hC : MeasurableSet C)
    {φ : X → ℝ} (hφ : Measurable φ) (M : ℕ) : Measurable (mscEstimator C φ M) :=
  measurable_const.mul <| Finset.measurable_sum Finset.univ fun m _ ↦
    (measurable_pathReturnSum hC hφ).comp (measurable_pi_apply m)
/-- Measurability of `mscJointEstimator C φ N M` on $(X^N) \times ((X^{\mathbb{N}})^M)$. -/
theorem measurable_mscJointEstimator {C : Set X} (hC : MeasurableSet C)
    {φ : X → ℝ} (hφ : Measurable φ) (N M : ℕ) : Measurable (mscJointEstimator C φ N M) :=
  (measurable_mscEstimator hC hφ M).comp measurable_snd

/-- Conditional return-time operator $(\mathcal{K}_C \varphi)(x) =
\mathbb{I}_C(x) \int S_{\tau_C}(\varphi)(\omega)\,\mathrm{d}\mathbb{P}_x(\omega)$. -/
def returnKernelOp (P : Kernel X X) [IsMarkovKernel P] (C : Set X) (φ : X → ℝ) (x : X) : ℝ :=
  if x ∈ C then ∫ ω, pathReturnSum C φ ω ∂markovChainLaw (Measure.dirac x) P else 0
lemma returnKernelOp_def (P : Kernel X X) [IsMarkovKernel P] (C : Set X) (φ : X → ℝ) (x : X) :
    returnKernelOp P C φ x =
      if x ∈ C then ∫ ω, pathReturnSum C φ ω ∂markovChainLaw (Measure.dirac x) P else 0 := rfl
@[simp, grind =] lemma returnKernelOp_of_mem (P : Kernel X X) [IsMarkovKernel P] {C : Set X}
    (φ : X → ℝ) {x : X} (hx : x ∈ C) :
    returnKernelOp P C φ x = ∫ ω, pathReturnSum C φ ω ∂markovChainLaw (Measure.dirac x) P := by
  rw [returnKernelOp_def, ite_eq_left hx]
@[simp, grind =] lemma returnKernelOp_of_notMem (P : Kernel X X) [IsMarkovKernel P] {C : Set X}
    (φ : X → ℝ) {x : X} (hx : x ∉ C) : returnKernelOp P C φ x = 0 := by
  rw [returnKernelOp_def, ite_eq_right hx]
@[simp] lemma returnKernelOp_zero_fun (P : Kernel X X) [IsMarkovKernel P] (C : Set X) (x : X) :
    returnKernelOp P C (fun _ ↦ (0 : ℝ)) x = 0 := by simp [returnKernelOp]
theorem returnKernelOp_smul (P : Kernel X X) [IsMarkovKernel P] (C : Set X) (c : ℝ) (φ : X → ℝ)
    (x : X) : returnKernelOp P C (fun y ↦ c * φ y) x = c * returnKernelOp P C φ x := by
  by_cases hx : x ∈ C
  · simp only [returnKernelOp_of_mem _ _ hx, pathReturnSum_smul, integral_const_mul]
  · simp [hx]
theorem returnKernelOp_nonneg (P : Kernel X X) [IsMarkovKernel P] (C : Set X)
    {φ : X → ℝ} (hφ : ∀ y, 0 ≤ φ y) (x : X) : 0 ≤ returnKernelOp P C φ x := by
  rw [returnKernelOp]; split_ifs with hx
  · exact integral_nonneg fun ω ↦ pathReturnSum_nonneg hφ ω
  · exact le_rfl
/-- Measurability of `returnKernelOp P C φ` when $C$ and $\varphi$ are measurable, via
`StronglyMeasurable.integral_kernel` applied to `P.markovChainKernel`. -/
theorem measurable_returnKernelOp (P : Kernel X X) [IsMarkovKernel P]
    {C : Set X} (hC : MeasurableSet C) {φ : X → ℝ} (hφ : Measurable φ) :
    Measurable (returnKernelOp P C φ) := by
  rw [show returnKernelOp P C φ = fun x ↦
      if x ∈ C then ∫ ω, pathReturnSum C φ ω ∂P.markovChainKernel x else 0 by
    ext x; rw [returnKernelOp_def, Kernel.markovChainKernel_apply]]
  exact Measurable.ite hC
    ((measurable_pathReturnSum hC hφ).stronglyMeasurable.integral_kernel
      (κ := P.markovChainKernel)).measurable measurable_const

end MeasurableReturn
end ReturnEstimator

/-! ### 4. Drift conditions and error-analysis parameters -/
section DriftConditions
variable {X : Type*} [MeasurableSpace X]

/-- Additive Foster-Lyapunov drift condition (Assumption 1): measurable $V, f \ge 1$,
$\gamma \in (0, 1)$, $K > 0$, integrable $V$, and $(PV)(x) - V(x) \le -(1 - \gamma) f(x) + K$. -/
structure DriftCondition (P : Kernel X X) [IsMarkovKernel P] (V f : X → ℝ) (γ K : ℝ) : Prop where
  /-- Measurability of $V$. -/
  measurable_V : Measurable V
  /-- Measurability of $f$. -/
  measurable_f : Measurable f
  /-- Lower bound $V \ge 1$. -/
  one_le_V : ∀ x, 1 ≤ V x
  /-- Lower bound $f \ge 1$. -/
  one_le_f : ∀ x, 1 ≤ f x
  /-- Positivity $\gamma > 0$. -/
  gamma_pos : 0 < γ
  /-- Contraction bound $\gamma < 1$. -/
  gamma_lt_one : γ < 1
  /-- Positivity $K > 0$. -/
  K_pos : 0 < K
  /-- One-step integrability of $V$ under $P(x)$. -/
  integrable_V : ∀ x, Integrable V (P x)
  /-- Pointwise additive drift inequality $(PV)(x) - V(x) \le -(1 - \gamma) f(x) + K$. -/
  drift_le : ∀ x, ∫ y, V y ∂P x - V x ≤ -(1 - γ) * f x + K
lemma DriftCondition.V_nonneg {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K : ℝ}
    (h : DriftCondition P V f γ K) (x : X) : 0 ≤ V x := zero_le_one.trans (h.one_le_V x)
lemma DriftCondition.f_nonneg {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K : ℝ}
    (h : DriftCondition P V f γ K) (x : X) : 0 ≤ f x := zero_le_one.trans (h.one_le_f x)
lemma DriftCondition.one_sub_gamma_pos {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K : ℝ}
    (h : DriftCondition P V f γ K) : 0 < 1 - γ := sub_pos.mpr h.gamma_lt_one

/-- Multiplicative Foster-Lyapunov drift condition (Assumption 2): measurable $V, f \ge 0$,
$\gamma \in (0, 1)$, $K \ge 0$, $P$-integrable $e^V$, and
$\log((P e^V)(x)) \le V(x) - (1 - \gamma) f(x) + K$. -/
structure MultDriftCondition (P : Kernel X X) [IsMarkovKernel P] (V f : X → ℝ) (γ K : ℝ) :
    Prop where
  /-- Measurability of $V$. -/
  measurable_V : Measurable V
  /-- Measurability of $f$. -/
  measurable_f : Measurable f
  /-- Nonnegativity $V \ge 0$. -/
  V_nonneg : ∀ x, 0 ≤ V x
  /-- Nonnegativity $f \ge 0$. -/
  f_nonneg : ∀ x, 0 ≤ f x
  /-- Positivity $\gamma > 0$. -/
  gamma_pos : 0 < γ
  /-- Contraction bound $\gamma < 1$. -/
  gamma_lt_one : γ < 1
  /-- Nonnegativity $K \ge 0$. -/
  K_nonneg : 0 ≤ K
  /-- One-step integrability of $\exp(V)$ under $P(x)$. -/
  integrable_exp_V : ∀ x, Integrable (fun y ↦ Real.exp (V y)) (P x)
  /-- Pointwise logarithmic multiplicative drift inequality. -/
  log_drift_le : ∀ x, Real.log (∫ y, Real.exp (V y) ∂P x) ≤ V x - (1 - γ) * f x + K
lemma MultDriftCondition.one_sub_gamma_pos {P : Kernel X X} [IsMarkovKernel P]
    {V f : X → ℝ} {γ K : ℝ} (h : MultDriftCondition P V f γ K) : 0 < 1 - γ :=
  sub_pos.mpr h.gamma_lt_one
/-- Exponential form $(P e^V)(x) \le \exp(V(x) - (1 - \gamma) f(x) + K)$ of Assumption 2. -/
theorem MultDriftCondition.integral_exp_le {P : Kernel X X} [IsMarkovKernel P]
    {V f : X → ℝ} {γ K : ℝ} (h : MultDriftCondition P V f γ K) (x : X) :
    ∫ y, Real.exp (V y) ∂P x ≤ Real.exp (V x - (1 - γ) * f x + K) := by
  have h1 : (1 : ℝ) ≤ ∫ y, Real.exp (V y) ∂P x :=
    (show (1 : ℝ) = ∫ _, (1 : ℝ) ∂P x by simp).trans_le
      (integral_mono (integrable_const 1) (h.integrable_exp_V x) fun y ↦
        Real.one_le_exp (h.V_nonneg y))
  rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one h1)]; exact Real.exp_le_exp.mpr (h.log_drift_le x)

/-- Sublevel return set $C = \{x \in X : f(x) \le R\}$. -/
def driftSublevelSet {X : Type*} (f : X → ℝ) (R : ℝ) : Set X := {x | f x ≤ R}
lemma driftSublevelSet_def {X : Type*} (f : X → ℝ) (R : ℝ) :
    driftSublevelSet f R = {x | f x ≤ R} := rfl
@[simp, grind =] lemma mem_driftSublevelSet_iff {X : Type*} {f : X → ℝ} {R : ℝ} {x : X} :
    x ∈ driftSublevelSet f R ↔ f x ≤ R := Iff.rfl
theorem measurableSet_driftSublevelSet {f : X → ℝ} (hf : Measurable f) (R : ℝ) :
    MeasurableSet (driftSublevelSet f R) := measurableSet_Iic.preimage hf

/-- Effective sublevel contraction rate $\gamma_R = \gamma + K / R$. -/
def gammaR (γ K R : ℝ) : ℝ := γ + K / R
lemma gammaR_def (γ K R : ℝ) : gammaR γ K R = γ + K / R := rfl
/-- Positivity of $\gamma_R$ whenever $\gamma > 0$, $K \ge 0$, and $R > 0$. -/
theorem gammaR_pos {γ K R : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hR : 0 < R) : 0 < gammaR γ K R :=
  add_pos_of_pos_of_nonneg hγ (div_nonneg hK hR.le)
/-- When $\gamma < 1$, $R > 0$, and $R > K / (1 - \gamma)$, we have $\gamma_R < 1$. -/
theorem gammaR_lt_one {γ K R : ℝ} (hγ : γ < 1) (hR_pos : 0 < R) (hR : K / (1 - γ) < R) :
    gammaR γ K R < 1 := by
  have hKR : K < R * (1 - γ) := (div_lt_iff₀ (sub_pos.mpr hγ)).mp hR
  have hdiv : K / R < 1 - γ := (div_lt_iff₀ hR_pos).mpr (by linarith)
  rw [gammaR]; linarith
theorem one_sub_gammaR_pos {γ K R : ℝ} (hγ : γ < 1) (hR_pos : 0 < R) (hR : K / (1 - γ) < R) :
    0 < 1 - gammaR γ K R := sub_pos.mpr (gammaR_lt_one hγ hR_pos hR)

/-- Bias numerator constant $A_R = \sup_{x \in C} [V(x) + (\gamma - 1) f(x)] + 2K - 1$. -/
def driftBiasConst {X : Type*} (V f : X → ℝ) (γ K R : ℝ) : ℝ :=
  sSup ((fun x ↦ V x + (γ - 1) * f x) '' driftSublevelSet f R) + 2 * K - 1
lemma driftBiasConst_def {X : Type*} (V f : X → ℝ) (γ K R : ℝ) : driftBiasConst V f γ K R =
    sSup ((fun x ↦ V x + (γ - 1) * f x) '' driftSublevelSet f R) + 2 * K - 1 := rfl
/-- Boundedness above of $\{V(x) + (\gamma - 1) f(x) : x \in C\}$ when $V \le M_V$ on $C$. -/
theorem bddAbove_driftBiasImage {X : Type*} {V f : X → ℝ} {γ R M_V : ℝ}
    (hγ : γ ≤ 1) (hf : ∀ x ∈ driftSublevelSet f R, 0 ≤ f x)
    (hV : ∀ x ∈ driftSublevelSet f R, V x ≤ M_V) :
    BddAbove ((fun x ↦ V x + (γ - 1) * f x) '' driftSublevelSet f R) := by
  refine ⟨M_V, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  linarith [hV x hx, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hγ) (hf x hx)]
/-- Pointwise upper bound $V(x) + (\gamma - 1) f(x) + 2K - 1 \le A_R$ for $x \in C$. -/
theorem le_driftBiasConst_of_mem {X : Type*} {V f : X → ℝ} {γ K R : ℝ}
    (hbdd : BddAbove ((fun x ↦ V x + (γ - 1) * f x) '' driftSublevelSet f R))
    {x : X} (hx : x ∈ driftSublevelSet f R) :
    V x + (γ - 1) * f x + 2 * K - 1 ≤ driftBiasConst V f γ K R := by
  rw [driftBiasConst]
  linarith [le_csSup hbdd (⟨x, hx, rfl⟩ :
    V x + (γ - 1) * f x ∈ (fun z ↦ V z + (γ - 1) * f z) '' driftSublevelSet f R)]
/-- For geometric drift $f = V$ on a nonempty $C$, $A_R \le \gamma R + 2K - 1$. -/
theorem driftBiasConst_geom_le {X : Type*} {V : X → ℝ} {γ K R : ℝ}
    (hγ : 0 ≤ γ) (hne : (driftSublevelSet V R).Nonempty) :
    driftBiasConst V V γ K R ≤ γ * R + 2 * K - 1 := by
  rw [driftBiasConst]
  have hs : sSup ((fun x ↦ V x + (γ - 1) * V x) '' driftSublevelSet V R) ≤ γ * R := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only
    exact (show V x + (γ - 1) * V x = γ * V x by ring).trans_le (mul_le_mul_of_nonneg_left hx hγ)
  linarith

/-- Multiplicative-drift exponent constant
$B_R = \sup_{x \in C} [V(x) - (1 - \gamma) f(x)] + 2K$. -/
def multDriftConst {X : Type*} (V f : X → ℝ) (γ K R : ℝ) : ℝ :=
  sSup ((fun x ↦ V x - (1 - γ) * f x) '' driftSublevelSet f R) + 2 * K
lemma multDriftConst_def {X : Type*} (V f : X → ℝ) (γ K R : ℝ) : multDriftConst V f γ K R =
    sSup ((fun x ↦ V x - (1 - γ) * f x) '' driftSublevelSet f R) + 2 * K := rfl
/-- Boundedness above of $\{V(x) - (1 - \gamma) f(x) : x \in C\}$ when $V \le M_V$ on $C$. -/
theorem bddAbove_multDriftImage {X : Type*} {V f : X → ℝ} {γ R M_V : ℝ}
    (hγ : γ ≤ 1) (hf : ∀ x ∈ driftSublevelSet f R, 0 ≤ f x)
    (hV : ∀ x ∈ driftSublevelSet f R, V x ≤ M_V) :
    BddAbove ((fun x ↦ V x - (1 - γ) * f x) '' driftSublevelSet f R) := by
  refine ⟨M_V, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  linarith [hV x hx, mul_nonneg (sub_nonneg.mpr hγ) (hf x hx)]
/-- Pointwise upper bound $V(x) - (1 - \gamma) f(x) + 2K \le B_R$ for $x \in C$. -/
theorem le_multDriftConst_of_mem {X : Type*} {V f : X → ℝ} {γ K R : ℝ}
    (hbdd : BddAbove ((fun x ↦ V x - (1 - γ) * f x) '' driftSublevelSet f R))
    {x : X} (hx : x ∈ driftSublevelSet f R) :
    V x - (1 - γ) * f x + 2 * K ≤ multDriftConst V f γ K R := by
  rw [multDriftConst]
  linarith [le_csSup hbdd (⟨x, hx, rfl⟩ :
    V x - (1 - γ) * f x ∈ (fun z ↦ V z - (1 - γ) * f z) '' driftSublevelSet f R)]

end DriftConditions
end Papers.arxiv_2401_17963
end
