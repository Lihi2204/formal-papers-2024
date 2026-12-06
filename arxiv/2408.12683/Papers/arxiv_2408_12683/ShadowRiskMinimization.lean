module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski, "New
   Bounds on Quantum Sample Complexity of Measurement Classes", arXiv:2408.12683 (v1),
   https://arxiv.org/abs/2408.12683v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.UnitaryDesign.SingleQubitClifford
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2408_12683.ShadowConcentration
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2408_12683.BoundedVariances
import Papers.arxiv_2408_12683.CompatibilityBound
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Quantum Shadow Risk Minimization, Sample Complexity & Minimax Lower Bounds

Formalization of Algorithm 1 (QSRM), shadow-norm constants, Theorem 1 (Bernstein and
small-deviation agnostic QPAC bounds), and Corollary 1 (3-design Hilbert–Schmidt upper bound,
classical-to-quantum PAC embedding, Fano minimax lower bound, and explicit `2 ^ r`-concept
Walsh–Hadamard `Ω(log |C*|)` lower bound) in `arXiv:2408.12683v1` under standard Lean axioms.

## Source correspondence

- Section III.C (Algorithm 1, `main.tex:383–406`): `qsrmSingleLearner`, `qsrmLearner`,
  `qsrmLearner_select_mem`, `shadowEmpiricalLoss_qsrmLearner_select_le`.
- Section III.C & Section IV.B (Theorem 1, `main.tex:408–416, 545–586`):
  `extremeClassShadowNormSq`, `agnoQPACLearnsAt_qsrmLearner_bernstein`,
  `agnoQPACLearnsAt_qsrmLearner_small_deviation`, `quantumSampleComplexity_le_qsrm_*`.
- Section III.C (Corollary 1, `main.tex:421–426`): 3-design Hilbert–Schmidt upper bound,
  classical-to-quantum PAC embedding, Fano minimax lower bound, and Walsh–Hadamard lower bound.

## Formalization Notes

1. Theorem 1 (`main.tex:408–416, 545–586`) writes `V_{C*}` and `O((V_{C*} / ε^2) log(|C*| / δ))`;
   the formalization retains the `B_l ^ 2 / 4` label-variation term in `qsrmTotalVarianceBound`
   and the Bernstein range term `2 * B_tot * (ε / 3) / 3` for arbitrary `ε > 0`, recovering the
   `36 * V_tot / ε ^ 2` small-deviation regime when `ε / 3 ≤ 2 * V_tot / B_tot`.
2. Corollary 1 (`main.tex:421–426`) claims a universal `Ω(log |C*|)` lower bound, which is refuted
   in `Corollary1Counterexample.lean` (`counterexample_cor1_no_universal_log_lower_bound`); we
   prove the 3-design upper bounds (noting `qsrmRangeBound`'s dimension dependence in `hε_le`),
   the classical-to-quantum reduction, Fano's lower bound, and the tight `walshConceptClass`
   `Ω(log |C*|)` bound.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder NNReal ENNReal
open MeasureTheory ProbabilityTheory InformationTheory QuantumInformation

namespace Papers.arxiv_2408_12683

section Helpers
private lemma measurableSet_isDensityMatrix {d : Type*} [Fintype d] :
    MeasurableSet {ρ : Matrix d d ℂ | ρ.IsDensityMatrix} := by
  rw [show {ρ : Matrix d d ℂ | ρ.IsDensityMatrix} =
      {ρ | (0 : Matrix d d ℂ) ≤ ρ} ∩ {ρ | ∑ i : d, ρ i i = 1} by
    ext ρ; simp [Matrix.isDensityMatrix_iff, Matrix.nonneg_iff_posSemidef, Matrix.trace]]
  exact (isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)).measurableSet

private lemma measurable_pi_labels {d Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    Measurable (fun s : Fin n → Matrix d d ℂ × Y ↦ fun i ↦ (s i).2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)

private lemma eval_pi_ae_isDensityMatrix {d Y : Type*} [Fintype d] [MeasurableSpace Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) (n : ℕ) :
    ∀ᵐ s : Fin n → Matrix d d ℂ × Y ∂Measure.pi (fun _ ↦ D), ∀ i, (s i).1.IsDensityMatrix :=
  have := hD.isProbabilityMeasure
  Filter.eventually_all.mpr fun i ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ D) i).ae hD.ae_isDensityMatrix

private lemma measurable_bornProb_nSampleState_apply {d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] {n k : ℕ} (M : QuantumObservable (Fin n → d) (Fin k)) (ω : Fin k) :
    Measurable fun s : Fin n → Matrix d d ℂ × Y ↦
      bornProb M (nSampleState (fun i ↦ (s i).1)) ω := by
  rw [show (fun s : Fin n → Matrix d d ℂ × Y ↦ bornProb M (nSampleState (fun i ↦ (s i).1)) ω) =
      fun s ↦ (∑ σ : Fin n → d, ∑ τ : Fin n → d,
        (∏ i : Fin n, (s i).1 (σ i) (τ i)) * M ω τ σ).re by
    ext s; rw [nSampleState_def, bornProb_ofMatrix]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.piKronecker_apply,
      CStarMatrix.ofMatrix_symm_apply]]
  exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun σ _ ↦
    Finset.measurable_sum _ fun τ _ ↦ (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply
      (τ i)).comp ((measurable_pi_apply (σ i)).comp
        (measurable_fst.comp (measurable_pi_apply i)))).mul measurable_const)

private lemma measurable_bornProb_pi_labels {d Y : Type*} [Fintype d] [Finite Y] [DecidableEq d]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n k : ℕ}
    (meas : (Fin n → Y) → QuantumObservable (Fin n → d) (Fin k)) (ω : Fin k) :
    Measurable fun s : Fin n → Matrix d d ℂ × Y ↦
      bornProb (meas (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω := by
  classical
  cases nonempty_fintype Y
  rw [show (fun s : Fin n → Matrix d d ℂ × Y ↦ bornProb (meas (fun i ↦ (s i).2))
      (nSampleState (fun i ↦ (s i).1)) ω) = fun s ↦ ∑ ys : Fin n → Y,
      (if (fun i ↦ (s i).2) = ys then (1 : ℝ) else 0) *
        bornProb (meas ys) (nSampleState (fun i ↦ (s i).1)) ω by ext s; simp]
  exact Finset.measurable_sum _ fun ys _ ↦ ((measurable_of_finite fun y : Fin n → Y ↦
    if y = ys then (1 : ℝ) else 0).comp (measurable_pi_labels n)).mul
      (measurable_bornProb_nSampleState_apply _ ω)

private lemma measurable_sum_bornProb_indicator {d Y : Type*} [Fintype d] [Finite Y] [DecidableEq d]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n k : ℕ}
    (meas : (Fin n → Y) → QuantumObservable (Fin n → d) (Fin k)) (P : (Fin n → Y) → Fin k → Prop) :
    Measurable fun s : Fin n → Matrix d d ℂ × Y ↦ ∑ j : Fin k,
      {j' : Fin k | P (fun i ↦ (s i).2) j'}.indicator
        (fun j' ↦ bornProb (meas (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) j') j := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  rw [show (fun s : Fin n → Matrix d d ℂ × Y ↦ {j' : Fin k | P (fun i ↦ (s i).2) j'}.indicator
      (fun j' ↦ bornProb (meas (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) j') j) =
      fun s ↦ ({j' : Fin k | P (fun i ↦ (s i).2) j'}.indicator (fun _ ↦ (1 : ℝ)) j) *
        bornProb (meas (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) j by
    ext s; by_cases hj : P (fun i ↦ (s i).2) j <;> simp [hj]]
  exact ((measurable_of_finite fun ys : Fin n → Y ↦ {j' : Fin k | P ys j'}.indicator
    (fun _ ↦ (1 : ℝ)) j).comp (measurable_pi_labels n)).mul (measurable_bornProb_pi_labels meas j)

private lemma ae_isDensityMatrix_jointShadowSampleMeasure {d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) :
    ∀ᵐ p ∂jointShadowSampleMeasure S hS D, p.1.1.IsDensityMatrix := by
  classical
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  let E : Set ((Matrix d d ℂ × Y) × ShadowOutcome d S) := {p | ¬ p.1.1.IsDensityMatrix}
  have hE : MeasurableSet E :=
    (measurableSet_isDensityMatrix.preimage (measurable_fst.comp measurable_fst)).compl
  have hae0 : (fun s : Matrix d d ℂ × Y ↦ ∑ ω : ShadowOutcome d S,
      bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω *
        E.indicator (fun _ ↦ (1 : ℝ)) (s, ω)) =ᵐ[D] 0 := by
    filter_upwards [hD.ae_isDensityMatrix] with s hs
    exact Finset.sum_eq_zero fun ω _ ↦ by
      rw [Set.indicator_of_notMem (fun h : (s, ω) ∈ E ↦ h hs), mul_zero]
  have hint0 : ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂jointShadowSampleMeasure S hS D = 0 := by
    rw [integral_jointShadowSampleMeasure_of_bound (C := 1) S hS hD (measurable_const.indicator hE)
      (fun p ↦ by rw [Set.indicator_apply]; split_ifs <;> norm_num),
      integral_congr_ae hae0, Pi.zero_def, integral_zero]
  rw [show (E.indicator fun _ ↦ (1 : ℝ)) = E.indicator 1 from rfl, integral_indicator_one hE,
    measureReal_eq_zero_iff] at hint0; exact ae_iff.mpr hint0

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, FunLike.coe_zero, Pi.zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
end Helpers

/-! ### 1. QSRM Algorithm (Algorithm 1) -/

section QSRMAlgorithm
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
private lemma extFinset_nonempty {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) : hExtFin.toFinset.Nonempty :=
  hExtFin.toFinset_nonempty.mpr (extremeConceptClass_nonempty hC)

/-- Single-copy QSRM learner measuring `shadowSampleObservable S` and minimizing
`shadowEmpiricalLoss` over `extremeConceptClass C`. -/
def qsrmSingleLearner (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) : SingleCopyQuantumLearner d Y (fun _ _ ↦ ShadowOutcome d S) where
  singleMeas _ _ _ := shadowSampleObservable S hS.nonempty hS.unitary
  select _ ys ωs := Classical.choose <| Finset.exists_min_image hExtFin.toFinset
    (fun M ↦ shadowEmpiricalLoss S hS l M ys ωs) (extFinset_nonempty hC hExtFin)
/-- Definitional evaluation of `qsrmSingleLearner.singleMeas`. -/
@[simp, grind =] theorem qsrmSingleLearner_singleMeas (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (C : Set (QuantumObservable d Y)) (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) (n : ℕ) (ys : Fin n → Y)
    (i : Fin n) : (qsrmSingleLearner S hS C hC hExtFin l).singleMeas n ys i =
      shadowSampleObservable S hS.nonempty hS.unitary := by rfl
/-- Predictor returned by `qsrmSingleLearner` lies in `extremeConceptClass C`. -/
theorem qsrmSingleLearner_select_mem (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) (n : ℕ) (ys : Fin n → Y) (ωs : Fin n → ShadowOutcome d S) :
    (qsrmSingleLearner S hS C hC hExtFin l).select n ys ωs ∈ extremeConceptClass C :=
  hExtFin.mem_toFinset.mp (Classical.choose_spec <| Finset.exists_min_image hExtFin.toFinset
    (fun M ↦ shadowEmpiricalLoss S hS l M ys ωs) (extFinset_nonempty hC hExtFin)).1
/-- `qsrmSingleLearner` minimizes `shadowEmpiricalLoss` over `extremeConceptClass C`. -/
theorem shadowEmpiricalLoss_qsrmLearner_select_le (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (C : Set (QuantumObservable d Y)) (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) (n : ℕ) (ys : Fin n → Y)
    (ωs : Fin n → ShadowOutcome d S) {M : QuantumObservable d Y} (hM : M ∈ extremeConceptClass C) :
    shadowEmpiricalLoss S hS l ((qsrmSingleLearner S hS C hC hExtFin l).select n ys ωs) ys ωs ≤
      shadowEmpiricalLoss S hS l M ys ωs :=
  (Classical.choose_spec <| Finset.exists_min_image hExtFin.toFinset
    (fun M' ↦ shadowEmpiricalLoss S hS l M' ys ωs)
    (extFinset_nonempty hC hExtFin)).2 M (hExtFin.mem_toFinset.mpr hM)
/-- Collective `QuantumLearner` packaging of `qsrmSingleLearner`. -/
@[expose] def qsrmLearner (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) : QuantumLearner d Y :=
  (qsrmSingleLearner S hS C hC hExtFin l).toQuantumLearner
/-- Evaluation of `(qsrmLearner ...).select` via `qsrmSingleLearner.select`. -/
theorem qsrmLearner_select (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) (n : ℕ) (ys : Fin n → Y)
    (k : Fin ((qsrmLearner S hS C hC hExtFin l).numOutcomes n)) :
    (qsrmLearner S hS C hC hExtFin l).select n ys k = (qsrmSingleLearner S hS C hC hExtFin l).select
      n ys ((Fintype.equivFin (Fin n → ShadowOutcome d S)).symm k) := by rfl
/-- Any predictor selected by `qsrmLearner` lies in `extremeConceptClass C`. -/
theorem qsrmLearner_select_mem (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) (n : ℕ) (ys : Fin n → Y)
    (k : Fin ((qsrmLearner S hS C hC hExtFin l).numOutcomes n)) :
    (qsrmLearner S hS C hC hExtFin l).select n ys k ∈ extremeConceptClass C := by
  rw [qsrmLearner_select]; exact qsrmSingleLearner_select_mem S hS C hC hExtFin l n ys _
end QSRMAlgorithm

/-! ### 2. Extreme-Class Shadow-Norm Constants & Variance/Range Bounds -/

section ShadowConstants
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d] [Nonempty Y]
private lemma extProd_nonempty {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) :
    (Finset.univ : Finset (hExtFin.toFinset × Y)).Nonempty :=
  let ⟨M, hM⟩ := extremeConceptClass_nonempty hC
  ⟨(⟨M, hExtFin.mem_toFinset.mpr hM⟩, Classical.arbitrary Y), Finset.mem_univ _⟩

/-- Extreme-class squared shadow norm `max_{M ∈ C*, y ∈ Y} ‖traceless(L_M(y))‖_shadow²`. -/
def extremeClassShadowNormSq (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) : ℝ :=
  Finset.univ.sup' (extProd_nonempty hC hExtFin) fun p : hExtFin.toFinset × Y ↦
    shadowNormSq S hS (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l p.1.1 p.2)))
/-- Pointwise shadow-norm upper bound by `extremeClassShadowNormSq` for `M ∈ C*` and `y : Y`. -/
theorem shadowNormSq_tracelessPart_condLossOp_le (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) {M : QuantumObservable d Y}
    (hM : M ∈ extremeConceptClass C) (y : Y) :
    shadowNormSq S hS (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l M y))) ≤
      extremeClassShadowNormSq S hS C hC hExtFin l :=
  Finset.le_sup' (fun p : hExtFin.toFinset × Y ↦ shadowNormSq S hS
    (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l p.1.1 p.2))))
    (Finset.mem_univ (⟨M, hExtFin.mem_toFinset.mpr hM⟩, y))
/-- Least-upper-bound characterization for `extremeClassShadowNormSq`. -/
theorem extremeClassShadowNormSq_le_iff (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) {K : ℝ} :
    extremeClassShadowNormSq S hS C hC hExtFin l ≤ K ↔ ∀ M ∈ extremeConceptClass C, ∀ y : Y,
      shadowNormSq S hS (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l M y))) ≤ K :=
  ⟨fun h _ hM y ↦ (shadowNormSq_tracelessPart_condLossOp_le S hS hC hExtFin l hM y).trans h,
    fun h ↦ Finset.sup'_le (extProd_nonempty hC hExtFin) _
      fun p _ ↦ h p.1.1 (hExtFin.mem_toFinset.mp p.1.2) p.2⟩
/-- Nonnegativity of `extremeClassShadowNormSq`. -/
theorem extremeClassShadowNormSq_nonneg (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (C : Set (QuantumObservable d Y)) (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) :
    0 ≤ extremeClassShadowNormSq S hS C hC hExtFin l :=
  let ⟨_, hM⟩ := extremeConceptClass_nonempty hC
  (shadowNormSq_nonneg S hS _).trans
    (shadowNormSq_tracelessPart_condLossOp_le S hS hC hExtFin l hM (Classical.arbitrary Y))

/-- Maximum centered single-shadow range across `M ∈ extremeConceptClass C` and `y : Y`. -/
def extremeClassCenteredRange (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) : ℝ :=
  Finset.univ.sup' (extProd_nonempty hC hExtFin) fun p : hExtFin.toFinset × Y ↦
    shadowCenteredRange S hS (CStarMatrix.ofMatrix.symm (condLossOp l p.1.1 p.2))
/-- Pointwise centered-range bound by `extremeClassCenteredRange` for `M ∈ C*` and `y : Y`. -/
theorem shadowCenteredRange_condLossOp_le (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) {M : QuantumObservable d Y}
    (hM : M ∈ extremeConceptClass C) (y : Y) :
    shadowCenteredRange S hS (CStarMatrix.ofMatrix.symm (condLossOp l M y)) ≤
      extremeClassCenteredRange S hS C hC hExtFin l :=
  Finset.le_sup' (fun p : hExtFin.toFinset × Y ↦
    shadowCenteredRange S hS (CStarMatrix.ofMatrix.symm (condLossOp l p.1.1 p.2)))
    (Finset.mem_univ (⟨M, hExtFin.mem_toFinset.mpr hM⟩, y))
/-- Nonnegativity of `extremeClassCenteredRange`. -/
theorem extremeClassCenteredRange_nonneg (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (C : Set (QuantumObservable d Y)) (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) :
    0 ≤ extremeClassCenteredRange S hS C hC hExtFin l :=
  let ⟨_, hM⟩ := extremeConceptClass_nonempty hC
  (shadowCenteredRange_nonneg S hS _).trans
    (shadowCenteredRange_condLossOp_le S hS hC hExtFin l hM (Classical.arbitrary Y))

/-- Total QSRM variance bound `V_{C*} + B_l ^ 2 / 4` accounting for label variation. -/
def qsrmTotalVarianceBound (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) (B_l : ℝ) : ℝ :=
  extremeClassShadowNormSq S hS C hC hExtFin l + B_l ^ 2 / 4
/-- Pointwise evaluation of `qsrmTotalVarianceBound`. -/
@[simp, grind =] theorem qsrmTotalVarianceBound_apply (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (C : Set (QuantumObservable d Y)) (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) (B_l : ℝ) :
    qsrmTotalVarianceBound S hS C hC hExtFin l B_l =
      extremeClassShadowNormSq S hS C hC hExtFin l + B_l ^ 2 / 4 := by rfl
/-- Total centered range bound `extremeClassCenteredRange + B_l` for `singleShadowLoss`. -/
def qsrmRangeBound (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) (B_l : ℝ) : ℝ :=
  extremeClassCenteredRange S hS C hC hExtFin l + B_l
/-- Pointwise evaluation of `qsrmRangeBound`. -/
@[simp, grind =] theorem qsrmRangeBound_apply (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (C : Set (QuantumObservable d Y)) (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) (l : Y → Y → ℝ) (B_l : ℝ) :
    qsrmRangeBound S hS C hC hExtFin l B_l =
      extremeClassCenteredRange S hS C hC hExtFin l + B_l := by rfl
/-- Nonnegativity of `qsrmRangeBound` when `0 ≤ B_l`. -/
theorem qsrmRangeBound_nonneg (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (C : Set (QuantumObservable d Y)) (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) {B_l : ℝ} (hB_l : 0 ≤ B_l) :
    0 ≤ qsrmRangeBound S hS C hC hExtFin l B_l :=
  add_nonneg (extremeClassCenteredRange_nonneg S hS C hC hExtFin l) hB_l

/-- Variance of `singleShadowLoss` under `jointShadowSampleMeasure S hS D` is at most
`qsrmTotalVarianceBound` for every `M ∈ extremeConceptClass C`. -/
theorem variance_singleShadowLoss_le_qsrmTotalVarianceBound [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) {l : Y → Y → ℝ} {B_l : ℝ}
    (hl : IsBoundedLoss l B_l) {M : QuantumObservable d Y} (hM : M ∈ extremeConceptClass C) :
    Var[fun p : (Matrix d d ℂ × Y) × ShadowOutcome d S ↦ singleShadowLoss S hS l M p.1.2 p.2;
      jointShadowSampleMeasure S hS D] ≤ qsrmTotalVarianceBound S hS C hC hExtFin l B_l := by
  have hv := variance_singleShadowLoss_le S hS hD hl M
  have hsup := Finset.sup'_le (Finset.univ_nonempty : (Finset.univ : Finset Y).Nonempty)
    (fun y : Y ↦ shadowNormSq S hS (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l M y))))
    fun y _ ↦ shadowNormSq_tracelessPart_condLossOp_le S hS hC hExtFin l hM y
  rw [qsrmTotalVarianceBound_apply]; linarith

/-- Almost-everywhere centered range bound for `singleShadowLoss` around its mean `genLoss D l M`
under `jointShadowSampleMeasure S hS D`. -/
theorem ae_abs_singleShadowLoss_sub_genLoss_le_qsrmRangeBound [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) {l : Y → Y → ℝ} {B_l : ℝ}
    (hl : IsBoundedLoss l B_l) {M : QuantumObservable d Y} (hM : M ∈ extremeConceptClass C) :
    ∀ᵐ p ∂jointShadowSampleMeasure S hS D, |singleShadowLoss S hS l M p.1.2 p.2 -
      ∫ q, singleShadowLoss S hS l M q.1.2 q.2 ∂jointShadowSampleMeasure S hS D| ≤
        qsrmRangeBound S hS C hC hExtFin l B_l := by
  rw [integral_singleShadowLoss_eq_genLoss S hS hD l M, qsrmRangeBound_apply]
  filter_upwards [ae_isDensityMatrix_jointShadowSampleMeasure S hS hD] with p hp
  have h1 : |singleShadowLoss S hS l M p.1.2 p.2 - sampleLoss l M p.1| ≤
      extremeClassCenteredRange S hS C hC hExtFin l := by
    rw [singleShadowLoss_eq_re_trace_condLossOp, sampleLoss_eq_re_trace_condLossOp_mul,
      RCLike.re_eq_complex_re]
    exact (abs_re_trace_classicalShadow_sub_le S hS _ hp p.2).trans
      (shadowCenteredRange_condLossOp_le S hS hC hExtFin l hM p.1.2)
  rcases sampleLoss_mem_Icc hl M hp with ⟨_, _⟩; rcases genLoss_mem_Icc hD hl M with ⟨_, _⟩
  exact (abs_sub_le _ (sampleLoss l M p.1) _).trans
    (add_le_add h1 (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩))
end ShadowConstants

/-! ### 3. Theorem 1: QSRM Sample-Complexity Bounds -/

section QSRMTheorem
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]

/-- Deterministic ERM excess-loss bound for `qsrmSingleLearner`. -/
theorem qsrmSingleLearner_excessLoss_le_of_forall_empirical_close [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ) {n : ℕ}
    (ys : Fin n → Y) (ωs : Fin n → ShadowOutcome d S) {η : ℝ}
    (hη : ∀ M ∈ extremeConceptClass C, |shadowEmpiricalLoss S hS l M ys ωs - genLoss D l M| ≤ η) :
    genLoss D l ((qsrmSingleLearner S hS C hC hExtFin l).select n ys ωs) ≤
      optLoss D l C + 2 * η := by
  obtain ⟨M_opt, hM_opt, hopt⟩ := exists_mem_extremeConceptClass_genLoss_eq_optLoss hD l hC
  let M_hat := (qsrmSingleLearner S hS C hC hExtFin l).select n ys ωs
  have hmin := shadowEmpiricalLoss_qsrmLearner_select_le S hS C hC hExtFin l n ys ωs hM_opt
  have h1 := (abs_sub_le_iff.mp (hη M_hat
    (qsrmSingleLearner_select_mem S hS C hC hExtFin l n ys ωs))).2
  have h2 := (abs_sub_le_iff.mp (hη M_opt hM_opt)).1
  change genLoss D l M_hat ≤ optLoss D l C + 2 * η; linarith

/-- Deterministic ERM excess-loss bound for `qsrmLearner`. -/
theorem qsrmLearner_excessLoss_le_of_forall_empirical_close [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ) {n : ℕ}
    (ys : Fin n → Y) (k : Fin ((qsrmLearner S hS C hC hExtFin l).numOutcomes n)) {η : ℝ}
    (hη : ∀ M ∈ extremeConceptClass C, |shadowEmpiricalLoss S hS l M ys
      ((Fintype.equivFin (Fin n → ShadowOutcome d S)).symm k) - genLoss D l M| ≤ η) :
    genLoss D l ((qsrmLearner S hS C hC hExtFin l).select n ys k) ≤ optLoss D l C + 2 * η := by
  rw [qsrmLearner_select]
  exact qsrmSingleLearner_excessLoss_le_of_forall_empirical_close S hS hC hExtFin hD l ys _ hη

private lemma learnerFailProb_qsrmLearner_eq [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S) (C : Set (QuantumObservable d Y))
    (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ) (ε : ℝ) (n : ℕ) :
    learnerFailProb (qsrmLearner S hS C hC hExtFin l) D l C ε n =
      (Measure.pi fun _ : Fin n ↦ jointShadowSampleMeasure S hS D).real
        {z : Fin n → (Matrix d d ℂ × Y) × ShadowOutcome d S | optLoss D l C + ε ≤ genLoss D l
          ((qsrmSingleLearner S hS C hC hExtFin l).select n
            (fun i ↦ (z i).1.2) (fun i ↦ (z i).2))} := by
  have := hD.isProbabilityMeasure; have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  let L := qsrmSingleLearner S hS C hC hExtFin l
  let E : Set (Fin n → (Matrix d d ℂ × Y) × ShadowOutcome d S) :=
    {z | optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (z i).1.2) (fun i ↦ (z i).2))}
  have hE : MeasurableSet E := measurableSet_Ici.preimage ((measurable_of_finite
    fun p : (Fin n → Y) × (Fin n → ShadowOutcome d S) ↦ genLoss D l (L.select n p.1 p.2)).comp
    ((measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_fst.comp
      (measurable_pi_apply i))).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))))
  have hint := integral_pi_jointShadowSampleMeasure (C := 1) (n := n) S hS hD
    (F := E.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE)
    (fun z ↦ by rw [Set.indicator_apply]; split_ifs <;> norm_num)
  rw [show (E.indicator fun _ ↦ (1 : ℝ)) = E.indicator 1 from rfl,
    integral_indicator_one hE] at hint
  rw [hint, learnerFailProb_apply]
  refine integral_congr_ae ?_; filter_upwards [eval_pi_ae_isDensityMatrix hD n] with s hs
  let e := Fintype.equivFin (Fin n → ShadowOutcome d S)
  change (∑ k : Fin (Fintype.card (Fin n → ShadowOutcome d S)),
    {k' | optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (s i).2) (e.symm k'))}.indicator
      (fun k' ↦ bornProb (reindexObservable e (piProductObservable
        (L.singleMeas n (fun i ↦ (s i).2)))) (nSampleState (fun i ↦ (s i).1)) k') k) = _
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun ωs _ ↦ ?_
  by_cases h : optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (s i).2) ωs)
  · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, e.symm_apply_apply]; exact h),
      Set.indicator_of_mem (h : (fun i ↦ (s i, ωs i)) ∈ E), Pi.one_apply, mul_one,
      bornProb_reindexObservable, Equiv.symm_apply_apply]
    exact bornProb_piProductObservable_nSampleState _ (fun i ↦ (hs i).isHermitian) ωs
  · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, e.symm_apply_apply]; exact h),
      Set.indicator_of_notMem (h : (fun i ↦ (s i, ωs i)) ∉ E), mul_zero]

private lemma agnoQPACLearnsAt_qsrmLearner_of_tail [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) {ε δ : ℝ} (hε : 0 < ε) {N : ℕ}
    (htail : ∀ n > N, ∀ D : Measure (Matrix d d ℂ × Y), IsQuantumSampleDistribution D →
      (Measure.pi fun _ : Fin n ↦ jointShadowSampleMeasure S hS D).real {z | ∃ M : hExtFin.toFinset,
        ε / 3 ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, singleShadowLoss S hS l M.1 (z i).1.2 (z i).2) -
          (n : ℝ)⁻¹ * (∑ _i : Fin n, ∫ q, singleShadowLoss S hS l M.1 q.1.2 q.2
            ∂jointShadowSampleMeasure S hS D)|} ≤ δ) :
    AgnoQPACLearnsAt (qsrmLearner S hS C hC hExtFin l) C l ε δ N := by
  rw [agnoQPACLearnsAt_iff]; intro n hn_gt D hD
  have hn : 0 < n := Nat.zero_lt_of_lt hn_gt
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  rw [one_sub_le_learnerSuccessProb_iff _ hD l C ε δ n,
    learnerFailProb_qsrmLearner_eq S hS C hC hExtFin hD l ε n]
  refine (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)).trans (htail n hn_gt D hD)
  rw [Set.mem_ofPred_eq] at hz; by_contra hnot
  have hall : ∀ M ∈ extremeConceptClass C, |shadowEmpiricalLoss S hS l M
      (fun i ↦ (z i).1.2) (fun i ↦ (z i).2) - genLoss D l M| ≤ ε / 3 := fun M hM ↦ by
    have hlt := lt_of_not_ge fun hge ↦ hnot ⟨⟨M, hExtFin.mem_toFinset.mpr hM⟩, hge⟩
    have heq2 : (n : ℝ)⁻¹ * (∑ _i : Fin n, ∫ q, singleShadowLoss S hS l M q.1.2 q.2
        ∂jointShadowSampleMeasure S hS D) = genLoss D l M := by
      simp_rw [integral_singleShadowLoss_eq_genLoss S hS hD l M]
      simp [Nat.cast_ne_zero.mpr hn.ne']
    rw [← shadowEmpiricalLoss_apply, heq2] at hlt; exact hlt.le
  linarith [qsrmSingleLearner_excessLoss_le_of_forall_empirical_close S hS hC hExtFin hD l
    (fun i ↦ (z i).1.2) (fun i ↦ (z i).2) hall]

private lemma measurable_singleShadowLoss_joint' {d' Y' : Type*} [Fintype d'] [Fintype Y']
    [DecidableEq d'] [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (S : Finset (Matrix d' d' ℂ)) (hS : IsTomographicallyComplete S) (l : Y' → Y' → ℝ)
    (M : QuantumObservable d' Y') :
    Measurable fun p : (Matrix d' d' ℂ × Y') × ShadowOutcome d' S ↦
      singleShadowLoss S hS l M p.1.2 p.2 :=
  (measurable_of_finite fun q : Y' × ShadowOutcome d' S ↦ singleShadowLoss S hS l M q.1 q.2).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private lemma agnoQPACLearnsAt_qsrmLearner_of_bernstein_bounds [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {l : Y → Y → ℝ} {B_l V_up : ℝ} (hB_l : 0 ≤ B_l) (hl : IsBoundedLoss l B_l)
    (hV_nonneg : 0 ≤ V_up) (hV_le : extremeClassShadowNormSq S hS C hC hExtFin l ≤ V_up)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    AgnoQPACLearnsAt (qsrmLearner S hS C hC hExtFin l) C l ε δ (Nat.ceil (((2 * (V_up + B_l ^ 2 / 4)
      + 2 * qsrmRangeBound S hS C hC hExtFin l B_l * (ε / 3) / 3) / (ε / 3) ^ 2) *
        Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ))) := by
  refine agnoQPACLearnsAt_qsrmLearner_of_tail S hS hC hExtFin l hε fun n hn_gt D hD ↦ ?_
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  refine empiricalMean_union_bound_sample_complexity (B := qsrmRangeBound S hS C hC hExtFin l B_l)
    (V := V_up + B_l ^ 2 / 4) (Fintype.card_pos_iff.mpr (extFinset_nonempty hC hExtFin).to_subtype)
    (Nat.zero_lt_of_lt hn_gt) (fun _ ↦ jointShadowSampleMeasure S hS D)
    (fun M _ ↦ measurable_singleShadowLoss_joint' S hS l M.1)
    (qsrmRangeBound_nonneg S hS C hC hExtFin l hB_l) (by positivity) (by positivity) hδ
    (fun M _ ↦ ae_abs_singleShadowLoss_sub_genLoss_le_qsrmRangeBound S hS hC hExtFin hD hl
      (hExtFin.mem_toFinset.mp M.2))
    (fun M _ ↦ (variance_singleShadowLoss_le_qsrmTotalVarianceBound S hS hC hExtFin hD hl
      (hExtFin.mem_toFinset.mp M.2)).trans (by rw [qsrmTotalVarianceBound_apply]; linarith)) ?_
  rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hExtFin]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_gt.le)

private lemma agnoQPACLearnsAt_qsrmLearner_of_small_deviation_bounds [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) {l : Y → Y → ℝ} {B_l V_up : ℝ}
    (hl : IsBoundedLoss l B_l) (hB_pos : 0 < qsrmRangeBound S hS C hC hExtFin l B_l)
    (hV_pos : 0 < V_up + B_l ^ 2 / 4)
    (hV_le : extremeClassShadowNormSq S hS C hC hExtFin l ≤ V_up) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ)
    (hε_le : ε / 3 ≤ 2 * (V_up + B_l ^ 2 / 4) / qsrmRangeBound S hS C hC hExtFin l B_l) :
    AgnoQPACLearnsAt (qsrmLearner S hS C hC hExtFin l) C l ε δ
      (Nat.ceil ((36 * (V_up + B_l ^ 2 / 4) / ε ^ 2) *
        Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ))) := by
  refine agnoQPACLearnsAt_qsrmLearner_of_tail S hS hC hExtFin l hε fun n hn_gt D hD ↦ ?_
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  refine empiricalMean_union_bound_sample_complexity_four_mul_var
    (B := qsrmRangeBound S hS C hC hExtFin l B_l) (V := V_up + B_l ^ 2 / 4)
    (Fintype.card_pos_iff.mpr (extFinset_nonempty hC hExtFin).to_subtype) (Nat.zero_lt_of_lt hn_gt)
    (fun _ ↦ jointShadowSampleMeasure S hS D)
    (fun M _ ↦ measurable_singleShadowLoss_joint' S hS l M.1) hB_pos hV_pos (by positivity) hε_le hδ
    (fun M _ ↦ ae_abs_singleShadowLoss_sub_genLoss_le_qsrmRangeBound S hS hC hExtFin hD hl
      (hExtFin.mem_toFinset.mp M.2))
    (fun M _ ↦ (variance_singleShadowLoss_le_qsrmTotalVarianceBound S hS hC hExtFin hD hl
      (hExtFin.mem_toFinset.mp M.2)).trans (by rw [qsrmTotalVarianceBound_apply]; linarith)) ?_
  rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hExtFin,
    show 4 * (V_up + B_l ^ 2 / 4) / (ε / 3) ^ 2 = 36 * (V_up + B_l ^ 2 / 4) / ε ^ 2 by ring]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_gt.le)

/-- Bernstein agnostic QPAC learning guarantee for `qsrmLearner`. -/
theorem agnoQPACLearnsAt_qsrmLearner_bernstein [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {l : Y → Y → ℝ} {B_l : ℝ} (hB_l : 0 ≤ B_l) (hl : IsBoundedLoss l B_l) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    AgnoQPACLearnsAt (qsrmLearner S hS C hC hExtFin l) C l ε δ
      (Nat.ceil (((2 * qsrmTotalVarianceBound S hS C hC hExtFin l B_l +
          2 * qsrmRangeBound S hS C hC hExtFin l B_l * (ε / 3) / 3) / (ε / 3) ^ 2) *
        Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ))) := by
  simpa only [qsrmTotalVarianceBound_apply] using
    agnoQPACLearnsAt_qsrmLearner_of_bernstein_bounds S hS hC hExtFin hB_l hl
      (extremeClassShadowNormSq_nonneg S hS C hC hExtFin l) le_rfl hε hδ

/-- Small-deviation agnostic QPAC guarantee for `qsrmLearner` when `ε / 3 ≤ 2 V_tot / B_tot`. -/
theorem agnoQPACLearnsAt_qsrmLearner_small_deviation [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {l : Y → Y → ℝ} {B_l : ℝ} (hl : IsBoundedLoss l B_l)
    (hB_pos : 0 < qsrmRangeBound S hS C hC hExtFin l B_l)
    (hV_pos : 0 < qsrmTotalVarianceBound S hS C hC hExtFin l B_l) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hε_le : ε / 3 ≤ 2 * qsrmTotalVarianceBound S hS C hC hExtFin l B_l /
      qsrmRangeBound S hS C hC hExtFin l B_l) :
    AgnoQPACLearnsAt (qsrmLearner S hS C hC hExtFin l) C l ε δ
      (Nat.ceil ((36 * qsrmTotalVarianceBound S hS C hC hExtFin l B_l / ε ^ 2) *
        Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ))) := by
  rw [qsrmTotalVarianceBound_apply] at hV_pos hε_le ⊢
  exact agnoQPACLearnsAt_qsrmLearner_of_small_deviation_bounds S hS hC hExtFin hl hB_pos
    hV_pos le_rfl hε hδ hε_le

/-- Bernstein sample-complexity upper bound for any concept class with finite extreme points. -/
theorem quantumSampleComplexity_le_qsrm_bernstein [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {l : Y → Y → ℝ} {B_l : ℝ} (hB_l : 0 ≤ B_l) (hl : IsBoundedLoss l B_l) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    quantumSampleComplexity C l ε δ ≤
      Nat.ceil (((2 * qsrmTotalVarianceBound S hS C hC hExtFin l B_l +
          2 * qsrmRangeBound S hS C hC hExtFin l B_l * (ε / 3) / 3) / (ε / 3) ^ 2) *
        Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ)) :=
  quantumSampleComplexity_le_of_agnoQPACLearnsAt
    (agnoQPACLearnsAt_qsrmLearner_bernstein S hS hC hExtFin hB_l hl hε hδ)

/-- Small-deviation sample-complexity upper bound `⌈(36 V_tot / ε²) log(2 |C*| / δ)⌉₊`. -/
theorem quantumSampleComplexity_le_qsrm_small_deviation [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {l : Y → Y → ℝ} {B_l : ℝ} (hl : IsBoundedLoss l B_l)
    (hB_pos : 0 < qsrmRangeBound S hS C hC hExtFin l B_l)
    (hV_pos : 0 < qsrmTotalVarianceBound S hS C hC hExtFin l B_l) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hε_le : ε / 3 ≤ 2 * qsrmTotalVarianceBound S hS C hC hExtFin l B_l /
      qsrmRangeBound S hS C hC hExtFin l B_l) :
    quantumSampleComplexity C l ε δ ≤
      Nat.ceil ((36 * qsrmTotalVarianceBound S hS C hC hExtFin l B_l / ε ^ 2) *
        Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ)) :=
  quantumSampleComplexity_le_of_agnoQPACLearnsAt
    (agnoQPACLearnsAt_qsrmLearner_small_deviation S hS hC hExtFin hl hB_pos hV_pos hε hδ hε_le)

/-- `qsrmLearner` satisfies `AgnoQPACLearnsWith` with the Bernstein sample-complexity bound. -/
theorem agnoQPACLearnsWith_qsrmLearner [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {l : Y → Y → ℝ} {B_l : ℝ} (hB_l : 0 ≤ B_l) (hl : IsBoundedLoss l B_l) :
    AgnoQPACLearnsWith (qsrmLearner S hS C hC hExtFin l) C l
      (fun ε δ ↦ Nat.ceil (((2 * qsrmTotalVarianceBound S hS C hC hExtFin l B_l +
          2 * qsrmRangeBound S hS C hC hExtFin l B_l * (ε / 3) / 3) / (ε / 3) ^ 2) *
        Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ))) := by
  rw [agnoQPACLearnsWith_iff]
  exact fun _ hε _ hδ ↦ agnoQPACLearnsAt_qsrmLearner_bernstein S hS hC hExtFin hB_l hl hε.1 hδ.1

/-- Any nonempty class with finite extreme points and a tomographically complete ensemble `S` is
agnostically QPAC learnable under bounded loss. -/
theorem isAgnoQPACLearnable_of_finite_extremeConceptClass [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    {l : Y → Y → ℝ} {B_l : ℝ} (hB_l : 0 ≤ B_l) (hl : IsBoundedLoss l B_l) :
    IsAgnoQPACLearnable C l := by
  rw [isAgnoQPACLearnable_iff]
  exact ⟨qsrmLearner S hS C hC hExtFin l, _, agnoQPACLearnsWith_qsrmLearner S hS hC hExtFin hB_l hl⟩

/-- Unconditional single-qubit (`Fin 2`) agnostic QPAC learnability via `singleQubitClifford`
whenever `extremeConceptClass C` is finite. -/
theorem isAgnoQPACLearnable_qubit_of_finite_extremeConceptClass [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {C : Set (QuantumObservable (Fin 2) Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) {l : Y → Y → ℝ} {B_l : ℝ} (hB_l : 0 ≤ B_l)
    (hl : IsBoundedLoss l B_l) : IsAgnoQPACLearnable C l :=
  isAgnoQPACLearnable_of_finite_extremeConceptClass Matrix.singleQubitClifford
    (isTomographicallyComplete_of_isUnitaryDesign_three
      Matrix.isUnitaryDesign_three_singleQubitClifford) hC hExtFin hB_l hl
end QSRMTheorem

/-! ### 4. Corollary 1: Bounded-HS Upper Bound, Classical Embedding & Fano Lower Bounds -/

section BoundedHSUpperBound
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]

/-- Centering an observable only decreases its squared Hilbert–Schmidt norm: for Hermitian `A`,
`Re(tr(tracelessPart A ^ 2)) ≤ Re(tr(A ^ 2))`. -/
theorem trace_mul_tracelessPart_le {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (tracelessPart A * tracelessPart A).trace.re ≤ (A * A).trace.re := by
  by_cases hd : Fintype.card d = 0
  · have : IsEmpty d := Fintype.card_eq_zero_iff.mp hd; simp [Matrix.trace]
  have hstar : star A.trace = A.trace := by rw [← Matrix.trace_conjTranspose, hA.eq]
  have htr_eq : A.trace = (A.trace.re : ℂ) := (Complex.conj_eq_iff_re.mp hstar).symm
  let N : ℝ := Fintype.card d; let t : ℝ := A.trace.re; let c : ℝ := t / N
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsq : tracelessPart A * tracelessPart A =
      A * A - ((2 * c : ℝ) : ℂ) • A + ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    rw [tracelessPart_def, show A.trace / (Fintype.card d : ℂ) = (c : ℂ) by
      rw [htr_eq]; simp only [c, N]; push_cast; rfl]
    ext i j; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.mul_one,
      Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, htr_eq]
  simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  change (A * A).trace.re - 2 * c * t + c ^ 2 * N ≤ (A * A).trace.re
  rw [show (A * A).trace.re - 2 * c * t + c ^ 2 * N = (A * A).trace.re - t ^ 2 / N by
    dsimp only [c]; field_simp [hN_pos.ne']; ring]
  linarith [show 0 ≤ t ^ 2 / N by positivity]

/-- Under any unitary 3-design `S`, if `condLossOp l M y` has squared Hilbert–Schmidt norm at
most `K_hs` across `M ∈ C*` and `y : Y`, then `extremeClassShadowNormSq ≤ 3 * K_hs`. -/
theorem extremeClassShadowNormSq_le_three_mul_of_isUnitaryDesign_three [Nonempty Y]
    {S : Finset (Matrix d d ℂ)} (h3 : Matrix.IsUnitaryDesign 3 S)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite)
    (l : Y → Y → ℝ) {K_hs : ℝ} (hK : ∀ M ∈ extremeConceptClass C, ∀ y : Y,
      (CStarMatrix.ofMatrix.symm (condLossOp l M y) *
        CStarMatrix.ofMatrix.symm (condLossOp l M y)).trace.re ≤ K_hs) :
    extremeClassShadowNormSq S (isTomographicallyComplete_of_isUnitaryDesign_three h3)
      C hC hExtFin l ≤ 3 * K_hs := by
  rw [extremeClassShadowNormSq_le_iff]; intro M hM y
  have hA := isHermitian_ofMatrix_symm_condLossOp l M y
  linarith [shadowNormSq_le_three_trace_sq_of_isUnitaryDesign_three h3
    (isHermitian_tracelessPart hA), trace_mul_tracelessPart_le hA, hK M hM y]

/-- Bounded Hilbert–Schmidt Bernstein sample-complexity bound via any unitary 3-design `S`. -/
theorem quantumSampleComplexity_le_hs_bernstein_of_isUnitaryDesign_three [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {S : Finset (Matrix d d ℂ)}
    (h3 : Matrix.IsUnitaryDesign 3 S) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) {l : Y → Y → ℝ} {B_l K_hs : ℝ} (hB_l : 0 ≤ B_l)
    (hK_nonneg : 0 ≤ 3 * K_hs) (hl : IsBoundedLoss l B_l)
    (hK : ∀ M ∈ extremeConceptClass C, ∀ y : Y, (CStarMatrix.ofMatrix.symm (condLossOp l M y) *
      CStarMatrix.ofMatrix.symm (condLossOp l M y)).trace.re ≤ K_hs)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    quantumSampleComplexity C l ε δ ≤ Nat.ceil (((2 * (3 * K_hs + B_l ^ 2 / 4) +
      2 * qsrmRangeBound S (isTomographicallyComplete_of_isUnitaryDesign_three h3)
        C hC hExtFin l B_l * (ε / 3) / 3) / (ε / 3) ^ 2) *
      Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ)) :=
  quantumSampleComplexity_le_of_agnoQPACLearnsAt
    (agnoQPACLearnsAt_qsrmLearner_of_bernstein_bounds S
      (isTomographicallyComplete_of_isUnitaryDesign_three h3) hC hExtFin hB_l hl hK_nonneg
      (extremeClassShadowNormSq_le_three_mul_of_isUnitaryDesign_three h3 hC hExtFin l hK) hε hδ)

/-- Bounded Hilbert–Schmidt small-deviation sample-complexity bound via any unitary 3-design `S`:
under `hε_le` (whose denominator `qsrmRangeBound` depends on `S` and Hilbert-space dimension), the
sample-complexity bound scales as `O(log |C*|)` in terms of `K_hs`, `B_l`, `ε`, and `δ`. -/
theorem quantumSampleComplexity_le_hs_small_deviation_of_isUnitaryDesign_three [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {S : Finset (Matrix d d ℂ)}
    (h3 : Matrix.IsUnitaryDesign 3 S) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty)
    (hExtFin : (extremeConceptClass C).Finite) {l : Y → Y → ℝ} {B_l K_hs : ℝ}
    (hl : IsBoundedLoss l B_l) (hB_pos : 0 < qsrmRangeBound S
      (isTomographicallyComplete_of_isUnitaryDesign_three h3) C hC hExtFin l B_l)
    (hV_pos : 0 < 3 * K_hs + B_l ^ 2 / 4) (hK : ∀ M ∈ extremeConceptClass C, ∀ y : Y,
      (CStarMatrix.ofMatrix.symm (condLossOp l M y) *
        CStarMatrix.ofMatrix.symm (condLossOp l M y)).trace.re ≤ K_hs)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hε_le : ε / 3 ≤ 2 * (3 * K_hs + B_l ^ 2 / 4) /
      qsrmRangeBound S (isTomographicallyComplete_of_isUnitaryDesign_three h3) C hC hExtFin l B_l) :
    quantumSampleComplexity C l ε δ ≤ Nat.ceil ((36 * (3 * K_hs + B_l ^ 2 / 4) / ε ^ 2) *
      Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ)) :=
  quantumSampleComplexity_le_of_agnoQPACLearnsAt
    (agnoQPACLearnsAt_qsrmLearner_of_small_deviation_bounds S
      (isTomographicallyComplete_of_isUnitaryDesign_three h3) hC hExtFin hl hB_pos hV_pos
      (extremeClassShadowNormSq_le_three_mul_of_isUnitaryDesign_three h3 hC hExtFin l hK)
      hε hδ hε_le)

/-- Single-qubit (`Fin 2`) specialization of the bounded Hilbert–Schmidt Bernstein sample-complexity
bound using `Matrix.singleQubitClifford`. -/
theorem quantumSampleComplexity_le_hs_bernstein_singleQubitClifford [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {C : Set (QuantumObservable (Fin 2) Y)}
    (hC : C.Nonempty) (hExtFin : (extremeConceptClass C).Finite) {l : Y → Y → ℝ} {B_l K_hs : ℝ}
    (hB_l : 0 ≤ B_l) (hK_nonneg : 0 ≤ 3 * K_hs) (hl : IsBoundedLoss l B_l)
    (hK : ∀ M ∈ extremeConceptClass C, ∀ y : Y, (CStarMatrix.ofMatrix.symm (condLossOp l M y) *
      CStarMatrix.ofMatrix.symm (condLossOp l M y)).trace.re ≤ K_hs) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    quantumSampleComplexity C l ε δ ≤ Nat.ceil (((2 * (3 * K_hs + B_l ^ 2 / 4) +
      2 * qsrmRangeBound Matrix.singleQubitClifford
        (isTomographicallyComplete_of_isUnitaryDesign_three
          Matrix.isUnitaryDesign_three_singleQubitClifford) C hC hExtFin l B_l * (ε / 3) / 3) /
        (ε / 3) ^ 2) * Real.log (2 * ((extremeConceptClass C).ncard : ℝ) / δ)) :=
  quantumSampleComplexity_le_hs_bernstein_of_isUnitaryDesign_three
    Matrix.isUnitaryDesign_three_singleQubitClifford hC hExtFin hB_l hK_nonneg hl hK hε hδ
end BoundedHSUpperBound

section ClassicalEmbedding

/-- Computational-basis pure density matrix `|x⟩⟨x|` associated with classical input `x : X`. -/
def basisDensityMatrix {X : Type*} [DecidableEq X] (x : X) : Matrix X X ℂ :=
  Matrix.single x x 1
/-- Entry evaluation of `basisDensityMatrix`. -/
@[simp, grind =] theorem basisDensityMatrix_apply {X : Type*} [DecidableEq X]
    (x i j : X) : basisDensityMatrix x i j = if i = x ∧ j = x then 1 else 0 := by
  simp [basisDensityMatrix, Matrix.single_apply, eq_comm]
/-- Every computational-basis matrix `basisDensityMatrix x` is a density matrix. -/
theorem isDensityMatrix_basisDensityMatrix {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (basisDensityMatrix x).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, show basisDensityMatrix x = Matrix.diagonal (fun i ↦
      if i = x then (1 : ℂ) else 0) by
    ext i j; simp only [basisDensityMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact False.elim (hij rfl)]
  exact ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by split_ifs <;> simp, by simp [Matrix.trace]⟩
private lemma isDensityMatrix_ofMatrix_basis {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix (basisDensityMatrix x)) := by
  rw [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
  exact isDensityMatrix_basisDensityMatrix x
private lemma bornProb_ofFintype_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : QuantumObservable X Y) (x : X) :
    ∑ ŷ : Y, ENNReal.ofReal (bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) ŷ) = 1 := by
  have hdm := isDensityMatrix_ofMatrix_basis x
  rw [← ENNReal.ofReal_sum_of_nonneg fun ŷ _ ↦ bornProb_nonneg _ hdm ŷ,
    sum_bornProb_eq_one _ hdm, ENNReal.ofReal_one]
private lemma trace_mul_basisDensityMatrix {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℂ) (x : X) : (M * basisDensityMatrix x).trace = M x x := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, basisDensityMatrix_apply]
  rw [Finset.sum_eq_single x (fun i _ hi ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hi])
    (fun hx ↦ absurd (Finset.mem_univ x) hx),
    Finset.sum_eq_single x (fun k _ hk ↦ by simp [hk]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp
private lemma measurable_basisPair {X Y : Type*} [Finite X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] :
    Measurable (fun q : X × Y ↦ (basisDensityMatrix q.1, q.2)) :=
  ((measurable_of_finite basisDensityMatrix).comp measurable_fst).prodMk measurable_snd

/-- Diagonal POVM `M^f` encoding a classical classifier `f : X → Y` in the computational basis. -/
def classicalConceptObservable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (f : X → Y) : QuantumObservable X Y :=
  QuantumObservable.mk
    (fun ŷ ↦ CStarMatrix.ofMatrix (Matrix.diagonal fun x ↦ if f x = ŷ then (1 : ℂ) else 0))
    (fun ŷ ↦ by rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply,
      Matrix.posSemidef_diagonal_iff]; intro x; split_ifs <;> simp)
    (by
      have hsum : (∑ ŷ : Y, Matrix.diagonal fun x ↦ if f x = ŷ then (1 : ℂ) else 0) = 1 := by
        ext i j; rw [Matrix.sum_apply]; by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq]
        · simp [hij, Matrix.one_apply_ne hij]
      change (∑ ŷ : Y, (CStarMatrix.ofMatrixₗ (R := ℂ))
        (Matrix.diagonal fun x ↦ if f x = ŷ then (1 : ℂ) else 0)) = CStarMatrix.ofMatrix 1
      rw [← map_sum, hsum]; rfl)
/-- Effect evaluation of `classicalConceptObservable f` at outcome `ŷ`. -/
@[simp, grind =] theorem classicalConceptObservable_apply {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y) (ŷ : Y) : classicalConceptObservable f ŷ =
      CStarMatrix.ofMatrix (Matrix.diagonal fun x ↦ if f x = ŷ then (1 : ℂ) else 0) := by rfl
/-- Injectivity of `classicalConceptObservable`. -/
theorem classicalConceptObservable_injective {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] :
    Function.Injective (classicalConceptObservable (X := X) (Y := Y)) := by
  intro f₁ f₂ h; ext x
  have h1 := congr_arg
    (fun M : QuantumObservable X Y ↦ (CStarMatrix.ofMatrix.symm (M (f₁ x))) x x) h
  simp only [classicalConceptObservable_apply, Equiv.symm_apply_apply,
    Matrix.diagonal_apply_eq, ite_true] at h1
  by_contra hne; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne] at h1
  exact one_ne_zero h1
/-- Born-rule probability of `classicalConceptObservable f` on `basisDensityMatrix x`. -/
theorem bornProb_classicalConceptObservable_basisDensityMatrix {X Y : Type*} [Fintype X]
    [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y) (x : X) (ŷ : Y) :
    bornProb (classicalConceptObservable f) (CStarMatrix.ofMatrix (basisDensityMatrix x)) ŷ =
      if f x = ŷ then 1 else 0 := by
  rw [bornProb_ofMatrix, classicalConceptObservable_apply, Equiv.symm_apply_apply,
    Matrix.trace_mul_comm, trace_mul_basisDensityMatrix, Matrix.diagonal_apply_eq]
  split_ifs <;> simp
/-- Single-sample loss of `classicalConceptObservable f` on `(basisDensityMatrix x, y)`. -/
theorem sampleLoss_classicalConceptObservable_basisDensityMatrix {X Y : Type*} [Fintype X]
    [Fintype Y] [DecidableEq X] [DecidableEq Y] (l : Y → Y → ℝ) (f : X → Y) (x : X) (y : Y) :
    sampleLoss l (classicalConceptObservable f) (basisDensityMatrix x, y) = l y (f x) := by
  rw [sampleLoss_apply]; simp only [bornProb_classicalConceptObservable_basisDensityMatrix,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Quantum sample distribution embedded from a classical distribution `p` on `X × Y` via
`(x, y) ↦ (|x⟩⟨x|, y)`. -/
def quantumOfClassicalMeasure {X Y : Type*} [DecidableEq X] [MeasurableSpace X]
    [MeasurableSpace Y] (p : Measure (X × Y)) : Measure (Matrix X X ℂ × Y) :=
  p.map fun q ↦ (basisDensityMatrix q.1, q.2)
/-- Definitional unfolding of `quantumOfClassicalMeasure`. -/
theorem quantumOfClassicalMeasure_def {X Y : Type*} [DecidableEq X] [MeasurableSpace X]
    [MeasurableSpace Y] (p : Measure (X × Y)) :
    quantumOfClassicalMeasure p = p.map (fun q ↦ (basisDensityMatrix q.1, q.2)) := by rfl
/-- Embedding any classical probability measure `p` on `X × Y` yields a valid quantum sample
distribution. -/
theorem isQuantumSampleDistribution_quantumOfClassicalMeasure {X Y : Type*} [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (p : Measure (X × Y)) [IsProbabilityMeasure p] :
    IsQuantumSampleDistribution (quantumOfClassicalMeasure p) := by
  rw [isQuantumSampleDistribution_iff, quantumOfClassicalMeasure_def]
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_basisPair.aemeasurable).mpr
    inferInstance, ?_⟩
  change ∀ᵐ s ∂p.map (fun q ↦ (basisDensityMatrix q.1, q.2)),
    s.1 ∈ {ρ : Matrix X X ℂ | ρ.IsDensityMatrix}
  rw [ae_map_iff measurable_basisPair.aemeasurable (measurableSet_isDensityMatrix.preimage
    measurable_fst)]
  exact Filter.Eventually.of_forall fun q ↦ isDensityMatrix_basisDensityMatrix q.1
/-- Generalization loss of `classicalConceptObservable f` under `quantumOfClassicalMeasure p`
equals `∫ q, l q.2 (f q.1) ∂p`. -/
theorem genLoss_quantumOfClassicalMeasure_classicalConceptObservable {X Y : Type*} [Fintype X]
    [Fintype Y] [DecidableEq X] [DecidableEq Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : Measure (X × Y)) (l : Y → Y → ℝ)
    (f : X → Y) : genLoss (quantumOfClassicalMeasure p) l (classicalConceptObservable f) =
      ∫ q, l q.2 (f q.1) ∂p := by
  rw [genLoss_apply, quantumOfClassicalMeasure_def, integral_map measurable_basisPair.aemeasurable
    (measurable_sampleLoss l _).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦
    sampleLoss_classicalConceptObservable_basisDensityMatrix l f q.1 q.2)

/-- A randomized classical learning algorithm on finite input space `X` and label space `Y`. -/
structure ClassicalLearner (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- Number of internal random choices at sample size `n`. -/
  numOutcomes : ℕ → ℕ
  /-- Sampling probability of outcome `k` given `n` classical training pairs. -/
  prob : (n : ℕ) → (Fin n → X × Y) → Fin (numOutcomes n) → ℝ
  /-- Nonnegativity of outcome probabilities. -/
  prob_nonneg : ∀ n xs k, 0 ≤ prob n xs k
  /-- Outcome probabilities sum to `1`. -/
  sum_prob_eq_one : ∀ n xs, ∑ k : Fin (numOutcomes n), prob n xs k = 1
  /-- Randomized classifier selected given training pairs and internal outcome `k`. -/
  select : (n : ℕ) → (Fin n → X × Y) → Fin (numOutcomes n) → (X → PMF Y)
/-- Expected classical loss of a randomized predictor `h : X → PMF Y` under distribution `p`. -/
def classicalGenLoss {X Y : Type*} [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (p : Measure (X × Y)) (l : Y → Y → ℝ) (h : X → PMF Y) : ℝ :=
  ∫ q, (∑ ŷ : Y, l q.2 ŷ * (h q.1 ŷ).toReal) ∂p
/-- Optimal classical loss over a deterministic concept class `F : Set (X → Y)`. -/
def classicalOptLoss {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Measure (X × Y)) (l : Y → Y → ℝ) (F : Set (X → Y)) : ℝ :=
  sInf ((fun f : X → Y ↦ ∫ q, l q.2 (f q.1) ∂p) '' F)
/-- Classical PAC success probability of `A_cl` on `n` i.i.d. samples from `p`. -/
def classicalSuccessProb {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] (A_cl : ClassicalLearner X Y) (p : Measure (X × Y)) (l : Y → Y → ℝ)
    (F : Set (X → Y)) (ε : ℝ) (n : ℕ) : ℝ :=
  ∫ xs : Fin n → X × Y, (∑ k : Fin (A_cl.numOutcomes n), {k' : Fin (A_cl.numOutcomes n) |
    classicalGenLoss p l (A_cl.select n xs k') < classicalOptLoss p l F + ε}.indicator
      (fun k' ↦ A_cl.prob n xs k') k) ∂Measure.pi (fun _ : Fin n ↦ p)
/-- Classical agnostic PAC learnability at `(ε, δ, N)`. -/
def ClassicalAgnoQPACLearnsAt {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] (A_cl : ClassicalLearner X Y) (F : Set (X → Y)) (l : Y → Y → ℝ)
    (ε δ : ℝ) (N : ℕ) : Prop :=
  ∀ n > N, ∀ p : Measure (X × Y),
    IsProbabilityMeasure p → 1 - δ ≤ classicalSuccessProb A_cl p l F ε n
/-- Classical agnostic PAC sample complexity of `F` under loss `l`. -/
def classicalSampleComplexity {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] (F : Set (X → Y)) (l : Y → Y → ℝ) (ε δ : ℝ) : ℕ :=
  sInf { N : ℕ | ∃ A_cl : ClassicalLearner X Y, ClassicalAgnoQPACLearnsAt A_cl F l ε δ N }

private def classicalOfQuantumLearner {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : QuantumLearner X Y) : ClassicalLearner X Y where
  numOutcomes := A.numOutcomes
  prob n xs k :=
    bornProb (A.meas n (fun i ↦ (xs i).2)) (nSampleState (fun i ↦ basisDensityMatrix (xs i).1)) k
  prob_nonneg n xs k := bornProb_nonneg (A.meas n (fun i ↦ (xs i).2))
    (isDensityMatrix_nSampleState fun i ↦ isDensityMatrix_basisDensityMatrix (xs i).1) k
  sum_prob_eq_one n xs := sum_bornProb_eq_one (A.meas n (fun i ↦ (xs i).2))
    (isDensityMatrix_nSampleState fun i ↦ isDensityMatrix_basisDensityMatrix (xs i).1)
  select n xs k x := PMF.ofFintype (fun ŷ ↦ ENNReal.ofReal
    (bornProb (A.select n (fun i ↦ (xs i).2) k) (CStarMatrix.ofMatrix (basisDensityMatrix x)) ŷ))
    (bornProb_ofFintype_sum _ x)

/-- Quantum sample complexity of `classicalConceptObservable '' F` is at least the classical
agnostic PAC sample complexity of `F` whenever a quantum learner exists. -/
theorem classicalToQuantumSampleComplexity_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (F : Set (X → Y)) (l : Y → Y → ℝ) (ε δ : ℝ)
    (hex : ∃ N, ∃ A : QuantumLearner X Y,
      AgnoQPACLearnsAt A (classicalConceptObservable '' F) l ε δ N) :
    classicalSampleComplexity F l ε δ ≤
      quantumSampleComplexity (classicalConceptObservable '' F) l ε δ := by
  obtain ⟨N₀, A₀, h₀⟩ := hex; rw [quantumSampleComplexity_apply]
  refine le_csInf ⟨N₀, A₀, h₀⟩ fun N ⟨A, hA⟩ ↦
    Nat.sInf_le ⟨classicalOfQuantumLearner A, fun n hn p hp ↦ ?_⟩
  let D := quantumOfClassicalMeasure p
  have hD : IsQuantumSampleDistribution D := isQuantumSampleDistribution_quantumOfClassicalMeasure p
  have hopt : optLoss D l (classicalConceptObservable '' F) = classicalOptLoss p l F := by
    rw [optLoss_apply, classicalOptLoss]; congr 1; ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, heq⟩ ↦ ⟨f, hf, by
      rwa [genLoss_quantumOfClassicalMeasure_classicalConceptObservable] at heq⟩,
      fun ⟨f, hf, heq⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, by
        rwa [genLoss_quantumOfClassicalMeasure_classicalConceptObservable]⟩⟩
  have hsucc : classicalSuccessProb (classicalOfQuantumLearner A) p l F ε n =
      learnerSuccessProb A D l (classicalConceptObservable '' F) ε n := by
    rw [learnerSuccessProb_apply]
    have hmeas_pi : Measurable fun x : Fin n → X × Y ↦
        fun i ↦ (basisDensityMatrix (x i).1, (x i).2) :=
      measurable_pi_iff.mpr fun i ↦ measurable_basisPair.comp (measurable_pi_apply i)
    have hpi : Measure.pi (fun _ : Fin n ↦ D) =
        (Measure.pi fun _ : Fin n ↦ p).map (fun x i ↦ (basisDensityMatrix (x i).1, (x i).2)) := by
      rw [show D = p.map (fun q ↦ (basisDensityMatrix q.1, q.2)) from
        quantumOfClassicalMeasure_def p,
        Measure.pi_map_pi fun _ ↦ measurable_basisPair.aemeasurable]
    rw [hpi, integral_map hmeas_pi.aemeasurable
        (measurable_sum_bornProb_indicator (A.meas n) fun ys k' ↦ genLoss D l (A.select n ys k') <
          optLoss D l (classicalConceptObservable '' F) + ε).aestronglyMeasurable,
      classicalSuccessProb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun xs ↦ ?_)
    dsimp only [classicalOfQuantumLearner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hg_eq : genLoss D l (A.select n (fun i ↦ (xs i).2) k) =
        classicalGenLoss p l ((classicalOfQuantumLearner A).select n xs k) := by
      rw [genLoss_apply, show D = p.map (fun q ↦ (basisDensityMatrix q.1, q.2)) from
        quantumOfClassicalMeasure_def p, integral_map
        measurable_basisPair.aemeasurable (measurable_sampleLoss l _).aestronglyMeasurable,
        classicalGenLoss]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [sampleLoss_apply]; refine Finset.sum_congr rfl fun ŷ _ ↦ ?_
        simp only [classicalOfQuantumLearner, PMF.ofFintype_apply,
          ENNReal.toReal_ofReal (bornProb_nonneg _ (isDensityMatrix_ofMatrix_basis q.1) ŷ)])
    by_cases hlt : classicalGenLoss p l ((classicalOfQuantumLearner A).select n xs k) <
        classicalOptLoss p l F + ε
    · have hlt' : genLoss D l (A.select n (fun i ↦ (xs i).2) k) <
          optLoss D l (classicalConceptObservable '' F) + ε := by rwa [hg_eq, hopt]
      rw [Set.indicator_of_mem (hlt : k ∈ _), Set.indicator_of_mem (hlt' : k ∈ _)]
    · have hlt' : ¬ genLoss D l (A.select n (fun i ↦ (xs i).2) k) <
          optLoss D l (classicalConceptObservable '' F) + ε := by rwa [hg_eq, hopt]
      rw [Set.indicator_of_notMem (hlt : k ∉ _), Set.indicator_of_notMem (hlt' : k ∉ _)]
  rw [hsucc]; exact (agnoQPACLearnsAt_iff.mp hA) n hn D hD
end ClassicalEmbedding

section FanoLowerBound
private lemma quantumLearner_numOutcomes_pos {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
    [MeasurableSpace Y] (A : QuantumLearner d Y) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (n : ℕ) : 0 < A.numOutcomes n := by
  have := hD.isProbabilityMeasure; obtain ⟨s₀, hs₀⟩ := hD.ae_isDensityMatrix.exists
  obtain ⟨d₀⟩ : Nonempty d := by
    by_contra h; have : IsEmpty d := not_nonempty_iff.mp h
    have := hs₀.trace; simp [Matrix.trace] at this
  by_contra h0
  have hsum := (A.meas n (fun _ ↦ s₀.2)).sum_eq_one
  rw [show (∑ k : Fin (A.numOutcomes n), (A.meas n (fun _ ↦ s₀.2)) k) = 0 by
    simp [Nat.eq_zero_of_not_pos h0]] at hsum
  simpa using congr_arg (fun X : CStarMatrix (Fin n → d) (Fin n → d) ℂ ↦
    X (fun _ ↦ d₀) (fun _ ↦ d₀)) hsum

private def qpacMeasKernel {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (A : QuantumLearner d Y) {n : ℕ}
    (k₀ : Fin (A.numOutcomes n)) :
    Kernel (Fin n → Matrix d d ℂ × Y) ((Fin n → Y) × Fin (A.numOutcomes n)) := by
  classical
  refine ⟨fun s ↦ if ∀ i : Fin n, (s i).1.IsDensityMatrix then
    ∑ k : Fin (A.numOutcomes n), ENNReal.ofReal (bornProb (A.meas n fun i ↦ (s i).2)
      (nSampleState fun i ↦ (s i).1) k) • Measure.dirac (fun i ↦ (s i).2, k)
    else Measure.dirac (fun i ↦ (s i).2, k₀), ?_⟩
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have hU : MeasurableSet
      {s : Fin n → Matrix d d ℂ × Y | ∀ i : Fin n, (s i).1.IsDensityMatrix} := by
    rw [show {s : Fin n → Matrix d d ℂ × Y | ∀ i : Fin n, (s i).1.IsDensityMatrix} = ⋂ i : Fin n,
        (fun s : Fin n → Matrix d d ℂ × Y ↦ (s i).1) ⁻¹' {ρ | ρ.IsDensityMatrix} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_isDensityMatrix.preimage (measurable_fst.comp (measurable_pi_apply i))
  rw [show (fun s : Fin n → Matrix d d ℂ × Y ↦ (if ∀ i : Fin n, (s i).1.IsDensityMatrix then
      ∑ k, ENNReal.ofReal (bornProb (A.meas n fun i ↦ (s i).2) (nSampleState fun i ↦ (s i).1) k) •
        Measure.dirac (fun i ↦ (s i).2, k) else Measure.dirac (fun i ↦ (s i).2, k₀)) E) =
      fun s ↦ if ∀ i : Fin n, (s i).1.IsDensityMatrix then ∑ k, ENNReal.ofReal (bornProb
        (A.meas n fun i ↦ (s i).2) (nSampleState fun i ↦ (s i).1) k) *
          E.indicator (fun _ ↦ 1) (fun i ↦ (s i).2, k)
        else E.indicator (fun _ ↦ 1) (fun i ↦ (s i).2, k₀) by
    ext s; split_ifs
    · rw [measure_finset_sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE, Pi.one_def]
    · simp only [Measure.dirac_apply' _ hE, Pi.one_def]]
  exact Measurable.ite hU (Finset.measurable_sum _ fun k _ ↦
    (measurable_bornProb_pi_labels (A.meas n) k).ennreal_ofReal.mul
      ((measurable_of_finite fun ys : Fin n → Y ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ys, k)).comp
        (measurable_pi_labels n)))
    ((measurable_of_finite fun ys : Fin n → Y ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ys, k₀)).comp
      (measurable_pi_labels n))

private lemma qpacMeasKernel_apply_of_isDensityMatrix {d Y : Type*} [Fintype d] [Fintype Y]
    [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y] (A : QuantumLearner d Y)
    {n : ℕ} (k₀ : Fin (A.numOutcomes n)) {s : Fin n → Matrix d d ℂ × Y}
    (hs : ∀ i : Fin n, (s i).1.IsDensityMatrix) :
    qpacMeasKernel A k₀ s = ∑ k : Fin (A.numOutcomes n), ENNReal.ofReal (bornProb
      (A.meas n fun i ↦ (s i).2) (nSampleState fun i ↦ (s i).1) k) •
        Measure.dirac (fun i ↦ (s i).2, k) := by
  classical
  dsimp only [qpacMeasKernel]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)

private lemma isMarkovKernel_qpacMeasKernel {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (A : QuantumLearner d Y) {n : ℕ}
    (k₀ : Fin (A.numOutcomes n)) : IsMarkovKernel (qpacMeasKernel A k₀) := ⟨fun s ↦ ⟨by
  classical
  change (if ∀ i : Fin n, (s i).1.IsDensityMatrix then
    ∑ k : Fin (A.numOutcomes n), ENNReal.ofReal (bornProb (A.meas n fun i ↦ (s i).2)
      (nSampleState fun i ↦ (s i).1) k) • Measure.dirac (fun i ↦ (s i).2, k)
    else Measure.dirac (fun i ↦ (s i).2, k₀)) Set.univ = 1
  split_ifs with hs
  · have hns := isDensityMatrix_nSampleState hs; rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ bornProb_nonneg _ hns k,
      sum_bornProb_eq_one _ hns, ENNReal.ofReal_one]
  · simp⟩⟩

/-- Fano minimax lower bound for any QPAC learner: for a family `D : Θ → Measure _` over
`Θ_fin` (`2 ≤ Θ_fin.card`) with `klDiv (D θ) Q₀ ≤ ENNReal.ofReal β` and pairwise `ε`-excess-loss
separation, any learner satisfying `AgnoQPACLearnsAt A C l ε δ N` (`0 ≤ δ`) satisfies
`(1 - δ) * log |Θ_fin| - log 2 ≤ n * β` for every `n > N`. -/
theorem fano_qpac_learner_lower_bound {Θ d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {Θ_fin : Finset Θ} (hΘ : 2 ≤ Θ_fin.card)
    {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ} {ε δ : ℝ} (hδ0 : 0 ≤ δ)
    {D : Θ → Measure (Matrix d d ℂ × Y)} (hD : ∀ θ ∈ Θ_fin, IsQuantumSampleDistribution (D θ))
    (Q₀ : Measure (Matrix d d ℂ × Y)) [IsProbabilityMeasure Q₀] {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ θ ∈ Θ_fin, klDiv (D θ) Q₀ ≤ ENNReal.ofReal β)
    (hsep : ∀ θ₀ ∈ Θ_fin, ∀ θ₁ ∈ Θ_fin, θ₀ ≠ θ₁ → ∀ M : QuantumObservable d Y,
      optLoss (D θ₀) l C + ε ≤ genLoss (D θ₀) l M ∨
        optLoss (D θ₁) l C + ε ≤ genLoss (D θ₁) l M)
    {A : QuantumLearner d Y} {N : ℕ} (hA : AgnoQPACLearnsAt A C l ε δ N) {n : ℕ} (hn : N < n) :
    (1 - δ) * Real.log (Θ_fin.card : ℝ) - Real.log 2 ≤ (n : ℝ) * β := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := Finset.card_pos.mp (by omega : 0 < Θ_fin.card)
  let k₀ : Fin (A.numOutcomes n) := ⟨0, quantumLearner_numOutcomes_pos A (hD θ₀ hθ₀) n⟩
  let mΘ : MeasurableSpace Θ := ⊤
  let P_fun (θ : Θ) : Measure (Fin n → Matrix d d ℂ × Y) :=
    if θ ∈ Θ_fin then Measure.pi (fun _ ↦ D θ) else Measure.pi (fun _ ↦ Q₀)
  let P : Kernel Θ (Fin n → Matrix d d ℂ × Y) := ⟨P_fun, measurable_from_top⟩
  have hP_mk : IsMarkovKernel P := ⟨fun θ ↦ by
    change IsProbabilityMeasure (P_fun θ); dsimp only [P_fun]; split_ifs with h
    · have := (hD θ h).isProbabilityMeasure; infer_instance
    · infer_instance⟩
  let κ := qpacMeasKernel A k₀; have hκ_mk := isMarkovKernel_qpacMeasKernel A k₀
  let ℓ (θ : Θ) (a : (Fin n → Y) × Fin (A.numOutcomes n)) : ℝ≥0∞ :=
    if θ ∈ Θ_fin ∧ optLoss (D θ) l C + ε ≤ genLoss (D θ) l (A.select n a.1 a.2) then 1 else 0
  have hsepℓ : IsPairwiseLossSeparated ℓ (ENNReal.ofReal 1) (Θ_fin : Set Θ) := by
    rw [isPairwiseLossSeparated_iff]; intro θ₁ h1 θ₂ h2 hne a; simp only [ENNReal.ofReal_one, ℓ]
    rcases hsep θ₁ h1 θ₂ h2 hne (A.select n a.1 a.2) with ha | ha
    · exact le_max_of_le_left (by rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h1, ha⟩)])
    · exact le_max_of_le_right (by rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h2, ha⟩)])
  let Q : Measure (Fin n → Matrix d d ℂ × Y) := Measure.pi (fun _ ↦ Q₀)
  have hkl_pi : ∀ θ ∈ Θ_fin, klDiv (P θ) Q ≤ ENNReal.ofReal ((n : ℝ) * β) := fun θ hθ ↦ by
    have := (hD θ hθ).isProbabilityMeasure; change klDiv (P_fun θ) Q ≤ _; dsimp only [P_fun]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hθ)), InformationTheory.klDiv_pi_const,
      Fintype.card_fin, ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hkl θ hθ) (by positivity)
  have hfano := @ProbabilityTheory.fano_minimaxRisk_lower_bound Θ (Fin n → Matrix d d ℂ × Y)
    ((Fin n → Y) × Fin (A.numOutcomes n)) mΘ _ _ P hP_mk ℓ Θ_fin 1 hΘ zero_le_one hsepℓ
    (fun _ _ ↦ measurable_of_finite _) Q inferInstance
    (fun θ hθ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl_pi θ hθ))
  have hmin_le : @minimaxRisk Θ (Fin n → Matrix d d ℂ × Y) ((Fin n → Y) × Fin (A.numOutcomes n))
      mΘ _ _ ℓ P ≤ ENNReal.ofReal δ := by
    refine (@ProbabilityTheory.minimaxRisk_le_iSup_estimatorRisk Θ (Fin n → Matrix d d ℂ × Y)
      ((Fin n → Y) × Fin (A.numOutcomes n)) mΘ _ _ ℓ P κ hκ_mk).trans (iSup_le fun θ ↦ ?_)
    by_cases hθ : θ ∈ Θ_fin
    · have hDθ := hD θ hθ; have := hDθ.isProbabilityMeasure
      rw [estimatorRisk_def, ProbabilityTheory.Kernel.lintegral_comp _ _ _ (measurable_of_finite _)]
      have hPθ : P θ = Measure.pi (fun _ : Fin n ↦ D θ) := by
        change P_fun θ = _; dsimp only [P_fun]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hθ)
      have hae : ∀ᵐ s ∂P θ, ∀ i : Fin n, (s i).1.IsDensityMatrix :=
        hPθ ▸ eval_pi_ae_isDensityMatrix hDθ n
      have hcongr : (fun s ↦ ∫⁻ a, ℓ θ a ∂κ s) =ᵐ[P θ] fun s ↦ ENNReal.ofReal (∑ k :
          Fin (A.numOutcomes n), {k' | optLoss (D θ) l C + ε ≤
            genLoss (D θ) l (A.select n (fun i ↦ (s i).2) k')}.indicator (fun k' ↦ bornProb
              (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) k') k) := by
        filter_upwards [hae] with s hs; have hns := isDensityMatrix_nSampleState hs
        rw [show κ s = _ from qpacMeasKernel_apply_of_isDensityMatrix A k₀ hs,
          ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype,
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            Set.indicator_apply_nonneg fun _ ↦ bornProb_nonneg _ hns k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_finite _), smul_eq_mul]
        by_cases hk : optLoss (D θ) l C + ε ≤ genLoss (D θ) l (A.select n (fun i ↦ (s i).2) k)
        · rw [show ℓ θ (fun i ↦ (s i).2, k) = 1 from ite_eq_left_iff.mpr
            fun h ↦ False.elim (h ⟨hθ, hk⟩), mul_one, Set.indicator_of_mem hk]
        · rw [show ℓ θ (fun i ↦ (s i).2, k) = 0 from ite_eq_right_iff.mpr
            fun h ↦ False.elim (hk h.2), mul_zero, Set.indicator_of_notMem hk, ENNReal.ofReal_zero]
      have hint_nn : ∀ᵐ s ∂P θ, 0 ≤ ∑ k : Fin (A.numOutcomes n),
          {k' | optLoss (D θ) l C + ε ≤ genLoss (D θ) l (A.select n (fun i ↦ (s i).2) k')}.indicator
            (fun k' ↦ bornProb (A.meas n (fun i ↦ (s i).2))
              (nSampleState (fun i ↦ (s i).1)) k') k := by
        filter_upwards [hae] with s hs; exact Finset.sum_nonneg fun k _ ↦
          Set.indicator_apply_nonneg fun _ ↦ bornProb_nonneg _ (isDensityMatrix_nSampleState hs) k
      have hint : Integrable (fun s : Fin n → Matrix d d ℂ × Y ↦ ∑ k : Fin (A.numOutcomes n),
          {k' | optLoss (D θ) l C + ε ≤ genLoss (D θ) l (A.select n (fun i ↦ (s i).2) k')}.indicator
            (fun k' ↦ bornProb (A.meas n (fun i ↦ (s i).2))
              (nSampleState (fun i ↦ (s i).1)) k') k) (P θ) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) (measurable_sum_bornProb_indicator
          (A.meas n) fun ys k' ↦ optLoss (D θ) l C + ε ≤
            genLoss (D θ) l (A.select n ys k')).aestronglyMeasurable ?_
        filter_upwards [hae] with s hs; have hns := isDensityMatrix_nSampleState hs
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
          Set.indicator_apply_nonneg fun _ ↦ bornProb_nonneg _ hns k)]
        exact (Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦
          bornProb_nonneg _ hns _) k).trans (sum_bornProb_eq_one _ hns).le
      rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hint_nn,
        hPθ, ← learnerFailProb_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← one_sub_le_learnerSuccessProb_iff A hDθ l C ε δ n]
      exact (agnoQPACLearnsAt_iff.mp hA) n hn (D θ) hDθ
    · have h0 : ℓ θ = 0 := by ext a; simp [ℓ, hθ]
      simp [estimatorRisk_def, h0]
  have hreal := (ENNReal.ofReal_le_ofReal_iff hδ0).mp (hfano.trans hmin_le)
  have hlog_pos : 0 < Real.log (Θ_fin.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Θ_fin.card))
  have hcard_pos : (0 : ℝ) < Θ_fin.card := by exact_mod_cast (by omega : 0 < Θ_fin.card)
  have hkl_avg : (∑ θ ∈ Θ_fin, (klDiv (P θ) Q).toReal) / Θ_fin.card ≤ (n : ℝ) * β := by
    rw [div_le_iff₀ hcard_pos]
    refine (Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) * β) fun θ hθ ↦ ?_).trans_eq ?_
    · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_pi θ hθ)
      rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hβ)] at h
    · simp [mul_comm]
  have hdiv_le : ((∑ θ ∈ Θ_fin, (klDiv (P θ) Q).toReal) / Θ_fin.card + Real.log 2) /
      Real.log (Θ_fin.card : ℝ) ≤ ((n : ℝ) * β + Real.log 2) / Real.log (Θ_fin.card : ℝ) := by
    gcongr
  have hle1 : 1 - δ ≤ ((n : ℝ) * β + Real.log 2) / Real.log (Θ_fin.card : ℝ) := by
    linarith [le_max_left (1 - ((∑ θ ∈ Θ_fin, (klDiv (P θ) Q).toReal) / Θ_fin.card +
      Real.log 2) / Real.log Θ_fin.card) 0]
  have hmul := mul_le_mul_of_nonneg_right hle1 hlog_pos.le
  rw [div_mul_cancel₀ _ hlog_pos.ne'] at hmul; linarith

/-- Fano minimax lower bound on `quantumSampleComplexity C l ε δ` whenever a QPAC learner exists. -/
theorem fano_qpac_sample_complexity_lower_bound {Θ d Y : Type*} [Fintype d] [Fintype Y]
    [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y] {Θ_fin : Finset Θ}
    (hΘ : 2 ≤ Θ_fin.card) {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ} {ε δ : ℝ}
    (hδ0 : 0 ≤ δ) {D : Θ → Measure (Matrix d d ℂ × Y)}
    (hD : ∀ θ ∈ Θ_fin, IsQuantumSampleDistribution (D θ)) (Q₀ : Measure (Matrix d d ℂ × Y))
    [IsProbabilityMeasure Q₀] {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ θ ∈ Θ_fin, klDiv (D θ) Q₀ ≤ ENNReal.ofReal β)
    (hsep : ∀ θ₀ ∈ Θ_fin, ∀ θ₁ ∈ Θ_fin, θ₀ ≠ θ₁ → ∀ M : QuantumObservable d Y,
      optLoss (D θ₀) l C + ε ≤ genLoss (D θ₀) l M ∨
        optLoss (D θ₁) l C + ε ≤ genLoss (D θ₁) l M)
    (hex : ∃ N, ∃ A : QuantumLearner d Y, AgnoQPACLearnsAt A C l ε δ N) :
    (1 - δ) * Real.log (Θ_fin.card : ℝ) - Real.log 2 ≤
      ((quantumSampleComplexity C l ε δ + 1 : ℕ) : ℝ) * β := by
  obtain ⟨N₀, A₀, h₀⟩ := hex
  have ⟨A, hA⟩ : quantumSampleComplexity C l ε δ ∈
      { N : ℕ | ∃ A : QuantumLearner d Y, AgnoQPACLearnsAt A C l ε δ N } := by
    rw [quantumSampleComplexity_apply]; exact Nat.sInf_mem ⟨N₀, A₀, h₀⟩
  exact fano_qpac_learner_lower_bound hΘ hδ0 hD Q₀ hβ hkl hsep hA (Nat.lt_succ_self _)
end FanoLowerBound

section WalshLowerBound

/-- Binary `0`–`1` classification loss on `Bool`. -/
def zeroOneLoss (y ŷ : Bool) : ℝ := if y = ŷ then 0 else 1
/-- Evaluation of `zeroOneLoss`. -/
@[simp, grind =] theorem zeroOneLoss_apply (y ŷ : Bool) :
    zeroOneLoss y ŷ = if y = ŷ then 0 else 1 := by rfl
/-- Unit boundedness `[0, 1]` of `zeroOneLoss`. -/
theorem isUnitBoundedLoss_zeroOneLoss : IsUnitBoundedLoss zeroOneLoss := by
  rw [isUnitBoundedLoss_iff, isBoundedLoss_iff]
  intro y ŷ; by_cases h : y = ŷ <;> simp [zeroOneLoss, h]

/-- Walsh–Hadamard parity function `x ↦ ⟨θ, x⟩ mod 2` on `Fin r → Bool`. -/
def walshParity {r : ℕ} (θ x : Fin r → Bool) : Bool :=
  decide ((Finset.univ.filter fun i ↦ θ i && x i).card % 2 = 1)
/-- Injectivity of `θ ↦ walshParity θ` on `Fin r → Bool`. -/
theorem walshParity_injective {r : ℕ} : Function.Injective (walshParity (r := r)) := by
  intro θ₁ θ₂ h; ext j; have hj := congr_fun h (fun i ↦ decide (i = j))
  have heval (θ : Fin r → Bool) : walshParity θ (fun i ↦ decide (i = j)) = θ j := by
    rw [walshParity]; by_cases hθ : θ j = true
    · rw [show (Finset.univ.filter fun i : Fin r ↦ θ i && decide (i = j)) = {j} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨_, rfl⟩ ↦ rfl, by rintro rfl; exact ⟨hθ, rfl⟩⟩]; simp [hθ]
    · rw [show (Finset.univ.filter fun i : Fin r ↦ θ i && decide (i = j)) = ∅ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨hi, rfl⟩; exact hθ hi]; simp [Bool.eq_false_iff.mpr hθ]
  rwa [heval θ₁, heval θ₂] at hj

/-- Measurement concept class of all `2 ^ r` classical Walsh–Hadamard parity observables on `r`
bits. -/
def walshConceptClass (r : ℕ) : Set (QuantumObservable (Fin r → Bool) Bool) :=
  Set.range fun θ : Fin r → Bool ↦ classicalConceptObservable (walshParity θ)
/-- Finiteness of `walshConceptClass r`. -/
theorem walshConceptClass_finite (r : ℕ) : (walshConceptClass r).Finite := by
  rw [walshConceptClass]; exact Set.finite_range _
/-- Exact cardinality `(walshConceptClass r).ncard = 2 ^ r`. -/
theorem ncard_walshConceptClass (r : ℕ) : (walshConceptClass r).ncard = 2 ^ r := by
  rw [walshConceptClass, Set.ncard_range_of_injective
    (f := fun θ : Fin r → Bool ↦ classicalConceptObservable (walshParity θ))
    (classicalConceptObservable_injective.comp walshParity_injective), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Every parity observable in `walshConceptClass r` is an extreme point of the closed convex hull,
so `extremeConceptClass (walshConceptClass r) = walshConceptClass r`. -/
theorem extremeConceptClass_walshConceptClass (r : ℕ) :
    extremeConceptClass (walshConceptClass r) = walshConceptClass r := by
  refine subset_antisymm (extremeConceptClass_subset_of_finite (walshConceptClass_finite r)) ?_
  rw [walshConceptClass]; rintro _ ⟨θ, rfl⟩
  rw [mem_extremeConceptClass_iff, ← walshConceptClass,
    ((walshConceptClass_finite r).image effectVec |>.isClosed_convexHull ℝ).closure_eq]
  let S_diag : Set (Bool → CStarMatrix (Fin r → Bool) (Fin r → Bool) ℂ) :=
    {F | (∀ ŷ x₁ x₂, x₁ ≠ x₂ → F ŷ x₁ x₂ = 0) ∧
      (∀ ŷ x, (F ŷ x x).im = 0 ∧ 0 ≤ (F ŷ x x).re ∧ (F ŷ x x).re ≤ 1)}
  have hS_conv : Convex ℝ S_diag := fun F hF G hG a b ha hb hab ↦
    ⟨fun ŷ x₁ x₂ hne ↦ by simp [hF.1 ŷ x₁ x₂ hne, hG.1 ŷ x₁ x₂ hne], fun ŷ x ↦ by
      rcases hF.2 ŷ x with ⟨_, _, _⟩; rcases hG.2 ŷ x with ⟨_, _, _⟩
      simp only [Pi.add_apply, Pi.smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
        Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.mul_re]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
  have hsub : convexHull ℝ (effectVec '' walshConceptClass r) ⊆ S_diag := by
    refine convexHull_min ?_ hS_conv; rw [walshConceptClass]; rintro _ ⟨_, ⟨θ', rfl⟩, rfl⟩
    refine ⟨fun ŷ x₁ x₂ hne ↦ by simp [effectVec_apply, classicalConceptObservable_apply, hne],
      fun ŷ x ↦ ?_⟩
    simp only [effectVec_apply, classicalConceptObservable_apply, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply_eq]; split_ifs <;> simp
  refine ⟨subset_convexHull ℝ _ ⟨_, by rw [walshConceptClass]; exact ⟨θ, rfl⟩, rfl⟩,
    fun F₁ hF₁ F₂ hF₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ funext fun ŷ ↦ CStarMatrix.ext fun x₁ x₂ ↦ ?_⟩
  have h1 := hsub hF₁; have h2 := hsub hF₂; rw [effectVec_apply]
  by_cases hne : x₁ = x₂
  · subst hne; have hre := congr_arg Complex.re (congr_fun (congr_fun (congr_fun hcomb ŷ) x₁) x₁)
    simp only [Pi.add_apply, Pi.smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
      Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, effectVec_apply, classicalConceptObservable_apply,
      CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply_eq] at hre
    rcases h1.2 ŷ x₁ with ⟨him, _, _⟩; rcases h2.2 ŷ x₁ with ⟨_, _, _⟩
    refine Complex.ext ?_ (by rw [him]; simp [classicalConceptObservable_apply]; split_ifs <;> simp)
    simp only [classicalConceptObservable_apply, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply_eq]
    by_cases hp : walshParity θ x₁ = ŷ
    · simp only [hp, ↓reduceIte, Complex.one_re] at hre ⊢; nlinarith
    · simp only [hp, ↓reduceIte, Complex.zero_re] at hre ⊢; nlinarith
  · rw [h1.1 ŷ x₁ x₂ hne]; simp [classicalConceptObservable_apply, hne]
/-- Exact cardinality `(extremeConceptClass (walshConceptClass r)).ncard = 2 ^ r`. -/
theorem ncard_extremeConceptClass_walshConceptClass (r : ℕ) :
    (extremeConceptClass (walshConceptClass r)).ncard = 2 ^ r := by
  rw [extremeConceptClass_walshConceptClass, ncard_walshConceptClass]

private lemma inv_pow_two_sum_fin_bool (r : ℕ) : (∑ _ : Fin r → Bool, (2 ^ r : ℝ)⁻¹) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  have hp : (2 : ℝ) ^ r ≠ 0 := by positivity
  push_cast; field_simp [hp]

private def walshClassicalPMF (r : ℕ) (θ : Fin r → Bool) : PMF ((Fin r → Bool) × Bool) :=
  PMF.ofFintype (fun q ↦ ENNReal.ofReal ((2 ^ r : ℝ)⁻¹ * (if q.2 = walshParity θ q.1 then 3 / 4
    else 1 / 4))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ by split_ifs <;> positivity),
      Fintype.sum_prod_type]
    have hinner (x : Fin r → Bool) : (∑ y : Bool, (2 ^ r : ℝ)⁻¹ * (if y = walshParity θ x then
        (3 / 4 : ℝ) else 1 / 4)) = (2 ^ r : ℝ)⁻¹ := by
      rw [← Finset.mul_sum, Fintype.sum_bool]; cases walshParity θ x <;> norm_num
    simp_rw [hinner, inv_pow_two_sum_fin_bool, ENNReal.ofReal_one])
private lemma walshClassicalPMF_apply (r : ℕ) (θ x : Fin r → Bool) (y : Bool) :
    (walshClassicalPMF r θ (x, y)).toReal =
      (2 ^ r : ℝ)⁻¹ * (if y = walshParity θ x then 3 / 4 else 1 / 4) := by
  rw [walshClassicalPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> positivity)]

/-- Noisy quantum sample distribution `walshSampleDist r θ` on `(Fin r → Bool) × Bool` flipping
`walshParity θ x` with probability `1 / 4`. -/
def walshSampleDist (r : ℕ) (θ : Fin r → Bool) :
    Measure (Matrix (Fin r → Bool) (Fin r → Bool) ℂ × Bool) :=
  quantumOfClassicalMeasure (walshClassicalPMF r θ).toMeasure
/-- `walshSampleDist r θ` is a valid quantum sample distribution. -/
theorem isQuantumSampleDistribution_walshSampleDist (r : ℕ) (θ : Fin r → Bool) :
    IsQuantumSampleDistribution (walshSampleDist r θ) :=
  isQuantumSampleDistribution_quantumOfClassicalMeasure _

private lemma genLoss_walshSampleDist_eq (r : ℕ) (θ : Fin r → Bool)
    (M : QuantumObservable (Fin r → Bool) Bool) :
    genLoss (walshSampleDist r θ) zeroOneLoss M = 1 / 4 + (1 / 2 : ℝ) * (2 ^ r : ℝ)⁻¹ *
      ∑ x : Fin r → Bool, (1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x))
        (walshParity θ x)) := by
  rw [walshSampleDist, genLoss_apply, quantumOfClassicalMeasure_def, integral_map
    measurable_basisPair.aemeasurable (measurable_sampleLoss zeroOneLoss M).aestronglyMeasurable,
    PMF.integral_eq_sum, Fintype.sum_prod_type]
  have hinner (x : Fin r → Bool) : (∑ y : Bool, ((walshClassicalPMF r θ (x, y)).toReal •
      sampleLoss zeroOneLoss M (basisDensityMatrix x, y))) = (2 ^ r : ℝ)⁻¹ * (1 / 4) +
        (2 ^ r : ℝ)⁻¹ * ((1 / 2) * (1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x))
          (walshParity θ x))) := by
    have hsum1 := sum_bornProb_eq_one M (isDensityMatrix_ofMatrix_basis x)
    rw [Fintype.sum_bool] at hsum1 ⊢
    simp only [walshClassicalPMF_apply, smul_eq_mul, sampleLoss_apply, Fintype.sum_bool,
      zeroOneLoss]
    cases walshParity θ x <;>
      simp only [ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    · rw [show bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) true =
        1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) false by linarith]; ring
    · rw [show bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) false =
        1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) true by linarith]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, inv_pow_two_sum_fin_bool, one_mul,
    ← Finset.mul_sum]; ring

private lemma optLoss_walshSampleDist_eq (r : ℕ) (θ : Fin r → Bool) :
    optLoss (walshSampleDist r θ) zeroOneLoss (walshConceptClass r) = 1 / 4 := by
  have hD := isQuantumSampleDistribution_walshSampleDist r θ
  have hmem : classicalConceptObservable (walshParity θ) ∈ walshConceptClass r := by
    rw [walshConceptClass]; exact ⟨θ, rfl⟩
  refine le_antisymm ((optLoss_le_genLoss hD zeroOneLoss hmem).trans_eq ?_)
    ((le_optLoss_iff hD zeroOneLoss ⟨_, hmem⟩).mpr fun M _ ↦ ?_)
  · rw [genLoss_walshSampleDist_eq, Finset.sum_eq_zero fun x _ ↦ by
      simp only [bornProb_classicalConceptObservable_basisDensityMatrix, ite_true, sub_self]]; ring
  · rw [genLoss_walshSampleDist_eq]
    have hnn : 0 ≤ (1 / 2 : ℝ) * (2 ^ r : ℝ)⁻¹ * ∑ x : Fin r → Bool,
        (1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) (walshParity θ x)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ by
        linarith [bornProb_le_one M (isDensityMatrix_ofMatrix_basis x) (walshParity θ x)])
    linarith

private lemma walshParity_hypercubeFlip {r : ℕ} (θ x : Fin r → Bool) (j : Fin r) :
    walshParity θ (hypercubeFlip x j) =
      if θ j then !(walshParity θ x) else walshParity θ x := by
  let S (y : Fin r → Bool) := (Finset.univ.erase j).filter fun i ↦ θ i && y i
  have hS : S (hypercubeFlip x j) = S x :=
    Finset.filter_congr fun i hi ↦ by rw [hypercubeFlip_of_ne x (Finset.ne_of_mem_erase hi)]
  have hsplit (y : Fin r → Bool) : (Finset.univ.filter fun i ↦ θ i && y i).card =
      (if θ j && y j then 1 else 0) + (S y).card := by
    rw [← Finset.insert_erase (Finset.mem_univ j), Finset.filter_insert]
    split_ifs <;> simp [S, Finset.mem_filter]; omega
  have h1 := hsplit (hypercubeFlip x j); have h2 := hsplit x; rw [hS] at h1
  rw [walshParity, walshParity, h1, h2]
  cases hθ : θ j <;> cases hx : x j <;>
    simp only [hypercubeFlip_self, hx, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, zero_add] <;>
    cases Nat.mod_two_eq_zero_or_one (S x).card with
    | inl hm => simp [hm, Nat.add_mod]
    | inr hm => simp [hm, Nat.add_mod]

private noncomputable def walshUniformPMF (r : ℕ) : PMF ((Fin r → Bool) × Bool) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal ((2 ^ r : ℝ)⁻¹ * (1 / 2))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Fintype.sum_prod_type]
    have h2 : (2 ^ r : ℝ)⁻¹ * (1 / 2) + (2 ^ r : ℝ)⁻¹ * (1 / 2) = (2 ^ r : ℝ)⁻¹ := by ring
    simp_rw [Fintype.sum_bool, h2, inv_pow_two_sum_fin_bool, ENNReal.ofReal_one])

private lemma klDiv_walshSampleDist_le (r : ℕ) (θ : Fin r → Bool) :
    klDiv (walshSampleDist r θ)
      (quantumOfClassicalMeasure (walshUniformPMF r).toMeasure) ≤
        ENNReal.ofReal (Real.log (3 / 2)) := by
  have hmap : klDiv (walshSampleDist r θ)
      (quantumOfClassicalMeasure (walshUniformPMF r).toMeasure) ≤
      klDiv (walshClassicalPMF r θ).toMeasure (walshUniformPMF r).toMeasure :=
    InformationTheory.klDiv_map_le _ _ (measurable_of_finite _)
  have hpos : ∀ q : (Fin r → Bool) × Bool, (walshUniformPMF r).toMeasure {q} ≠ 0 := fun q ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton q)]
    simp [walshUniformPMF, PMF.ofFintype_apply]
  have hfin := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := (walshClassicalPMF r θ).toMeasure)
    (ν := (walshUniformPMF r).toMeasure) hpos
  have hmass : (walshUniformPMF r).toMeasure.real Set.univ -
      (walshClassicalPMF r θ).toMeasure.real Set.univ = 0 := by simp
  have hsum : (∑ q : (Fin r → Bool) × Bool, (walshClassicalPMF r θ).toMeasure.real {q} *
      Real.log ((walshClassicalPMF r θ).toMeasure.real {q} /
        (walshUniformPMF r).toMeasure.real {q})) =
      (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
    rw [Fintype.sum_prod_type]
    have hinner (x : Fin r → Bool) : (∑ y : Bool, (walshClassicalPMF r θ).toMeasure.real {(x, y)} *
        Real.log ((walshClassicalPMF r θ).toMeasure.real {(x, y)} /
          (walshUniformPMF r).toMeasure.real {(x, y)})) =
        (2 ^ r : ℝ)⁻¹ * ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
      have hp : (2 : ℝ) ^ r ≠ 0 := by positivity
      simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
        walshClassicalPMF_apply, walshUniformPMF, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 ^ r : ℝ)⁻¹ * (1 / 2))]
      rw [Fintype.sum_bool]
      cases walshParity θ x <;> simp only [ite_true, ite_false, Bool.true_eq_false,
        Bool.false_eq_true, mul_div_mul_left _ _ (inv_ne_zero hp)] <;> norm_num <;> ring
    simp_rw [hinner, ← Finset.sum_mul, inv_pow_two_sum_fin_bool, one_mul]
  rw [hfin, add_sub_assoc, hmass, add_zero, hsum] at hmap
  have hlog_neg : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hlog_pos : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
  exact hmap.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

private lemma walsh_pairwise_sep {r : ℕ} {θ₀ θ₁ : Fin r → Bool} (hne : θ₀ ≠ θ₁)
    (M : QuantumObservable (Fin r → Bool) Bool) :
    optLoss (walshSampleDist r θ₀) zeroOneLoss (walshConceptClass r) + 1 / 8 ≤
      genLoss (walshSampleDist r θ₀) zeroOneLoss M ∨
    optLoss (walshSampleDist r θ₁) zeroOneLoss (walshConceptClass r) + 1 / 8 ≤
      genLoss (walshSampleDist r θ₁) zeroOneLoss M := by
  rw [optLoss_walshSampleDist_eq, optLoss_walshSampleDist_eq]
  obtain ⟨j, hj⟩ : ∃ j : Fin r, θ₀ j ≠ θ₁ j := by by_contra h; push Not at h; exact hne (funext h)
  let A := Finset.univ.filter fun x : Fin r → Bool ↦ walshParity θ₀ x ≠ walshParity θ₁ x
  let B := Finset.univ.filter fun x : Fin r → Bool ↦ walshParity θ₀ x = walshParity θ₁ x
  have hflip (x : Fin r → Bool) :
      (walshParity θ₀ (hypercubeFlip x j) = walshParity θ₁ (hypercubeFlip x j)) ↔
        (walshParity θ₀ x ≠ walshParity θ₁ x) := by
    rw [walshParity_hypercubeFlip, walshParity_hypercubeFlip]
    by_cases h0 : θ₀ j = true <;> by_cases h1 : θ₁ j = true <;>
      cases ha : walshParity θ₀ x <;> cases hb : walshParity θ₁ x <;> simp_all
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ hypercubeFlip x j) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ (hypercubeFlip_bijective j).injective h) (fun y hy ↦ ?_)
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hflip] at hx ⊢; exact hx
    · refine ⟨hypercubeFlip y j, ?_, hypercubeFlip_hypercubeFlip y j⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hflip (hypercubeFlip y j)).mp (by rwa [hypercubeFlip_hypercubeFlip])
  have hsum_card : A.card + B.card = 2 ^ r := by
    have hB : B = Finset.univ.filter (fun x : Fin r → Bool ↦
        ¬ walshParity θ₀ x ≠ walshParity θ₁ x) := by ext x; simp [B]
    rw [hB, Finset.card_filter_add_card_filter_not]
    simp [Finset.card_univ]
  have hA_card : (A.card : ℝ) = (2 ^ r : ℝ) / 2 := by
    have h' : (2 : ℝ) * A.card = 2 ^ r := by exact_mod_cast (by omega : 2 * A.card = 2 ^ r)
    linarith
  have hterm_ge (x : Fin r → Bool) : (if walshParity θ₀ x ≠ walshParity θ₁ x then (1 : ℝ) else 0) ≤
      (1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) (walshParity θ₀ x)) +
      (1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) (walshParity θ₁ x)) := by
    have hdm := isDensityMatrix_ofMatrix_basis x
    have h0 := bornProb_le_one M hdm (walshParity θ₀ x)
    have h1 := bornProb_le_one M hdm (walshParity θ₁ x)
    by_cases hp : walshParity θ₀ x = walshParity θ₁ x
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hp h]; linarith
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have htot := sum_bornProb_eq_one M hdm; rw [Fintype.sum_bool] at htot
      cases h0b : walshParity θ₀ x <;> cases h1b : walshParity θ₁ x <;>
        first | exact absurd (h0b.trans h1b.symm) hp | linarith
  have hsum_ge : (2 ^ r : ℝ) / 2 ≤ ∑ x : Fin r → Bool,
      ((1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) (walshParity θ₀ x)) +
       (1 - bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix x)) (walshParity θ₁ x))) :=
    calc (2 ^ r : ℝ) / 2 = (A.card : ℝ) := hA_card.symm
      _ = ∑ x : Fin r → Bool, if walshParity θ₀ x ≠ walshParity θ₁ x then (1 : ℝ) else 0 := by
          simp [A, Finset.sum_ite]
      _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hterm_ge x
  have hgen_sum : 3 / 4 ≤ genLoss (walshSampleDist r θ₀) zeroOneLoss M +
      genLoss (walshSampleDist r θ₁) zeroOneLoss M := by
    rw [genLoss_walshSampleDist_eq, genLoss_walshSampleDist_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hsum_ge.trans_eq Finset.sum_add_distrib)
      (by positivity : (0 : ℝ) ≤ (1 / 2) * (2 ^ r)⁻¹)
    rw [mul_add] at hmul
    have hleft : (1 / 2 : ℝ) * (2 ^ r : ℝ)⁻¹ * ((2 ^ r : ℝ) / 2) = 1 / 4 := by
      field_simp [hpos.ne']; ring
    linarith
  by_contra hboth; push Not at hboth; linarith

/-- Explicit Fano `Ω(log |C*|)` lower bound on `walshConceptClass r`: for all `r ≥ 2`,
`(1 / 2) * log (2 ^ r) - log 2 ≤ (n_{walshConceptClass r}(1 / 8, 1 / 4) + 1) * log (3 / 2)`. -/
theorem walsh_quantumSampleComplexity_ge_log {r : ℕ} (hr : 2 ≤ r) :
    (1 / 2 : ℝ) * Real.log (2 ^ r : ℝ) - Real.log 2 ≤
      ((quantumSampleComplexity (walshConceptClass r) zeroOneLoss (1 / 8) (1 / 4) + 1 : ℕ) : ℝ) *
        Real.log (3 / 2) := by
  let Q₀ := quantumOfClassicalMeasure (walshUniformPMF r).toMeasure
  have : IsProbabilityMeasure Q₀ := (isQuantumSampleDistribution_quantumOfClassicalMeasure
    (walshUniformPMF r).toMeasure).isProbabilityMeasure
  have hex : ∃ N, ∃ A : QuantumLearner (Fin r → Bool) Bool,
      AgnoQPACLearnsAt A (walshConceptClass r) zeroOneLoss (1 / 8) (1 / 4) N :=
    ⟨_, _, agnoQPACLearnsAt_compatibilityQERMLearner (CompatibilityPartition.singletonPartition
      ⟨_, by rw [walshConceptClass]; exact ⟨fun _ ↦ false, rfl⟩⟩ (walshConceptClass_finite r))
      isUnitBoundedLoss_zeroOneLoss ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
  have hfano := fano_qpac_sample_complexity_lower_bound
    (Θ_fin := (Finset.univ : Finset (Fin r → Bool)))
    (by simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin]; exact Nat.le_self_pow (by omega) 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (fun θ _ ↦ isQuantumSampleDistribution_walshSampleDist r θ) Q₀
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)) (fun θ _ ↦ klDiv_walshSampleDist_le r θ)
    (fun θ₀ _ θ₁ _ hne M ↦ walsh_pairwise_sep hne M) hex
  have hcard_eq : ((Finset.univ : Finset (Fin r → Bool)).card : ℝ) = (2 ^ r : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  have hlog_nn : 0 ≤ Real.log (2 ^ r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow r 2 (by norm_num))
  rw [hcard_eq] at hfano; linarith

/-- Equivalent `Ω(log |C*|)` phrasing of `walsh_quantumSampleComplexity_ge_log` in terms of
`(extremeConceptClass (walshConceptClass r)).ncard`. -/
theorem walsh_quantumSampleComplexity_ge_log_extreme {r : ℕ} (hr : 2 ≤ r) :
    (1 / 2 : ℝ) * Real.log ((extremeConceptClass (walshConceptClass r)).ncard : ℝ) -
        Real.log 2 ≤
      ((quantumSampleComplexity (walshConceptClass r) zeroOneLoss (1 / 8) (1 / 4) + 1 : ℕ) : ℝ) *
        Real.log (3 / 2) := by
  rw [ncard_extremeConceptClass_walshConceptClass, Nat.cast_pow, Nat.cast_ofNat]
  exact walsh_quantumSampleComplexity_ge_log hr
end WalshLowerBound

end Papers.arxiv_2408_12683
end
