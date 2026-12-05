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
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Core Loss and Sample Definitions for Quantum Measurement Classes

Born-rule outcome probabilities, quantum sample distributions, conditional label loss operators,
single-sample and generalization losses, optimal in-class loss, and composite loss observables for
measurement concept classes in `arXiv:2408.12683v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_12683.bornProb`: real-valued Born-rule prediction probability
  `Re(tr(ρ M_ŷ))`.
- `Papers.arxiv_2408_12683.IsQuantumSampleDistribution` and
  `Papers.arxiv_2408_12683.pureSampleDistribution`: probability distributions on labeled quantum
  states supported almost everywhere on density matrices, together with pushforwards of pure-state
  vector distributions.
- `Papers.arxiv_2408_12683.IsBoundedLoss` and `Papers.arxiv_2408_12683.IsUnitBoundedLoss`:
  nonnegative `[0, B]`- and `[0, 1]`-bounded loss predicates.
- `Papers.arxiv_2408_12683.condLossOp`, `Papers.arxiv_2408_12683.sampleLoss`,
  `Papers.arxiv_2408_12683.genLoss`, `Papers.arxiv_2408_12683.genLossCLM`, and
  `Papers.arxiv_2408_12683.optLoss`: conditional label loss operator, single-sample expected
  loss, generalization loss, its continuous `ℝ`-linear extension to effect tuples, and optimal
  in-class loss.
- `Papers.arxiv_2408_12683.lossValues` and `Papers.arxiv_2408_12683.lossObservable`: finite
  image of the loss function and composite loss POVM `L^M` on `d × Y` whose expectation on
  `ρ ⊗ |y⟩⟨y|` equals `sampleLoss l M (ρ, y)` (`sum_lossObservable_bornProb_eq_sampleLoss`).

## Source correspondence

- Section II.A (`arXiv:2408.12683v1`, `main.tex:128–145`): Born-rule label prediction
  probabilities `bornProb`, quantum sample distributions `IsQuantumSampleDistribution`, pure-state
  sample distributions `pureSampleDistribution`, single-sample loss `sampleLoss`, generalization
  loss `genLoss`, and optimal in-class loss `optLoss`.
- Section III.A (`arXiv:2408.12683v1`, `main.tex:237–244, 414, 547`):
  bounded loss predicates `IsBoundedLoss` and `IsUnitBoundedLoss`, conditional label loss operator
  `condLossOp`, finite loss value set `lossValues`, composite loss observable `lossObservable`,
  and expectation identity `sum_lossObservable_bornProb_eq_sampleLoss`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder
open MeasureTheory QuantumInformation

namespace Papers.arxiv_2408_12683

section Helpers

private lemma continuous_ofMatrix {m n : Type*} [Finite m] [Finite n] :
    Continuous (CStarMatrix.ofMatrix : Matrix m n ℂ → CStarMatrix m n ℂ) := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [CStarMatrix.ofMatrix_eq_ofMatrixL (m := m) (n := n) (A := ℂ)]
  exact CStarMatrix.ofMatrixL.continuous

private lemma continuous_ofMatrix_symm {m n : Type*} [Finite m] [Finite n] :
    Continuous (CStarMatrix.ofMatrix.symm : CStarMatrix m n ℂ → Matrix m n ℂ) := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have h : (CStarMatrix.ofMatrix.symm : CStarMatrix m n ℂ → Matrix m n ℂ) =
      CStarMatrix.ofMatrixL.symm := by
    ext A
    have happ := congr_fun (CStarMatrix.ofMatrix_eq_ofMatrixL (m := m) (n := n) (A := ℂ))
      (CStarMatrix.ofMatrixL.symm A)
    have hinj : CStarMatrix.ofMatrix.symm A = CStarMatrix.ofMatrixL.symm A :=
      CStarMatrix.ofMatrix.injective (by simp [happ])
    exact congr_arg (fun M : Matrix m n ℂ ↦ M _ _) hinj
  rw [h]; exact CStarMatrix.ofMatrixL.symm.continuous

private lemma ofMatrix_sum {ι m n : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    CStarMatrix.ofMatrix (∑ i ∈ s, f i) = ∑ i ∈ s, CStarMatrix.ofMatrix (f i) :=
  map_sum (CStarMatrix.ofMatrixₗ (R := ℂ)) f s

private lemma posSemidef_sum {ι m : Type*} (s : Finset ι)
    {f : ι → Matrix m m ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma single_diag_mul {Y : Type*} [Fintype Y] [DecidableEq Y] (y y' : Y) :
    Matrix.single y y (1 : ℂ) * Matrix.single y' y' (1 : ℂ) =
      if y' = y then Matrix.single y y (1 : ℂ) else 0 := by
  ext y₁ y₂
  by_cases hy' : y' = y
  · subst hy'
    simp only [ite_true, Matrix.mul_apply, Matrix.single_apply]
    by_cases h12 : y' = y₁ ∧ y' = y₂
    · obtain ⟨rfl, rfl⟩ := h12; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h12 h)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : y' = y₁ ∧ y' = k
      · obtain ⟨rfl, rfl⟩ := hk; simp [show ¬ (y' = y₂) from fun h2 ↦ h12 ⟨rfl, h2⟩]
      · simp [hk]
  · simp only [ite_eq_right_iff.mpr fun h ↦ False.elim (hy' h), Matrix.mul_apply,
      Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (hy' (h2.1.trans h1.2.symm))
    · ring
    · ring
    · ring

private lemma posSemidef_single_diag {Y : Type*} [Finite Y] [DecidableEq Y] (y : Y) :
    (Matrix.single y y (1 : ℂ)).PosSemidef := by
  cases nonempty_fintype Y
  have hconj : (Matrix.single y y (1 : ℂ))ᴴ = Matrix.single y y (1 : ℂ) := by
    ext y₁ y₂; simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h : y = y₂ ∧ y = y₁
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h, show ¬ (y = y₁ ∧ y = y₂) from fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩]
  have hsq : (Matrix.single y y (1 : ℂ))ᴴ * Matrix.single y y (1 : ℂ) =
      Matrix.single y y (1 : ℂ) := by rw [hconj, single_diag_mul]; simp
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma continuous_cstarMatrix_trace {d : Type*} [Fintype d] :
    Continuous (CStarMatrix.trace : CStarMatrix d d ℂ → ℂ) := by
  have h : (CStarMatrix.trace : CStarMatrix d d ℂ → ℂ) =
      fun A ↦ ∑ i : d, (CStarMatrix.ofMatrix.symm A) i i := by
    ext A; simp [CStarMatrix.trace_def, Matrix.trace]
  rw [h]; have := continuous_ofMatrix_symm (m := d) (n := d); fun_prop

private lemma measurableSet_setOf_isDensityMatrix {d : Type*} [Fintype d] :
    MeasurableSet {ρ : Matrix d d ℂ | ρ.IsDensityMatrix} := by
  have h : {ρ : Matrix d d ℂ | ρ.IsDensityMatrix} =
      {ρ : Matrix d d ℂ | (0 : Matrix d d ℂ) ≤ ρ} ∩
        {ρ : Matrix d d ℂ | ∑ i : d, ρ i i = 1} := by
    ext ρ; simp [Matrix.isDensityMatrix_iff, Matrix.nonneg_iff_posSemidef, Matrix.trace]
  rw [h]; exact (isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)).measurableSet

private lemma norm_entry_le_one_of_isDensityMatrix {d : Type*} [Fintype d]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (i j : d) : ‖ρ i j‖ ≤ 1 := by
  refine hρ.posSemidef.norm_le_of_norm_apply_self_le (fun k ↦ ?_) i j
  have hnorm : ‖ρ k k‖ = (ρ k k).re := by
    simpa using (congrArg Complex.re
      (Complex.eq_coe_norm_of_nonneg hρ.posSemidef.diag_nonneg)).symm
  have hsum : ∑ m : d, (ρ m m).re = 1 := by
    simpa [Matrix.trace] using congrArg Complex.re hρ.trace
  rw [hnorm, ← hsum]
  exact Finset.single_le_sum (f := fun m : d ↦ (ρ m m).re)
    (fun m _ ↦ (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1) (Finset.mem_univ k)

private def entryReCLM {d Y : Type*} [Fintype d] [Fintype Y] (ŷ : Y) (j i : d) :
    (Y → CStarMatrix d d ℂ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ (F ŷ j i).re, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul] }
    1 fun F ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans
        (CStarMatrix.norm_entry_le_norm.trans (norm_le_pi_norm F ŷ))

private lemma entryReCLM_apply {d Y : Type*} [Fintype d] [Fintype Y]
    (ŷ : Y) (j i : d) (F : Y → CStarMatrix d d ℂ) : entryReCLM ŷ j i F = (F ŷ j i).re := rfl

private def entryImCLM {d Y : Type*} [Fintype d] [Fintype Y] (ŷ : Y) (j i : d) :
    (Y → CStarMatrix d d ℂ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ (F ŷ j i).im, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul] }
    1 fun F ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans
        (CStarMatrix.norm_entry_le_norm.trans (norm_le_pi_norm F ŷ))

private lemma entryImCLM_apply {d Y : Type*} [Fintype d] [Fintype Y]
    (ŷ : Y) (j i : d) (F : Y → CStarMatrix d d ℂ) : entryImCLM ŷ j i F = (F ŷ j i).im := rfl

end Helpers

/-! ### 1. Born Outcome Probabilities & Quantum Sample Distributions -/

section BornAndSampleDistributions

variable {d Y : Type*} [Fintype d]

/-- Real-valued Born-rule outcome probability `Re(tr(ρ M_ŷ))` of predicting label `ŷ`. -/
def bornProb [Fintype Y] [DecidableEq d]
    (M : QuantumObservable d Y) (ρ : CStarMatrix d d ℂ) (ŷ : Y) : ℝ :=
  (M.prob ρ ŷ).re

theorem bornProb_def [Fintype Y] [DecidableEq d] (M : QuantumObservable d Y) :
    bornProb M = fun ρ ŷ ↦ (M.prob ρ ŷ).re := by rfl
@[simp, grind =] theorem bornProb_apply [Fintype Y] [DecidableEq d]
    (M : QuantumObservable d Y) (ρ : CStarMatrix d d ℂ) (ŷ : Y) :
    bornProb M ρ ŷ = (M.prob ρ ŷ).re := by rfl

/-- Matrix-trace representation of `bornProb` on `CStarMatrix.ofMatrix ρ`. -/
theorem bornProb_ofMatrix [Fintype Y] [DecidableEq d]
    (M : QuantumObservable d Y) (ρ : Matrix d d ℂ) (ŷ : Y) :
    bornProb M (CStarMatrix.ofMatrix ρ) ŷ = ((ρ * CStarMatrix.ofMatrix.symm (M ŷ)).trace).re := by
  simp [bornProb_apply, QuantumObservable.prob_apply, CStarMatrix.trace_def,
    CStarMatrix.ofMatrix_symm_mul]

/-- Born outcome probabilities are nonnegative on density matrices. -/
theorem bornProb_nonneg [Fintype Y] [DecidableEq d]
    (M : QuantumObservable d Y) {ρ : CStarMatrix d d ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (ŷ : Y) : 0 ≤ bornProb M ρ ŷ :=
  (Complex.nonneg_iff.mp (M.prob_nonneg hρ ŷ)).1

/-- Born outcome probabilities sum to `1` across all outcomes on any density matrix. -/
theorem sum_bornProb_eq_one [Fintype Y] [DecidableEq d]
    (M : QuantumObservable d Y) {ρ : CStarMatrix d d ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) : ∑ ŷ : Y, bornProb M ρ ŷ = 1 := by
  simp only [bornProb_apply, ← Complex.re_sum, M.sum_prob_eq_one hρ, Complex.one_re]

/-- Each Born outcome probability on a density matrix is at most `1`. -/
theorem bornProb_le_one [Fintype Y] [DecidableEq d]
    (M : QuantumObservable d Y) {ρ : CStarMatrix d d ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (ŷ : Y) : bornProb M ρ ŷ ≤ 1 := by
  rw [← sum_bornProb_eq_one M hρ]
  exact Finset.single_le_sum (fun y _ ↦ bornProb_nonneg M hρ y) (Finset.mem_univ ŷ)

/-- Continuity of `bornProb M · ŷ` with respect to the state argument. -/
theorem continuous_bornProb [Fintype Y] [DecidableEq d] (M : QuantumObservable d Y) (ŷ : Y) :
    Continuous fun ρ : CStarMatrix d d ℂ ↦ bornProb M ρ ŷ := by
  simp only [bornProb_apply, QuantumObservable.prob_apply]
  exact Complex.continuous_re.comp
    (continuous_cstarMatrix_trace.comp (continuous_id.mul continuous_const))

/-- Quadratic-form expansion `Re(⟨v| M_ŷ |v⟩)` of `bornProb` on a pure state `|v⟩⟨v|`. -/
theorem bornProb_pureState [Fintype Y] [DecidableEq d]
    (M : QuantumObservable d Y) (v : d → ℂ) (ŷ : Y) :
    bornProb M (CStarMatrix.pureState v) ŷ =
      (∑ i : d, ∑ j : d, star (v i) * M ŷ i j * v j).re := by
  rw [bornProb_apply, QuantumObservable.prob_apply, CStarMatrix.trace_def,
    CStarMatrix.ofMatrix_symm_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.pureState_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- A probability distribution `D` on `Matrix d d ℂ × Y` supported a.e. on density matrices. -/
def IsQuantumSampleDistribution [MeasurableSpace Y] (D : Measure (Matrix d d ℂ × Y)) : Prop :=
  IsProbabilityMeasure D ∧ ∀ᵐ s ∂D, s.1.IsDensityMatrix

theorem isQuantumSampleDistribution_def [MeasurableSpace Y] (D : Measure (Matrix d d ℂ × Y)) :
    IsQuantumSampleDistribution D =
      (IsProbabilityMeasure D ∧ ∀ᵐ s ∂D, s.1.IsDensityMatrix) := by rfl
@[simp, grind =] theorem isQuantumSampleDistribution_iff [MeasurableSpace Y]
    {D : Measure (Matrix d d ℂ × Y)} :
    IsQuantumSampleDistribution D ↔
      IsProbabilityMeasure D ∧ ∀ᵐ s ∂D, s.1.IsDensityMatrix := by rfl

/-- A quantum sample distribution is a probability measure. -/
theorem IsQuantumSampleDistribution.isProbabilityMeasure [MeasurableSpace Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) :
    IsProbabilityMeasure D := by exact hD.1

/-- Samples drawn from a quantum sample distribution have density-matrix states almost surely. -/
theorem IsQuantumSampleDistribution.ae_isDensityMatrix [MeasurableSpace Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) :
    ∀ᵐ s ∂D, s.1.IsDensityMatrix := by exact hD.2

/-- Almost-everywhere `CStarMatrix.IsDensityMatrix` property for quantum sample distributions. -/
theorem IsQuantumSampleDistribution.ae_cstarIsDensityMatrix [MeasurableSpace Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) :
    ∀ᵐ s ∂D, CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix s.1) := by
  filter_upwards [hD.ae_isDensityMatrix] with s hs
  rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]

/-- Pushforward of a pure-state vector distribution on `(d → ℂ) × Y` via `(v, y) ↦ (|v⟩⟨v|, y)`. -/
def pureSampleDistribution {d Y : Type*} [MeasurableSpace Y]
    (D_pure : Measure ((d → ℂ) × Y)) : Measure (Matrix d d ℂ × Y) :=
  D_pure.map fun p ↦ (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState p.1), p.2)

theorem pureSampleDistribution_def {d Y : Type*} [MeasurableSpace Y]
    (D_pure : Measure ((d → ℂ) × Y)) :
    pureSampleDistribution D_pure =
      D_pure.map (fun p ↦ (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState p.1), p.2)) := by rfl

/-- Pushing forward a probability measure supported a.e. on unit vectors yields a quantum sample
distribution. -/
theorem isQuantumSampleDistribution_pureSampleDistribution [MeasurableSpace Y]
    (D_pure : Measure ((d → ℂ) × Y)) [IsProbabilityMeasure D_pure]
    (hunit : ∀ᵐ p ∂D_pure, ∑ j : d, p.1 j * star (p.1 j) = 1) :
    IsQuantumSampleDistribution (pureSampleDistribution D_pure) := by
  have hmeas_pure : Measurable fun v : d → ℂ ↦
      CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable fun v : d → ℂ ↦ v i * star (v j)
    exact (measurable_pi_apply i).mul (continuous_star.measurable.comp (measurable_pi_apply j))
  have hmeas : Measurable fun p : (d → ℂ) × Y ↦
      (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState p.1), p.2) :=
    (hmeas_pure.comp measurable_fst).prodMk measurable_snd
  have hmset : MeasurableSet {s : Matrix d d ℂ × Y | s.1.IsDensityMatrix} :=
    measurableSet_setOf_isDensityMatrix.preimage measurable_fst
  rw [isQuantumSampleDistribution_iff, pureSampleDistribution_def]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance, ?_⟩
  rw [ae_map_iff hmeas.aemeasurable hmset]
  filter_upwards [hunit] with p hp
  have hcstar := CStarMatrix.isDensityMatrix_pureState hp
  rwa [CStarMatrix.isDensityMatrix_def] at hcstar

end BornAndSampleDistributions

/-! ### 2. Conditional Label Loss Operator, Generalization Loss & Loss Observable -/

section LossAndObservable

/-- A loss function `l : Y → Y → ℝ` is `[0, B]`-bounded if `0 ≤ l y ŷ ≤ B` everywhere. -/
def IsBoundedLoss {Y : Type*} (l : Y → Y → ℝ) (B : ℝ) : Prop := ∀ y ŷ, 0 ≤ l y ŷ ∧ l y ŷ ≤ B

theorem isBoundedLoss_def {Y : Type*} (l : Y → Y → ℝ) (B : ℝ) :
    IsBoundedLoss l B = ∀ y ŷ, 0 ≤ l y ŷ ∧ l y ŷ ≤ B := by rfl
@[simp, grind =] theorem isBoundedLoss_iff {Y : Type*} {l : Y → Y → ℝ} {B : ℝ} :
    IsBoundedLoss l B ↔ ∀ y ŷ, 0 ≤ l y ŷ ∧ l y ŷ ≤ B := by rfl

/-- Pointwise nonnegativity of a `[0, B]`-bounded loss function. -/
theorem IsBoundedLoss.nonneg {Y : Type*} {l : Y → Y → ℝ} {B : ℝ}
    (hl : IsBoundedLoss l B) (y ŷ : Y) : 0 ≤ l y ŷ := by exact (hl y ŷ).1

/-- Pointwise upper bound `l y ŷ ≤ B` of a `[0, B]`-bounded loss function. -/
theorem IsBoundedLoss.le {Y : Type*} {l : Y → Y → ℝ} {B : ℝ}
    (hl : IsBoundedLoss l B) (y ŷ : Y) : l y ŷ ≤ B := by exact (hl y ŷ).2

/-- Unit-interval `[0, 1]`-bounded loss predicate. -/
def IsUnitBoundedLoss {Y : Type*} (l : Y → Y → ℝ) : Prop := IsBoundedLoss l 1

theorem isUnitBoundedLoss_def {Y : Type*} (l : Y → Y → ℝ) :
    IsUnitBoundedLoss l = IsBoundedLoss l 1 := by rfl
@[simp, grind =] theorem isUnitBoundedLoss_iff {Y : Type*} {l : Y → Y → ℝ} :
    IsUnitBoundedLoss l ↔ IsBoundedLoss l 1 := by rfl

variable {d Y : Type*} [Fintype d] [Fintype Y]

/-- Conditional label loss operator `∑ ŷ, l(y, ŷ) M_ŷ` for true label `y` and predictor `M`. -/
def condLossOp [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) : CStarMatrix d d ℂ :=
  ∑ ŷ : Y, (l y ŷ : ℂ) • M ŷ

theorem condLossOp_def [DecidableEq d] (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    condLossOp l M = fun y ↦ ∑ ŷ : Y, (l y ŷ : ℂ) • M ŷ := by rfl
@[simp, grind =] theorem condLossOp_apply [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) :
    condLossOp l M y = ∑ ŷ : Y, (l y ŷ : ℂ) • M ŷ := by rfl

/-- Matrix representation of `condLossOp l M y` as a linear combination of effect matrices. -/
theorem ofMatrix_symm_condLossOp [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) :
    CStarMatrix.ofMatrix.symm (condLossOp l M y) =
      ∑ ŷ : Y, (l y ŷ : ℂ) • CStarMatrix.ofMatrix.symm (M ŷ) := by
  change (CStarMatrix.ofMatrixₗ (R := ℂ)).symm (condLossOp l M y) = _
  rw [condLossOp_apply, map_sum]
  exact Finset.sum_congr rfl fun ŷ _ ↦ map_smul _ _ _

/-- The conditional label loss operator `condLossOp l M y` is self-adjoint. -/
theorem isSelfAdjoint_condLossOp [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) :
    IsSelfAdjoint (condLossOp l M y) := by
  rw [IsSelfAdjoint, condLossOp_apply, star_sum]
  refine Finset.sum_congr rfl fun ŷ _ ↦ ?_
  rw [star_smul, Complex.star_def, Complex.conj_ofReal,
    (IsSelfAdjoint.of_nonneg (M.nonneg ŷ)).star_eq]

/-- Matrix representation of `condLossOp l M y` is Hermitian. -/
theorem isHermitian_ofMatrix_symm_condLossOp [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) :
    (CStarMatrix.ofMatrix.symm (condLossOp l M y)).IsHermitian := by
  rw [ofMatrix_symm_condLossOp]
  refine Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_
  rw [IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun ŷ _ ↦ ?_
  have hM := (CStarMatrix.nonneg_iff_posSemidef.mp (M.nonneg ŷ)).isHermitian
  change ((l y ŷ : ℂ) • CStarMatrix.ofMatrix.symm (M ŷ))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]

/-- Expected single-sample Born loss `∑ ŷ, l(y, ŷ) Re(tr(ρ M_ŷ))` on sample `s = (ρ, y)`. -/
def sampleLoss [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (s : Matrix d d ℂ × Y) : ℝ :=
  ∑ ŷ : Y, l s.2 ŷ * bornProb M (CStarMatrix.ofMatrix s.1) ŷ

theorem sampleLoss_def [DecidableEq d] (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    sampleLoss l M =
      fun s : Matrix d d ℂ × Y ↦ ∑ ŷ : Y, l s.2 ŷ * bornProb M (CStarMatrix.ofMatrix s.1) ŷ := by
  rfl
@[simp, grind =] theorem sampleLoss_apply [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (s : Matrix d d ℂ × Y) :
    sampleLoss l M s = ∑ ŷ : Y, l s.2 ŷ * bornProb M (CStarMatrix.ofMatrix s.1) ŷ := by rfl

/-- Single-sample loss equals `Re(tr(ρ condLossOp l M y))`. -/
theorem sampleLoss_eq_re_trace_condLossOp [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (ρ : Matrix d d ℂ) (y : Y) :
    sampleLoss l M (ρ, y) =
      RCLike.re (ρ * CStarMatrix.ofMatrix.symm (condLossOp l M y)).trace := by
  rw [sampleLoss_apply, ofMatrix_symm_condLossOp, Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun ŷ _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, RCLike.re_eq_complex_re, smul_eq_mul,
    Complex.re_ofReal_mul, bornProb_ofMatrix]

/-- Commuted trace form `Re(tr(condLossOp l M y · ρ))` of single-sample loss. -/
theorem sampleLoss_eq_re_trace_condLossOp_mul [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (ρ : Matrix d d ℂ) (y : Y) :
    sampleLoss l M (ρ, y) =
      RCLike.re (CStarMatrix.ofMatrix.symm (condLossOp l M y) * ρ).trace := by
  rw [sampleLoss_eq_re_trace_condLossOp, Matrix.trace_mul_comm]

/-- Continuity of `ρ ↦ sampleLoss l M (ρ, y)` for fixed label `y`. -/
theorem continuous_sampleLoss_fst [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) :
    Continuous fun ρ : Matrix d d ℂ ↦ sampleLoss l M (ρ, y) := by
  simp only [sampleLoss_apply]
  have : ∀ ŷ : Y, Continuous fun ρ : Matrix d d ℂ ↦ bornProb M (CStarMatrix.ofMatrix ρ) ŷ :=
    fun ŷ ↦ (continuous_bornProb M ŷ).comp continuous_ofMatrix
  fun_prop

/-- Measurability of `sampleLoss l M` on `Matrix d d ℂ × Y`. -/
theorem measurable_sampleLoss [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) : Measurable (sampleLoss l M) := by
  rw [sampleLoss_def]
  refine Finset.measurable_sum _ fun ŷ _ ↦ ?_
  have hl : Measurable fun s : Matrix d d ℂ × Y ↦ l s.2 ŷ :=
    (measurable_of_finite fun y : Y ↦ l y ŷ).comp measurable_snd
  have hcont : Continuous fun ρ : Matrix d d ℂ ↦ bornProb M (CStarMatrix.ofMatrix ρ) ŷ :=
    (continuous_bornProb M ŷ).comp continuous_ofMatrix
  exact hl.mul (hcont.measurable.comp measurable_fst)

/-- Uniform `ℓ¹` upper bound on `|sampleLoss l M s|` when `s.1` is a density matrix. -/
theorem abs_sampleLoss_le_sum [DecidableEq d]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) {s : Matrix d d ℂ × Y}
    (hs : s.1.IsDensityMatrix) :
    |sampleLoss l M s| ≤ ∑ y : Y, ∑ ŷ : Y, |l y ŷ| := by
  have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix s.1) := by
    rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
  calc
    |sampleLoss l M s|
        ≤ ∑ ŷ : Y, |l s.2 ŷ * bornProb M (CStarMatrix.ofMatrix s.1) ŷ| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ŷ : Y, |l s.2 ŷ| * bornProb M (CStarMatrix.ofMatrix s.1) ŷ :=
          Finset.sum_congr rfl fun ŷ _ ↦ by
            rw [abs_mul, abs_of_nonneg (bornProb_nonneg M hcstar ŷ)]
    _ ≤ ∑ ŷ : Y, |l s.2 ŷ| * 1 :=
          Finset.sum_le_sum fun ŷ _ ↦
            mul_le_mul_of_nonneg_left (bornProb_le_one M hcstar ŷ) (abs_nonneg _)
    _ = ∑ ŷ : Y, |l s.2 ŷ| := by simp
    _ ≤ ∑ y : Y, ∑ ŷ : Y, |l y ŷ| :=
          Finset.single_le_sum (f := fun y : Y ↦ ∑ ŷ : Y, |l y ŷ|)
            (fun y _ ↦ Finset.sum_nonneg fun ŷ _ ↦ abs_nonneg (l y ŷ)) (Finset.mem_univ s.2)

/-- Nonnegativity of `sampleLoss l M s` for nonnegative losses on density-matrix states. -/
theorem sampleLoss_nonneg_of_nonneg [DecidableEq d]
    {l : Y → Y → ℝ} (hl : ∀ y ŷ, 0 ≤ l y ŷ) (M : QuantumObservable d Y)
    {s : Matrix d d ℂ × Y} (hs : s.1.IsDensityMatrix) : 0 ≤ sampleLoss l M s := by
  have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix s.1) := by
    rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
  exact Finset.sum_nonneg fun ŷ _ ↦ mul_nonneg (hl s.2 ŷ) (bornProb_nonneg M hcstar ŷ)

/-- For `[0, B]`-bounded losses and density-matrix states, `sampleLoss l M s` lies in `[0, B]`. -/
theorem sampleLoss_mem_Icc [DecidableEq d]
    {l : Y → Y → ℝ} {B : ℝ} (hl : IsBoundedLoss l B) (M : QuantumObservable d Y)
    {s : Matrix d d ℂ × Y} (hs : s.1.IsDensityMatrix) :
    0 ≤ sampleLoss l M s ∧ sampleLoss l M s ≤ B := by
  have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix s.1) := by
    rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
  refine ⟨sampleLoss_nonneg_of_nonneg hl.nonneg M hs, ?_⟩
  calc
    sampleLoss l M s
        ≤ ∑ ŷ : Y, B * bornProb M (CStarMatrix.ofMatrix s.1) ŷ :=
          Finset.sum_le_sum fun ŷ _ ↦
            mul_le_mul_of_nonneg_right (hl.le s.2 ŷ) (bornProb_nonneg M hcstar ŷ)
    _ = B * ∑ ŷ : Y, bornProb M (CStarMatrix.ofMatrix s.1) ŷ := (Finset.mul_sum _ _ _).symm
    _ = B := by rw [sum_bornProb_eq_one M hcstar, mul_one]

/-- Integrability of `sampleLoss l M` under any quantum sample distribution `D`. -/
theorem integrable_sampleLoss [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) : Integrable (sampleLoss l M) D := by
  have := hD.isProbabilityMeasure
  refine Integrable.mono' (integrable_const (∑ y : Y, ∑ ŷ : Y, |l y ŷ|))
    (measurable_sampleLoss l M).aestronglyMeasurable ?_
  filter_upwards [hD.ae_isDensityMatrix] with s hs
  rw [Real.norm_eq_abs]; exact abs_sampleLoss_le_sum l M hs

/-- Expected generalization loss `E_{(ρ, y) ~ D}[sampleLoss l M (ρ, y)]` of predictor `M`. -/
def genLoss [DecidableEq d] [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) (M : QuantumObservable d Y) : ℝ :=
  ∫ s, sampleLoss l M s ∂D

theorem genLoss_def [DecidableEq d] [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) :
    genLoss D l = fun M : QuantumObservable d Y ↦ ∫ s, sampleLoss l M s ∂D := by rfl
@[simp, grind =] theorem genLoss_apply [DecidableEq d] [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    genLoss D l M = ∫ s, sampleLoss l M s ∂D := by rfl

/-- Generalization loss is nonnegative for nonnegative losses under any quantum sample
distribution. -/
theorem genLoss_nonneg_of_nonneg [DecidableEq d] [MeasurableSpace Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    {l : Y → Y → ℝ} (hl : ∀ y ŷ, 0 ≤ l y ŷ) (M : QuantumObservable d Y) :
    0 ≤ genLoss D l M := by
  rw [genLoss_apply]; refine integral_nonneg_of_ae ?_
  filter_upwards [hD.ae_isDensityMatrix] with s hs
  exact sampleLoss_nonneg_of_nonneg hl M hs

/-- Generalization loss lies in `[0, B]` for `[0, B]`-bounded losses under any quantum sample
distribution. -/
theorem genLoss_mem_Icc [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    {l : Y → Y → ℝ} {B : ℝ} (hl : IsBoundedLoss l B) (M : QuantumObservable d Y) :
    0 ≤ genLoss D l M ∧ genLoss D l M ≤ B := by
  have := hD.isProbabilityMeasure
  refine ⟨genLoss_nonneg_of_nonneg hD hl.nonneg M, ?_⟩
  rw [genLoss_apply]
  calc
    ∫ s, sampleLoss l M s ∂D ≤ ∫ _, B ∂D := by
      refine integral_mono_ae (integrable_sampleLoss hD l M) (integrable_const B) ?_
      filter_upwards [hD.ae_isDensityMatrix] with s hs; exact (sampleLoss_mem_Icc hl M hs).2
    _ = B := by simp

/-- Continuous `ℝ`-linear extension of `genLoss D l` to `Y → CStarMatrix d d ℂ`. -/
def genLossCLM [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) : (Y → CStarMatrix d d ℂ) →L[ℝ] ℝ :=
  ∑ ŷ : Y, ∑ i : d, ∑ j : d,
    ((∫ s, l s.2 ŷ * (s.1 i j).re ∂D) • entryReCLM ŷ j i -
      (∫ s, l s.2 ŷ * (s.1 i j).im ∂D) • entryImCLM ŷ j i)

@[simp, grind =] theorem genLossCLM_apply [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) (F : Y → CStarMatrix d d ℂ) :
    genLossCLM D l F =
      ∑ ŷ : Y, ∑ i : d, ∑ j : d,
        ((∫ s, l s.2 ŷ * (s.1 i j).re ∂D) * (F ŷ j i).re -
          (∫ s, l s.2 ŷ * (s.1 i j).im ∂D) * (F ŷ j i).im) := by
  simp [genLossCLM, entryReCLM_apply, entryImCLM_apply]

theorem genLossCLM_def [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) :
    ⇑(genLossCLM D l) = fun F : Y → CStarMatrix d d ℂ ↦
      ∑ ŷ : Y, ∑ i : d, ∑ j : d,
        ((∫ s, l s.2 ŷ * (s.1 i j).re ∂D) * (F ŷ j i).re -
          (∫ s, l s.2 ŷ * (s.1 i j).im ∂D) * (F ŷ j i).im) := by
  ext F; exact genLossCLM_apply D l F

/-- Evaluating the continuous linear functional `genLossCLM D l` on an observable `M` recovers
`genLoss D l M`. -/
theorem genLossCLM_coe [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    genLossCLM D l (⇑M) = genLoss D l M := by
  have := hD.isProbabilityMeasure
  have hint_part : ∀ (φ : ℂ → ℝ), Continuous φ → (∀ z, |φ z| ≤ ‖z‖) → ∀ (ŷ : Y) (i j : d),
      Integrable (fun s : Matrix d d ℂ × Y ↦ l s.2 ŷ * φ (s.1 i j)) D :=
    fun φ hφc hφb ŷ i j ↦ by
      have hm : Measurable fun s : Matrix d d ℂ × Y ↦ l s.2 ŷ * φ (s.1 i j) :=
        ((measurable_of_finite fun y : Y ↦ l y ŷ).comp measurable_snd).mul
          (hφc.measurable.comp
            ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)))
      refine Integrable.mono' (integrable_const (∑ y : Y, |l y ŷ|)) hm.aestronglyMeasurable ?_
      filter_upwards [hD.ae_isDensityMatrix] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul_of_nonneg_left
        ((hφb _).trans (norm_entry_le_one_of_isDensityMatrix hs i j)) (abs_nonneg _)).trans ?_
      rw [mul_one]
      exact Finset.single_le_sum (f := fun y : Y ↦ |l y ŷ|)
        (fun y _ ↦ abs_nonneg (l y ŷ)) (Finset.mem_univ s.2)
  have hint_re := hint_part Complex.re Complex.continuous_re Complex.abs_re_le_norm
  have hint_im := hint_part Complex.im Complex.continuous_im Complex.abs_im_le_norm
  have hint_term : ∀ (ŷ : Y) (i j : d),
      Integrable (fun s : Matrix d d ℂ × Y ↦
        l s.2 ŷ * ((s.1 i j).re * (M ŷ j i).re - (s.1 i j).im * (M ŷ j i).im)) D := fun ŷ i j ↦ by
    have heq : (fun s : Matrix d d ℂ × Y ↦
        l s.2 ŷ * ((s.1 i j).re * (M ŷ j i).re - (s.1 i j).im * (M ŷ j i).im)) =
      fun s ↦ (l s.2 ŷ * (s.1 i j).re) * (M ŷ j i).re -
        (l s.2 ŷ * (s.1 i j).im) * (M ŷ j i).im := by ext s; ring
    rw [heq]; exact ((hint_re ŷ i j).mul_const _).sub ((hint_im ŷ i j).mul_const _)
  have hterm : ∀ (ŷ : Y) (i j : d),
      (∫ s, l s.2 ŷ * (s.1 i j).re ∂D) * (M ŷ j i).re -
        (∫ s, l s.2 ŷ * (s.1 i j).im ∂D) * (M ŷ j i).im =
      ∫ s, l s.2 ŷ * ((s.1 i j).re * (M ŷ j i).re - (s.1 i j).im * (M ŷ j i).im) ∂D :=
    fun ŷ i j ↦ by
      rw [← integral_mul_const, ← integral_mul_const,
        ← integral_sub ((hint_re ŷ i j).mul_const _) ((hint_im ŷ i j).mul_const _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
  rw [genLossCLM_apply, genLoss_apply]
  simp_rw [hterm, ← integral_finsetSum _ fun j _ ↦ hint_term _ _ j,
    ← integral_finsetSum _ fun i _ ↦ integrable_sum _ fun j _ ↦ hint_term _ i j,
    ← integral_finsetSum _ fun ŷ _ ↦
      integrable_sum _ fun i _ ↦ integrable_sum _ fun j _ ↦ hint_term ŷ i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [sampleLoss_apply]
  refine Finset.sum_congr rfl fun ŷ _ ↦ ?_
  rw [bornProb_ofMatrix, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply,
    Complex.re_sum, Complex.mul_re, Finset.mul_sum]

/-- Optimal generalization loss `inf_{M ∈ C} genLoss D l M` over a concept class `C`. -/
def optLoss [DecidableEq d] [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) (C : Set (QuantumObservable d Y)) : ℝ :=
  sInf (genLoss D l '' C)

theorem optLoss_def [DecidableEq d] [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) :
    optLoss D l = fun C : Set (QuantumObservable d Y) ↦ sInf (genLoss D l '' C) := by rfl
@[simp, grind =] theorem optLoss_apply [DecidableEq d] [MeasurableSpace Y]
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ) (C : Set (QuantumObservable d Y)) :
    optLoss D l C = sInf (genLoss D l '' C) := by rfl

/-- Generalization losses over any concept class `C` are bounded below under a quantum sample
distribution. -/
theorem bddBelow_image_genLoss [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (l : Y → Y → ℝ) (C : Set (QuantumObservable d Y)) : BddBelow (genLoss D l '' C) := by
  have := hD.isProbabilityMeasure
  refine ⟨-(∑ y : Y, ∑ ŷ : Y, |l y ŷ|), ?_⟩
  rintro _ ⟨M, -, rfl⟩
  rw [genLoss_apply]; refine neg_le_of_abs_le ?_
  calc
    |∫ s, sampleLoss l M s ∂D| ≤ ∫ s, |sampleLoss l M s| ∂D := abs_integral_le_integral_abs
    _ ≤ ∫ _, (∑ y : Y, ∑ ŷ : Y, |l y ŷ|) ∂D := by
          refine integral_mono_ae (integrable_sampleLoss hD l M).abs (integrable_const _) ?_
          filter_upwards [hD.ae_isDensityMatrix] with s hs; exact abs_sampleLoss_le_sum l M hs
    _ = ∑ y : Y, ∑ ŷ : Y, |l y ŷ| := by simp

/-- Generalization losses over `C` are bounded below by `0` when `l` is nonnegative. -/
theorem bddBelow_image_genLoss_of_nonneg [DecidableEq d] [MeasurableSpace Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    {l : Y → Y → ℝ} (hl : ∀ y ŷ, 0 ≤ l y ŷ) (C : Set (QuantumObservable d Y)) :
    BddBelow (genLoss D l '' C) :=
  ⟨0, fun _ ⟨M, _, hEq⟩ ↦ hEq ▸ genLoss_nonneg_of_nonneg hD hl M⟩

/-- Optimal in-class loss is at most the generalization loss of any member `M ∈ C`. -/
theorem optLoss_le_genLoss [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (l : Y → Y → ℝ) {C : Set (QuantumObservable d Y)} {M : QuantumObservable d Y}
    (hM : M ∈ C) : optLoss D l C ≤ genLoss D l M := by
  rw [optLoss_apply]; exact csInf_le (bddBelow_image_genLoss hD l C) ⟨M, hM, rfl⟩

/-- Greatest-lower-bound characterization of `optLoss D l C` on a nonempty concept class `C`. -/
theorem le_optLoss_iff [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (l : Y → Y → ℝ) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) {b : ℝ} :
    b ≤ optLoss D l C ↔ ∀ M ∈ C, b ≤ genLoss D l M := by
  rw [optLoss_apply, le_csInf_iff (bddBelow_image_genLoss hD l C) (hC.image _)]
  exact ⟨fun hb M hM ↦ hb _ ⟨M, hM, rfl⟩, fun hb _ ⟨M, hM, hEq⟩ ↦ hEq ▸ hb M hM⟩

/-- Finite set `{l y ŷ | y, ŷ : Y}` of values attained by the loss function `l`. -/
def lossValues (l : Y → Y → ℝ) : Finset ℝ := by
  classical exact (Finset.univ : Finset (Y × Y)).image fun p ↦ l p.1 p.2

@[simp, grind =] theorem mem_lossValues_iff {l : Y → Y → ℝ} {z : ℝ} :
    z ∈ lossValues l ↔ ∃ y ŷ : Y, l y ŷ = z := by
  classical simp [lossValues, Prod.exists]

theorem lossValues_def [DecidableEq ℝ] (l : Y → Y → ℝ) :
    lossValues l = (Finset.univ : Finset (Y × Y)).image (fun p ↦ l p.1 p.2) := by
  ext z; simp [mem_lossValues_iff, Prod.exists]

/-- Every pair `(y, ŷ)` realizes a value `l y ŷ` in `lossValues l`. -/
theorem mem_lossValues_self (l : Y → Y → ℝ) (y ŷ : Y) : l y ŷ ∈ lossValues l :=
  mem_lossValues_iff.mpr ⟨y, ŷ, rfl⟩

/-- Composite loss observable `L^M` on `(d × Y)` with outcomes `z : lossValues l` and effects
`L^M_z = ∑_{y, ŷ} 1_{l(y, ŷ) = z} M_ŷ ⊗ |y⟩⟨y|`. -/
def lossObservable [DecidableEq d] [DecidableEq Y]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    QuantumObservable (d × Y) (lossValues l) :=
  QuantumObservable.mk
    (fun z ↦ CStarMatrix.ofMatrix
      (∑ p : Y × Y, {q : Y × Y | l q.1 q.2 = (z : ℝ)}.indicator
        (fun q ↦ CStarMatrix.ofMatrix.symm (M q.2) ⊗ₖ Matrix.single q.1 q.1 (1 : ℂ)) p))
    (fun z ↦ by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      refine posSemidef_sum Finset.univ fun p _ ↦ ?_
      by_cases hp : p ∈ {q : Y × Y | l q.1 q.2 = (z : ℝ)}
      · rw [Set.indicator_of_mem hp]
        exact (CStarMatrix.nonneg_iff_posSemidef.mp (M.nonneg p.2)).kronecker
          (posSemidef_single_diag p.1)
      · rw [Set.indicator_of_notMem hp]; exact Matrix.PosSemidef.zero)
    (by
      rw [← ofMatrix_sum]; change CStarMatrix.ofMatrix _ = CStarMatrix.ofMatrix 1
      refine congrArg CStarMatrix.ofMatrix ?_
      ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩; simp only [Matrix.sum_apply]; rw [Finset.sum_comm]
      have hpoint : ∀ p : Y × Y,
          (∑ z : lossValues l,
            ({q : Y × Y | l q.1 q.2 = (z : ℝ)}.indicator
              (fun q ↦ CStarMatrix.ofMatrix.symm (M q.2) ⊗ₖ
                Matrix.single q.1 q.1 (1 : ℂ)) p) (i₁, y₁) (i₂, y₂)) =
          (CStarMatrix.ofMatrix.symm (M p.2) ⊗ₖ
            Matrix.single p.1 p.1 (1 : ℂ)) (i₁, y₁) (i₂, y₂) := by
        intro p
        let z₀ : lossValues l := ⟨l p.1 p.2, mem_lossValues_self l p.1 p.2⟩
        have hpz₀ : p ∈ {q : Y × Y | l q.1 q.2 = (z₀ : ℝ)} := rfl
        rw [Finset.sum_eq_single z₀]
        · rw [Set.indicator_of_mem hpz₀]
        · intro z _ hne
          rw [Set.indicator_of_notMem
            (fun hpz ↦ hne (Subtype.ext (hpz : l p.1 p.2 = (z : ℝ)).symm)), Matrix.zero_apply]
        · intro hz; exact False.elim (hz (Finset.mem_univ z₀))
      simp_rw [hpoint, Matrix.kroneckerMap_apply]; rw [Fintype.sum_prod_type]
      by_cases hy : y₁ = y₂
      · subst hy
        have hcollapse : ∀ y : Y,
            (∑ ŷ : Y, CStarMatrix.ofMatrix.symm (M ŷ) i₁ i₂ *
              Matrix.single y y (1 : ℂ) y₁ y₁) =
            if y = y₁ then ∑ ŷ : Y, CStarMatrix.ofMatrix.symm (M ŷ) i₁ i₂ else 0 := fun y ↦ by
          by_cases h : y = y₁
          · subst h; simp [Matrix.single]
          · simp [Matrix.single, h]
        simp_rw [hcollapse, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hsumM : ∑ ŷ : Y, CStarMatrix.ofMatrix.symm (M ŷ) = 1 := by
          apply CStarMatrix.ofMatrix.injective
          rw [ofMatrix_sum]; simp only [Equiv.apply_symm_apply, M.sum_eq_one]; rfl
        have hentry := congr_arg (fun X : Matrix d d ℂ ↦ X i₁ i₂) hsumM
        rw [Matrix.sum_apply] at hentry; rw [hentry]; simp [Matrix.one_apply]
      · have hzero : ∀ y : Y, Matrix.single y y (1 : ℂ) y₁ y₂ = 0 := fun y ↦ by
          simp only [Matrix.single_apply]
          split_ifs with h
          · exact False.elim (hy (h.1.symm.trans h.2))
          · rfl
        simp [hzero, hy])

theorem lossObservable_def [DecidableEq d] [DecidableEq Y]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    ⇑(lossObservable l M) =
      fun z : lossValues l ↦ CStarMatrix.ofMatrix
        (∑ p : Y × Y, {q : Y × Y | l q.1 q.2 = (z : ℝ)}.indicator
          (fun q ↦ CStarMatrix.ofMatrix.symm (M q.2) ⊗ₖ Matrix.single q.1 q.1 (1 : ℂ)) p) := by
  rfl

@[simp, grind =] theorem lossObservable_apply [DecidableEq d] [DecidableEq Y]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (z : lossValues l) :
    lossObservable l M z =
      CStarMatrix.ofMatrix
        (∑ p : Y × Y, {q : Y × Y | l q.1 q.2 = (z : ℝ)}.indicator
          (fun q ↦ CStarMatrix.ofMatrix.symm (M q.2) ⊗ₖ Matrix.single q.1 q.1 (1 : ℂ)) p) := by
  rfl

/-- Filtered-sum representation of the effect `lossObservable l M z`. -/
theorem lossObservable_apply_filter [DecidableEq d] [DecidableEq Y] [DecidableEq ℝ]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (z : lossValues l) :
    lossObservable l M z =
      CStarMatrix.ofMatrix
        (∑ p ∈ (Finset.univ : Finset (Y × Y)).filter (fun p ↦ l p.1 p.2 = (z : ℝ)),
          CStarMatrix.ofMatrix.symm (M p.2) ⊗ₖ Matrix.single p.1 p.1 (1 : ℂ)) := by
  rw [lossObservable_apply]; refine congrArg CStarMatrix.ofMatrix ?_
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ {q : Y × Y | l q.1 q.2 = (z : ℝ)}
  · have heq : l p.1 p.2 = (z : ℝ) := hp
    rw [Set.indicator_of_mem hp, ite_eq_left_iff.mpr fun h ↦ False.elim (h heq)]
  · have hne : ¬ (l p.1 p.2 = (z : ℝ)) := hp
    rw [Set.indicator_of_notMem hp, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]

/-- Expected value of the composite loss observable `lossObservable l M` on `ρ ⊗ |y⟩⟨y|` equals
`sampleLoss l M (ρ, y)`. -/
theorem sum_lossObservable_bornProb_eq_sampleLoss [DecidableEq d] [DecidableEq Y]
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (ρ : Matrix d d ℂ) (y : Y) :
    ∑ z : lossValues l,
        (z : ℝ) * bornProb (lossObservable l M)
          (CStarMatrix.ofMatrix (ρ ⊗ₖ Matrix.single y y (1 : ℂ))) z =
      sampleLoss l M (ρ, y) := by
  have hprob : ∀ z : lossValues l,
      bornProb (lossObservable l M)
        (CStarMatrix.ofMatrix (ρ ⊗ₖ Matrix.single y y (1 : ℂ))) z =
      ∑ p : Y × Y, {q : Y × Y | l q.1 q.2 = (z : ℝ)}.indicator
        (fun q ↦ if q.1 = y then bornProb M (CStarMatrix.ofMatrix ρ) q.2 else 0) p := by
    intro z
    rw [bornProb_ofMatrix, lossObservable_apply, Equiv.symm_apply_apply,
      Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ {q : Y × Y | l q.1 q.2 = (z : ℝ)}
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
        ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, single_diag_mul y p.1]
      by_cases hy' : p.1 = y
      · subst hy'
        have htr : (Matrix.single p.1 p.1 (1 : ℂ)).trace = 1 := by
          simp [Matrix.trace, Matrix.single]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
          htr, mul_one, ← bornProb_ofMatrix]
      · simp [hy']
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
        Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  simp_rw [hprob, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcollapse : ∀ p : Y × Y,
      (∑ z : lossValues l,
        (z : ℝ) * {q : Y × Y | l q.1 q.2 = (z : ℝ)}.indicator
          (fun q ↦ if q.1 = y then bornProb M (CStarMatrix.ofMatrix ρ) q.2 else 0) p) =
      l p.1 p.2 * (if p.1 = y then bornProb M (CStarMatrix.ofMatrix ρ) p.2 else 0) := by
    intro p
    let z₀ : lossValues l := ⟨l p.1 p.2, mem_lossValues_self l p.1 p.2⟩
    have hpz₀ : p ∈ {q : Y × Y | l q.1 q.2 = (z₀ : ℝ)} := rfl
    rw [Finset.sum_eq_single z₀]
    · rw [Set.indicator_of_mem hpz₀]
    · intro z _ hne
      rw [Set.indicator_of_notMem
        (fun hpz ↦ hne (Subtype.ext (hpz : l p.1 p.2 = (z : ℝ)).symm)), mul_zero]
    · intro hz; exact False.elim (hz (Finset.mem_univ z₀))
  simp_rw [hcollapse]; rw [Fintype.sum_prod_type]
  have hinner : ∀ y' : Y,
      (∑ ŷ : Y, l y' ŷ * (if y' = y then bornProb M (CStarMatrix.ofMatrix ρ) ŷ else 0)) =
      if y' = y then sampleLoss l M (ρ, y) else 0 := fun y' ↦ by
    by_cases h : y' = y
    · subst h; simp [sampleLoss_apply]
    · simp [h]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end LossAndObservable

end Papers.arxiv_2408_12683
end
