module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v1),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Foundations for Universal Batch Learning Under Misspecification

Core definitions and API for unsupervised universal batch learning under model misspecification
with log-loss (`arXiv:2405.07252v1`, Section II-B).

## Main declarations

* `batchPrefix`, `testOutcome`, `snocSeq`: splitting a sequence $y^N \in Y^N$ ($N \ge 1$) into
  training prefix $y^{N-1}$ and test outcome $y_N$.
* `condProb`, `modelCondKernel`: conditional probability $P(y_N \mid y^{N-1})$ and induced
  predictive kernel $Y^{N-1} \to \mathrm{PMF}\, Y$.
* `condKLDiv`, `condKLDivModel`, `condSetDiv`: conditional KL divergences
  $D_{c,N}(P_\phi \| Q)$, $D_{c,N}(P_\phi \| P_\theta)$, and $D_{c,N}(P_\phi \| \Theta)$.
* `batchRegret`, `minimaxBatchRegret`: per-model log-loss regret $R_N(P_\phi, P_\theta, Q)$ and
  min-max regret $R^*_N(\Theta, \Phi)$.
* `IsFinPriorOn`, `priorExpectation`, `priorExpectationReal`, `priorJointPMF`,
  `priorCondMutualInfo`, `condCapacity`, `mixturePredictor`, `regretObjective`: finitely
  supported priors $\pi$, conditional mutual information $I(Y_N; \Phi \mid Y^{N-1})$, conditional
  capacity $C_{c,N}(\Phi)$, Bayesian mixture universal predictor $Q_\pi(y_N \mid y^{N-1})$, and
  objective $J(\pi)$.

## Source correspondence

* Section II-B (`Basic definitions`, `main.tex:152-201`) in `arXiv:2405.07252v1`:
  `batchRegret`, `minimaxBatchRegret`, `condCapacity`, `condKLDiv`, `condKLDivModel`,
  `condSetDiv`, `priorExpectation`, `priorExpectationReal`.
* Theorem 1 (`\label{ThmFirst}`, `main.tex:208-223`) in `arXiv:2405.07252v1`:
  `mixturePredictor`, `regretObjective`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2405_07252

section Sequences

variable {Y : Type*}

/-- Training prefix $y^{N-1}$ of a length-$N$ sequence $y^N$ when $1 \le N$. -/
@[expose] def batchPrefix {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Y) : Fin (N - 1) → Y :=
  fun i ↦ y ⟨i.1, by omega⟩

/-- Definitional unfolding of `batchPrefix`. -/
lemma batchPrefix_def {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Y) :
    batchPrefix hN y = fun i ↦ y ⟨i.1, by omega⟩ := rfl

@[simp]
lemma batchPrefix_apply {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Y) (i : Fin (N - 1)) :
    batchPrefix hN y i = y ⟨i.1, by omega⟩ := rfl

/-- Test outcome $y_N$ at the final coordinate of a length-$N$ sequence $y^N$ when $1 \le N$. -/
@[expose] def testOutcome {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Y) : Y :=
  y ⟨N - 1, by omega⟩

/-- Definitional unfolding of `testOutcome`. -/
lemma testOutcome_def {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Y) :
    testOutcome hN y = y ⟨N - 1, by omega⟩ := rfl

/-- Concatenate a training prefix $u \in Y^{N-1}$ with a test outcome $z \in Y$ into $Y^N$. -/
@[expose] def snocSeq {N : ℕ} (_hN : 1 ≤ N) (u : Fin (N - 1) → Y) (z : Y) : Fin N → Y :=
  fun i ↦ if hi : i.1 < N - 1 then u ⟨i.1, hi⟩ else z

/-- Definitional unfolding of `snocSeq`. -/
lemma snocSeq_def {N : ℕ} (hN : 1 ≤ N) (u : Fin (N - 1) → Y) (z : Y) :
    snocSeq hN u z = fun i ↦ if hi : i.1 < N - 1 then u ⟨i.1, hi⟩ else z := rfl

@[simp]
lemma batchPrefix_snocSeq {N : ℕ} (hN : 1 ≤ N) (u : Fin (N - 1) → Y) (z : Y) :
    batchPrefix hN (snocSeq hN u z) = u := by
  ext i
  simp [batchPrefix, snocSeq, i.2]

@[simp]
lemma testOutcome_snocSeq {N : ℕ} (hN : 1 ≤ N) (u : Fin (N - 1) → Y) (z : Y) :
    testOutcome hN (snocSeq hN u z) = z := by
  simp [testOutcome, snocSeq]

@[simp]
lemma snocSeq_batchPrefix_testOutcome {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Y) :
    snocSeq hN (batchPrefix hN y) (testOutcome hN y) = y := by
  ext i
  by_cases hi : i.1 < N - 1
  · simp [snocSeq, batchPrefix, hi]
  · have hidx : i.1 = N - 1 := by omega
    have heq : i = ⟨N - 1, by omega⟩ := Fin.ext hidx
    simp [snocSeq, testOutcome, heq]

/-- Equivalence splitting `Fin N → Y` into `(Fin (N - 1) → Y) × Y` for `1 ≤ N`. -/
@[expose] def seqSplitEquiv {N : ℕ} (hN : 1 ≤ N) : (Fin N → Y) ≃ (Fin (N - 1) → Y) × Y where
  toFun y := (batchPrefix hN y, testOutcome hN y)
  invFun p := snocSeq hN p.1 p.2
  left_inv y := snocSeq_batchPrefix_testOutcome hN y
  right_inv p := by simp

@[simp]
lemma seqSplitEquiv_apply {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Y) :
    seqSplitEquiv hN y = (batchPrefix hN y, testOutcome hN y) := rfl

@[simp]
lemma seqSplitEquiv_symm_apply {N : ℕ} (hN : 1 ≤ N) (p : (Fin (N - 1) → Y) × Y) :
    (seqSplitEquiv hN).symm p = snocSeq hN p.1 p.2 := rfl

end Sequences

section ConditionalDivergence

variable {Y : Type*}

/-- Prefix marginal distribution $P(y^{N-1})$ of a sequence distribution
$P \in \mathrm{PMF}(Y^N)$. -/
@[expose] def prefixPMF {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y)) :
    PMF (Fin (N - 1) → Y) :=
  P.map (batchPrefix hN)

/-- Definitional unfolding of `prefixPMF`. -/
lemma prefixPMF_def {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y)) :
    prefixPMF hN P = P.map (batchPrefix hN) := rfl

lemma prefixPMF_apply_eq_sum [Fintype Y] {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    (u : Fin (N - 1) → Y) :
    prefixPMF hN P u = ∑ z : Y, P (snocSeq hN u z) := by
  classical
  rw [prefixPMF_def, PMF.map_apply]
  refine (tsum_eq_sum (s := Finset.univ.image (snocSeq hN u)) ?_).trans ?_
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    refine ite_eq_right fun hpre ↦ ?_
    exact False.elim (hy (testOutcome hN y)
      (by rw [hpre, snocSeq_batchPrefix_testOutcome]))
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp
    · intro z₁ _ z₂ _ h
      simpa using congrArg (testOutcome hN) h

lemma prefixPMF_ne_zero_of_ne_zero {N : ℕ} (hN : 1 ≤ N) {P : PMF (Fin N → Y)}
    {y : Fin N → Y} (hy : P y ≠ 0) :
    prefixPMF hN P (batchPrefix hN y) ≠ 0 := by
  classical
  rw [prefixPMF_def, PMF.map_apply]
  intro hsum
  have hzero := tsum_eq_zero_iff.mp hsum y
  rw [ite_eq_left rfl] at hzero
  exact hy hzero

/-- Conditional probability $P(y_N \mid y^{N-1}) = P(y^N) / P(y^{N-1})$ (defaulting to `0` off
the support of $P$). -/
@[expose] def condProb {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y)) (y : Fin N → Y) : ℝ :=
  (P y).toReal / (prefixPMF hN P (batchPrefix hN y)).toReal

/-- Definitional unfolding of `condProb`. -/
lemma condProb_def {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y)) (y : Fin N → Y) :
    condProb hN P y = (P y).toReal / (prefixPMF hN P (batchPrefix hN y)).toReal := rfl

lemma condProb_nonneg {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y)) (y : Fin N → Y) :
    0 ≤ condProb hN P y :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma condProb_pos_of_ne_zero {N : ℕ} (hN : 1 ≤ N) {P : PMF (Fin N → Y)}
    {y : Fin N → Y} (hy : P y ≠ 0) :
    0 < condProb hN P y := by
  refine div_pos (ENNReal.toReal_pos hy (PMF.apply_ne_top P y)) ?_
  have hpre := prefixPMF_ne_zero_of_ne_zero hN hy
  exact ENNReal.toReal_pos hpre (PMF.apply_ne_top _ _)

lemma sum_condProb_snocSeq [Fintype Y] {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    {u : Fin (N - 1) → Y} (hu : prefixPMF hN P u ≠ 0) :
    ∑ z : Y, condProb hN P (snocSeq hN u z) = 1 := by
  simp only [condProb_def, batchPrefix_snocSeq, ← Finset.sum_div]
  have hsum : ∑ z : Y, (P (snocSeq hN u z)).toReal = (prefixPMF hN P u).toReal := by
    rw [prefixPMF_apply_eq_sum, ENNReal.toReal_sum]
    intro z _
    exact PMF.apply_ne_top P _
  rw [hsum, div_self]
  exact (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _)).ne'

/-- Canonical conditional predictive kernel $P(y_N \mid y^{N-1})$ induced by a joint model
$P \in \mathrm{PMF}(Y^N)$, taking the uniform distribution on $Y$ on zero-probability prefixes. -/
@[expose] def modelCondKernel [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF (Fin N → Y)) (u : Fin (N - 1) → Y) : PMF Y :=
  if hu : prefixPMF hN P u = 0 then
    PMF.uniformFintype Y
  else
    PMF.ofFintype (fun z ↦ ENNReal.ofReal (condProb hN P (snocSeq hN u z))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ condProb_nonneg hN P _),
        sum_condProb_snocSeq hN P hu, ENNReal.ofReal_one])

/-- Definitional unfolding of `modelCondKernel`. -/
lemma modelCondKernel_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF (Fin N → Y)) (u : Fin (N - 1) → Y) :
    modelCondKernel hN P u =
      if hu : prefixPMF hN P u = 0 then
        PMF.uniformFintype Y
      else
        PMF.ofFintype (fun z ↦ ENNReal.ofReal (condProb hN P (snocSeq hN u z))) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ condProb_nonneg hN P _),
            sum_condProb_snocSeq hN P hu, ENNReal.ofReal_one]) := rfl

lemma toReal_modelCondKernel_of_prefix_ne_zero [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {P : PMF (Fin N → Y)} {u : Fin (N - 1) → Y} (hu : prefixPMF hN P u ≠ 0) (z : Y) :
    (modelCondKernel hN P u z).toReal = condProb hN P (snocSeq hN u z) := by
  rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hu h)), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (condProb_nonneg hN P _)]

lemma toReal_modelCondKernel_of_ne_zero [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {P : PMF (Fin N → Y)} {y : Fin N → Y} (hy : P y ≠ 0) :
    (modelCondKernel hN P (batchPrefix hN y) (testOutcome hN y)).toReal = condProb hN P y := by
  rw [toReal_modelCondKernel_of_prefix_ne_zero hN (prefixPMF_ne_zero_of_ne_zero hN hy),
    snocSeq_batchPrefix_testOutcome]

/-- Joint sequence distribution $P(y^{N-1}) Q(y_N \mid y^{N-1})$ obtained by pairing the prefix
marginal of $P$ with a conditional predictor $Q : Y^{N-1} \to \mathrm{PMF}\, Y$. -/
@[expose] def prefixBindKernel {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    (Q : (Fin (N - 1) → Y) → PMF Y) : PMF (Fin N → Y) :=
  (prefixPMF hN P).bind fun u ↦ (Q u).map (snocSeq hN u)

/-- Definitional unfolding of `prefixBindKernel`. -/
lemma prefixBindKernel_def {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    (Q : (Fin (N - 1) → Y) → PMF Y) :
    prefixBindKernel hN P Q = (prefixPMF hN P).bind fun u ↦ (Q u).map (snocSeq hN u) := rfl

lemma prefixBindKernel_apply {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    (Q : (Fin (N - 1) → Y) → PMF Y) (y : Fin N → Y) :
    prefixBindKernel hN P Q y =
      prefixPMF hN P (batchPrefix hN y) * Q (batchPrefix hN y) (testOutcome hN y) := by
  classical
  rw [prefixBindKernel_def, PMF.bind_apply]
  refine (tsum_eq_single (batchPrefix hN y) ?_).trans ?_
  · intro u hu
    have hzero : ((Q u).map (snocSeq hN u)) y = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun z ↦ ?_
      refine ite_eq_right fun hsnoc ↦ ?_
      exact False.elim (hu (by rw [hsnoc, batchPrefix_snocSeq]))
    simp [hzero]
  · congr 1
    rw [PMF.map_apply]
    refine (tsum_eq_single (testOutcome hN y) ?_).trans ?_
    · intro z hz
      refine ite_eq_right fun hsnoc ↦ ?_
      exact False.elim (hz (by rw [hsnoc, testOutcome_snocSeq]))
    · simp

lemma prefixBindKernel_modelCondKernel [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF (Fin N → Y)) :
    prefixBindKernel hN P (modelCondKernel hN P) = P := by
  ext y
  rw [prefixBindKernel_apply]
  by_cases hy : P y = 0
  · by_cases hu : prefixPMF hN P (batchPrefix hN y) = 0
    · simp [hy, hu]
    · rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hu h)),
        PMF.ofFintype_apply, condProb_def, snocSeq_batchPrefix_testOutcome, hy,
        ENNReal.toReal_zero, zero_div, ENNReal.ofReal_zero, mul_zero]
  · have hu := prefixPMF_ne_zero_of_ne_zero hN hy
    rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hu h)),
      PMF.ofFintype_apply, condProb_def, snocSeq_batchPrefix_testOutcome,
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _)),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.mul_div_cancel hu (PMF.apply_ne_top _ _)]

/-- Conditional KL divergence $D_{c,N}(P_\phi \| Q) = D(P_\phi(Y_N \mid Y^{N-1}) \| Q(Y_N \mid
Y^{N-1})) \in [0, \infty]$ (`arXiv:2405.07252v1`, eq. 4). -/
@[expose] def condKLDiv {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    (Q : (Fin (N - 1) → Y) → PMF Y) : ℝ≥0∞ :=
  @klDiv (Fin N → Y) ⊤ (@PMF.toMeasure (Fin N → Y) ⊤ P)
    (@PMF.toMeasure (Fin N → Y) ⊤ (prefixBindKernel hN P Q))

/-- Definitional unfolding of `condKLDiv`. -/
lemma condKLDiv_def {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    (Q : (Fin (N - 1) → Y) → PMF Y) :
    condKLDiv hN P Q =
      @klDiv (Fin N → Y) ⊤ (@PMF.toMeasure (Fin N → Y) ⊤ P)
        (@PMF.toMeasure (Fin N → Y) ⊤ (prefixBindKernel hN P Q)) := rfl

/-- Conditional KL divergence $D_{c,N}(P_\phi \| P_\theta)$ between two sequence models
(`arXiv:2405.07252v1`, eq. 4). -/
@[expose] def condKLDivModel [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ P_θ : PMF (Fin N → Y)) : ℝ≥0∞ :=
  condKLDiv hN P_φ (modelCondKernel hN P_θ)

/-- Definitional unfolding of `condKLDivModel`. -/
lemma condKLDivModel_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ P_θ : PMF (Fin N → Y)) :
    condKLDivModel hN P_φ P_θ = condKLDiv hN P_φ (modelCondKernel hN P_θ) := rfl

@[simp]
lemma condKLDivModel_self [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF (Fin N → Y)) :
    condKLDivModel hN P P = 0 := by
  let m : MeasurableSpace (Fin N → Y) := ⊤
  rw [condKLDivModel_def, condKLDiv_def, prefixBindKernel_modelCondKernel]
  exact @klDiv_self (Fin N → Y) m (@PMF.toMeasure (Fin N → Y) m P) _

lemma condKLDiv_eq_top_of_not_ac {N : ℕ} (hN : 1 ≤ N) {P : PMF (Fin N → Y)}
    {Q : (Fin (N - 1) → Y) → PMF Y} {y : Fin N → Y}
    (hP : P y ≠ 0) (hQ : Q (batchPrefix hN y) (testOutcome hN y) = 0) :
    condKLDiv hN P Q = ∞ := by
  let m : MeasurableSpace (Fin N → Y) := ⊤
  have hsing : @MeasurableSingletonClass (Fin N → Y) m := ⟨fun _ ↦ trivial⟩
  rw [condKLDiv_def]
  refine @klDiv_of_not_ac (Fin N → Y) m _ _ fun hac ↦ ?_
  have h0 : @PMF.toMeasure (Fin N → Y) m (prefixBindKernel hN P Q) {y} = 0 := by
    rw [@PMF.toMeasure_apply_singleton _ m _ y trivial, prefixBindKernel_apply, hQ, mul_zero]
  have hP0 := hac h0
  rw [@PMF.toMeasure_apply_singleton _ m _ y trivial] at hP0
  exact hP hP0

lemma sum_condProb_log_nonneg [Fintype Y] {N : ℕ} (hN : 1 ≤ N) (P : PMF (Fin N → Y))
    {Q : (Fin (N - 1) → Y) → PMF Y}
    (hsupp : ∀ y : Fin N → Y, P y ≠ 0 → Q (batchPrefix hN y) (testOutcome hN y) ≠ 0) :
    0 ≤ ∑ y : Fin N → Y, (P y).toReal * Real.log (condProb hN P y /
      (Q (batchPrefix hN y) (testOutcome hN y)).toReal) := by
  have hsplit : ∑ y : Fin N → Y, (P y).toReal * Real.log (condProb hN P y /
        (Q (batchPrefix hN y) (testOutcome hN y)).toReal) =
      ∑ u : Fin (N - 1) → Y, (prefixPMF hN P u).toReal *
        discreteKLDiv (fun z : Y ↦ condProb hN P (snocSeq hN u z))
          (fun z : Y ↦ (Q u z).toReal) := by
    rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [seqSplitEquiv_symm_apply, batchPrefix_snocSeq, testOutcome_snocSeq]
    by_cases hPu : prefixPMF hN P u = 0
    · have hPz : P (snocSeq hN u z) = 0 := by
        by_contra hne
        exact prefixPMF_ne_zero_of_ne_zero hN hne (by simpa using hPu)
      simp [hPu, hPz]
    · have hPu_ne : (prefixPMF hN P u).toReal ≠ 0 :=
        (ENNReal.toReal_pos hPu (PMF.apply_ne_top _ _)).ne'
      rw [condProb_def, batchPrefix_snocSeq, ← mul_assoc, mul_div_cancel₀ _ hPu_ne]
  rw [hsplit]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  by_cases hPu : prefixPMF hN P u = 0
  · simp [hPu]
  · refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg
      (fun z ↦ condProb_nonneg hN P _) (fun _ ↦ ENNReal.toReal_nonneg)
      (sum_condProb_snocSeq hN P hPu) (PMF.sum_toReal_eq_one (Q u)) fun z hQz ↦ ?_)
    by_cases hPz : P (snocSeq hN u z) = 0
    · simp [condProb_def, hPz]
    · exfalso
      have hQne := hsupp (snocSeq hN u z) hPz
      simp only [batchPrefix_snocSeq, testOutcome_snocSeq] at hQne
      refine hQne ?_
      by_contra hne
      exact ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩ hQz

lemma condKLDiv_eq_ofReal_sum [Fintype Y] {N : ℕ} (hN : 1 ≤ N) {P : PMF (Fin N → Y)}
    {Q : (Fin (N - 1) → Y) → PMF Y}
    (hsupp : ∀ y : Fin N → Y, P y ≠ 0 → Q (batchPrefix hN y) (testOutcome hN y) ≠ 0) :
    condKLDiv hN P Q = ENNReal.ofReal (∑ y : Fin N → Y,
      (P y).toReal * Real.log (condProb hN P y /
        (Q (batchPrefix hN y) (testOutcome hN y)).toReal)) := by
  let m : MeasurableSpace (Fin N → Y) := ⊤
  have hsing : @MeasurableSingletonClass (Fin N → Y) m := ⟨fun _ ↦ trivial⟩
  rw [condKLDiv_def]
  have hac : @Measure.AbsolutelyContinuous (Fin N → Y) m
      (@PMF.toMeasure (Fin N → Y) m P)
      (@PMF.toMeasure (Fin N → Y) m (prefixBindKernel hN P Q)) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [@PMF.toMeasure_apply _ m _ _ hs] at h0 ⊢
    rw [tsum_eq_zero_iff] at h0 ⊢
    intro y
    by_cases hys : y ∈ s
    · have hy0 := h0 y
      rw [Set.indicator_of_mem hys, prefixBindKernel_apply, mul_eq_zero] at hy0
      rw [Set.indicator_of_mem hys]
      by_contra hPy
      rcases hy0 with hpre | hQ
      · exact prefixPMF_ne_zero_of_ne_zero hN hPy hpre
      · exact hsupp y hPy hQ
    · simp [hys]
  have h_eq_univ : @PMF.toMeasure (Fin N → Y) m P Set.univ =
      @PMF.toMeasure (Fin N → Y) m (prefixBindKernel hN P Q) Set.univ := by
    simp
  have hint := by
    let _ : MeasurableSpace (Fin N → Y) := m
    have _ : MeasurableSingletonClass (Fin N → Y) := hsing
    exact (Integrable.of_finite :
      Integrable (llr P.toMeasure (prefixBindKernel hN P Q).toMeasure) P.toMeasure)
  have h_ne_top : @klDiv (Fin N → Y) m (@PMF.toMeasure (Fin N → Y) m P)
      (@PMF.toMeasure (Fin N → Y) m (prefixBindKernel hN P Q)) ≠ ∞ :=
    @klDiv_ne_top (Fin N → Y) m _ _ hac hint
  have hlog : ∀ y : Fin N → Y,
      (P y).toReal * Real.log ((P y).toReal / (prefixBindKernel hN P Q y).toReal) =
        (P y).toReal * Real.log (condProb hN P y /
          (Q (batchPrefix hN y) (testOutcome hN y)).toReal) := by
    intro y
    by_cases hPy : P y = 0
    · simp [hPy]
    · have hpre := prefixPMF_ne_zero_of_ne_zero hN hPy
      have hpre_ne : (prefixPMF hN P (batchPrefix hN y)).toReal ≠ 0 :=
        (ENNReal.toReal_pos hpre (PMF.apply_ne_top _ _)).ne'
      rw [prefixBindKernel_apply, ENNReal.toReal_mul, condProb_def,
        div_mul_eq_div_div_swap, div_right_comm]
  rw [← ENNReal.ofReal_toReal h_ne_top,
    @toReal_klDiv_of_measure_eq (Fin N → Y) m _ _ _ _ hac h_eq_univ]
  have h_sum_eq :
      (by
        let _ : MeasurableSpace (Fin N → Y) := m
        exact ∫ y, llr P.toMeasure (prefixBindKernel hN P Q).toMeasure y ∂P.toMeasure) =
      ∑ y : Fin N → Y, (P y).toReal * Real.log (condProb hN P y /
        (Q (batchPrefix hN y) (testOutcome hN y)).toReal) := by
    let _ : MeasurableSpace (Fin N → Y) := m
    have _ : MeasurableSingletonClass (Fin N → Y) := hsing
    rw [integral_fintype _]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hPy : P y = 0
      · rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton _ y trivial, hPy,
          ENNReal.toReal_zero, zero_mul, zero_mul]
      · have hQ_ne : (prefixBindKernel hN P Q).toMeasure {y} ≠ 0 := by
          rw [PMF.toMeasure_apply_singleton _ y trivial, prefixBindKernel_apply]
          exact mul_ne_zero (prefixPMF_ne_zero_of_ne_zero hN hPy) (hsupp y hPy)
        have hQ_top : (prefixBindKernel hN P Q).toMeasure {y} ≠ ∞ := measure_ne_top _ _
        rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton _ y trivial,
          llr_def]
        dsimp only
        rw [Measure.rnDeriv_eq_measure_singleton_div hQ_ne hQ_top,
          PMF.toMeasure_apply_singleton _ y trivial,
          PMF.toMeasure_apply_singleton _ y trivial, ENNReal.toReal_div, hlog]
    · exact Integrable.of_finite
  rw [h_sum_eq]

lemma condKLDiv_le_log_card_uniform [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF (Fin N → Y)) :
    condKLDiv hN P (fun _ ↦ PMF.uniformFintype Y) ≤
      ENNReal.ofReal (Real.log (Fintype.card Y)) := by
  have hsupp : ∀ y : Fin N → Y, P y ≠ 0 →
      (PMF.uniformFintype Y) (testOutcome hN y) ≠ 0 := by
    intro y _
    rw [PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [condKLDiv_eq_ofReal_sum hN hsupp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ y : Fin N → Y,
      (P y).toReal * Real.log (condProb hN P y /
        ((PMF.uniformFintype Y) (testOutcome hN y)).toReal) ≤
      (P y).toReal * Real.log (Fintype.card Y) := by
    intro y
    by_cases hPy : P y = 0
    · simp [hPy]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_inv_eq_mul]
      refine Real.log_le_log (mul_pos (condProb_pos_of_ne_zero hN hPy)
        (Nat.cast_pos.mpr Fintype.card_pos)) ?_
      have hle : condProb hN P y ≤ 1 := by
        rw [condProb_def]
        refine div_le_one_of_le₀ ?_ ENNReal.toReal_nonneg
        refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
        rw [prefixPMF_apply_eq_sum]
        calc P y = P (snocSeq hN (batchPrefix hN y) (testOutcome hN y)) := by
              rw [snocSeq_batchPrefix_testOutcome]
          _ ≤ ∑ z : Y, P (snocSeq hN (batchPrefix hN y) z) :=
              Finset.single_le_sum (f := fun z : Y ↦ P (snocSeq hN (batchPrefix hN y) z))
                (fun _ _ ↦ zero_le) (Finset.mem_univ _)
      nlinarith [show (0 : ℝ) < Fintype.card Y from Nat.cast_pos.mpr Fintype.card_pos]
  calc ∑ y : Fin N → Y, (P y).toReal * Real.log (condProb hN P y /
          ((PMF.uniformFintype Y) (testOutcome hN y)).toReal)
      ≤ ∑ y : Fin N → Y, (P y).toReal * Real.log (Fintype.card Y) :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = (∑ y : Fin N → Y, (P y).toReal) * Real.log (Fintype.card Y) := by
        rw [Finset.sum_mul]
    _ = Real.log (Fintype.card Y) := by
        rw [PMF.sum_toReal_eq_one, one_mul]

/-- Conditional KL divergence $D_{c,N}(P_\phi \| \Theta) = \inf_{P_\theta \in \Theta}
D_{c,N}(P_\phi \| P_\theta)$ between a distribution $P_\phi$ and a hypothesis set $\Theta$
(`arXiv:2405.07252v1`, eq. 5). -/
@[expose] def condSetDiv [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ : PMF (Fin N → Y)) (Θ : Set (PMF (Fin N → Y))) : ℝ≥0∞ :=
  ⨅ P_θ ∈ Θ, condKLDivModel hN P_φ P_θ

/-- Definitional unfolding of `condSetDiv`. -/
lemma condSetDiv_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ : PMF (Fin N → Y)) (Θ : Set (PMF (Fin N → Y))) :
    condSetDiv hN P_φ Θ = ⨅ P_θ ∈ Θ, condKLDivModel hN P_φ P_θ := rfl

lemma condSetDiv_eq_zero_of_mem [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {P : PMF (Fin N → Y)} {Θ : Set (PMF (Fin N → Y))} (hP : P ∈ Θ) :
    condSetDiv hN P Θ = 0 := by
  rw [condSetDiv_def, ← le_zero_iff]
  calc ⨅ P_θ ∈ Θ, condKLDivModel hN P P_θ
      ≤ condKLDivModel hN P P := iInf₂_le P hP
    _ = 0 := condKLDivModel_self hN P

lemma condSetDiv_le_of_mem [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ : PMF (Fin N → Y)) {P_θ : PMF (Fin N → Y)} {Θ : Set (PMF (Fin N → Y))}
    (hθ : P_θ ∈ Θ) :
    condSetDiv hN P_φ Θ ≤ condKLDivModel hN P_φ P_θ :=
  iInf₂_le P_θ hθ

end ConditionalDivergence

section RegretAndCapacity

variable {Y : Type*}

/-- Batch learning log-loss regret $R_N(P_\phi, P_\theta, Q) = D_{c,N}(P_\phi \| Q) -
D_{c,N}(P_\phi \| P_\theta)$ (`arXiv:2405.07252v1`, eqs. 1 & 10). -/
@[expose] def batchRegret [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ P_θ : PMF (Fin N → Y)) (Q : (Fin (N - 1) → Y) → PMF Y) : EReal :=
  (condKLDiv hN P_φ Q : EReal) - (condKLDivModel hN P_φ P_θ : EReal)

/-- Definitional unfolding of `batchRegret`. -/
lemma batchRegret_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ P_θ : PMF (Fin N → Y)) (Q : (Fin (N - 1) → Y) → PMF Y) :
    batchRegret hN P_φ P_θ Q =
      (condKLDiv hN P_φ Q : EReal) - (condKLDivModel hN P_φ P_θ : EReal) := rfl

lemma batchRegret_eq_coe_sum [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {P_φ P_θ : PMF (Fin N → Y)} {Q : (Fin (N - 1) → Y) → PMF Y}
    (hQ : ∀ y : Fin N → Y, P_φ y ≠ 0 → Q (batchPrefix hN y) (testOutcome hN y) ≠ 0)
    (hθ : ∀ y : Fin N → Y, P_φ y ≠ 0 →
      modelCondKernel hN P_θ (batchPrefix hN y) (testOutcome hN y) ≠ 0) :
    batchRegret hN P_φ P_θ Q =
      ((∑ y : Fin N → Y, (P_φ y).toReal *
        Real.log ((modelCondKernel hN P_θ (batchPrefix hN y) (testOutcome hN y)).toReal /
          (Q (batchPrefix hN y) (testOutcome hN y)).toReal) : ℝ) : EReal) := by
  have hQ_ne : condKLDiv hN P_φ Q ≠ ∞ := by
    rw [condKLDiv_eq_ofReal_sum hN hQ]
    exact ENNReal.ofReal_ne_top
  have hθ_ne : condKLDivModel hN P_φ P_θ ≠ ∞ := by
    rw [condKLDivModel_def, condKLDiv_eq_ofReal_sum hN hθ]
    exact ENNReal.ofReal_ne_top
  rw [batchRegret_def, ← EReal.coe_ennreal_toReal hQ_ne, ← EReal.coe_ennreal_toReal hθ_ne,
    ← EReal.coe_sub]
  congr 1
  have hQ_real : (condKLDiv hN P_φ Q).toReal =
      ∑ y : Fin N → Y, (P_φ y).toReal * Real.log (condProb hN P_φ y /
        (Q (batchPrefix hN y) (testOutcome hN y)).toReal) := by
    rw [condKLDiv_eq_ofReal_sum hN hQ, ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P_φ hQ)]
  have hθ_real : (condKLDivModel hN P_φ P_θ).toReal =
      ∑ y : Fin N → Y, (P_φ y).toReal * Real.log (condProb hN P_φ y /
        (modelCondKernel hN P_θ (batchPrefix hN y) (testOutcome hN y)).toReal) := by
    rw [condKLDivModel_def, condKLDiv_eq_ofReal_sum hN hθ,
      ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P_φ hθ)]
  rw [hQ_real, hθ_real, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hPy : P_φ y = 0
  · simp [hPy]
  · have hcp := condProb_pos_of_ne_zero hN hPy
    have hQp := ENNReal.toReal_pos (hQ y hPy) (PMF.apply_ne_top _ _)
    have hθp := ENNReal.toReal_pos (hθ y hPy) (PMF.apply_ne_top _ _)
    rw [← mul_sub, Real.log_div hcp.ne' hQp.ne', Real.log_div hcp.ne' hθp.ne',
      Real.log_div hθp.ne' hQp.ne']
    ring

/-- Min-max regret $R^*_N(\Theta, \Phi) = \inf_Q \sup_{P_\phi \in \Phi} \sup_{P_\theta \in \Theta}
R_N(P_\phi, P_\theta, Q)$ (`arXiv:2405.07252v1`, eq. 2). -/
@[expose] def minimaxBatchRegret [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) : EReal :=
  ⨅ Q : (Fin (N - 1) → Y) → PMF Y,
    ⨆ P_φ ∈ Φ, ⨆ P_θ ∈ Θ, batchRegret hN P_φ P_θ Q

/-- Definitional unfolding of `minimaxBatchRegret`. -/
lemma minimaxBatchRegret_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) :
    minimaxBatchRegret hN Θ Φ =
      ⨅ Q : (Fin (N - 1) → Y) → PMF Y,
        ⨆ P_φ ∈ Φ, ⨆ P_θ ∈ Θ, batchRegret hN P_φ P_θ Q := rfl

/-- Predicate stating that `p` is a finitely supported prior probability distribution concentrated
on `Φ`. -/
@[expose] def IsFinPriorOn {α : Type*} (Φ : Set α) (p : PMF α) : Prop :=
  p.support.Finite ∧ (p.support : Set α) ⊆ Φ

/-- Definitional unfolding of `IsFinPriorOn`. -/
lemma isFinPriorOn_def {α : Type*} (Φ : Set α) (p : PMF α) :
    IsFinPriorOn Φ p = (p.support.Finite ∧ (p.support : Set α) ⊆ Φ) := rfl

lemma isFinPriorOn_pure {α : Type*} {Φ : Set α} {a : α} (ha : a ∈ Φ) :
    IsFinPriorOn Φ (PMF.pure a) := by
  refine ⟨?_, ?_⟩
  · rw [PMF.support_pure]
    exact Set.finite_singleton a
  · rw [PMF.support_pure]
    exact Set.singleton_subset_iff.mpr ha

lemma isFinPriorOn_mix {α : Type*} {Φ : Set α} {a b : ℝ≥0} (hab : a + b = 1)
    {p₁ p₀ : PMF α} (h₁ : IsFinPriorOn Φ p₁) (h₀ : IsFinPriorOn Φ p₀) :
    IsFinPriorOn Φ (p₁.mix hab p₀) := by
  refine ⟨?_, ?_⟩
  · refine (h₁.1.union h₀.1).subset fun x hx ↦ ?_
    rw [PMF.mem_support_iff, PMF.mix_apply] at hx
    by_cases h1x : p₁ x = 0
    · right
      rw [PMF.mem_support_iff]
      intro h0x
      simp [h1x, h0x] at hx
    · left
      exact (PMF.mem_support_iff _ _).mpr h1x
  · intro x hx
    rw [PMF.mem_support_iff, PMF.mix_apply] at hx
    by_cases h1x : p₁ x = 0
    · apply h₀.2
      rw [PMF.mem_support_iff]
      intro h0x
      simp [h1x, h0x] at hx
    · exact h₁.2 ((PMF.mem_support_iff _ _).mpr h1x)

/-- Prior expectation $E_{\pi}[f(\phi)] = \sum_\phi \pi(\phi) f(\phi) \in [0, \infty]$
(`arXiv:2405.07252v1`, eq. 6). -/
@[expose] def priorExpectation {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a : α, p a * f a

/-- Definitional unfolding of `priorExpectation`. -/
lemma priorExpectation_def {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) :
    priorExpectation p f = ∑' a : α, p a * f a := rfl

lemma priorExpectation_eq_sum {α : Type*} (p : PMF α) (hfin : p.support.Finite)
    (f : α → ℝ≥0∞) :
    priorExpectation p f = ∑ a ∈ hfin.toFinset, p a * f a := by
  rw [priorExpectation_def]
  refine tsum_eq_sum fun a ha ↦ ?_
  have hzero : p a = 0 := by
    by_contra hne
    exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
  simp [hzero]

@[simp]
lemma priorExpectation_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    priorExpectation (PMF.pure a) f = f a := by
  rw [priorExpectation_def, tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

/-- Real-valued prior expectation $E_{\pi}[f(\phi)] = \sum_\phi \pi(\phi) f(\phi)$ for finitely
supported priors. -/
@[expose] def priorExpectationReal {α : Type*} (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑' a : α, (p a).toReal * f a

/-- Definitional unfolding of `priorExpectationReal`. -/
lemma priorExpectationReal_def {α : Type*} (p : PMF α) (f : α → ℝ) :
    priorExpectationReal p f = ∑' a : α, (p a).toReal * f a := rfl

lemma priorExpectationReal_eq_sum {α : Type*} (p : PMF α) (hfin : p.support.Finite)
    (f : α → ℝ) :
    priorExpectationReal p f = ∑ a ∈ hfin.toFinset, (p a).toReal * f a := by
  rw [priorExpectationReal_def]
  refine tsum_eq_sum fun a ha ↦ ?_
  have hzero : p a = 0 := by
    by_contra hne
    exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
  simp [hzero]

/-- Joint distribution $P(\Phi = P_\phi, Y^N = y^N) = \pi(P_\phi) P_\phi(y^N)$ induced by a prior
`p` on sequence models (`arXiv:2405.07252v1`, Section II-B). -/
@[expose] def priorJointPMF {N : ℕ} (p : PMF (PMF (Fin N → Y))) :
    PMF ((PMF (Fin N → Y)) × (Fin N → Y)) :=
  p.bind fun P ↦ P.map fun y ↦ (P, y)

/-- Definitional unfolding of `priorJointPMF`. -/
lemma priorJointPMF_def {N : ℕ} (p : PMF (PMF (Fin N → Y))) :
    priorJointPMF p = p.bind fun P ↦ P.map fun y ↦ (P, y) := rfl

@[simp]
lemma priorJointPMF_apply {N : ℕ} (p : PMF (PMF (Fin N → Y)))
    (P : PMF (Fin N → Y)) (y : Fin N → Y) :
    priorJointPMF p (P, y) = p P * P y := by
  classical
  rw [priorJointPMF_def, PMF.bind_apply]
  refine (tsum_eq_single P ?_).trans ?_
  · intro P' hP'
    have hzero : (P'.map fun y' ↦ (P', y')) (P, y) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun y' ↦ ?_
      refine ite_eq_right fun hpair ↦ ?_
      exact False.elim (hP' (congrArg Prod.fst hpair).symm)
    simp [hzero]
  · congr 1
    rw [PMF.map_apply]
    refine (tsum_eq_single y ?_).trans ?_
    · intro y' hy'
      refine ite_eq_right fun hpair ↦ ?_
      exact False.elim (hy' (congrArg Prod.snd hpair).symm)
    · simp

/-- Mixture marginal distribution $Q_\pi(y^N) = \sum_\phi \pi(\phi) P_\phi(y^N)$
(`arXiv:2405.07252v1`, eq. 22). -/
@[expose] def mixtureJointPMF {N : ℕ} (p : PMF (PMF (Fin N → Y))) : PMF (Fin N → Y) :=
  (priorJointPMF p).map Prod.snd

/-- Definitional unfolding of `mixtureJointPMF`. -/
lemma mixtureJointPMF_def {N : ℕ} (p : PMF (PMF (Fin N → Y))) :
    mixtureJointPMF p = (priorJointPMF p).map Prod.snd := rfl

lemma mixtureJointPMF_apply_eq_sum {N : ℕ} (p : PMF (PMF (Fin N → Y)))
    (hfin : p.support.Finite) (y : Fin N → Y) :
    mixtureJointPMF p y = ∑ P ∈ hfin.toFinset, p P * P y := by
  classical
  rw [mixtureJointPMF_def, PMF.map_apply]
  refine (tsum_eq_sum (s := hfin.toFinset.image fun P ↦ (P, y)) ?_).trans ?_
  · intro q hq
    simp only [Finset.mem_image, not_exists, not_and] at hq
    by_cases hy : y = q.2
    · rw [ite_eq_left hy, priorJointPMF_apply]
      have hP0 : p q.1 = 0 := by
        by_contra hne
        exact hq q.1 (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
          (Prod.ext rfl hy)
      simp [hP0]
    · exact ite_eq_right fun h ↦ False.elim (hy h)
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun P _ ↦ ?_
      simp
    · intro P₁ _ P₂ _ h
      exact congrArg Prod.fst h

/-- Bayesian mixture universal predictor $Q_\pi(y_N \mid y^{N-1}) =
\frac{\sum_\phi \pi(\phi) P_\phi(y^N)}{\sum_\phi \pi(\phi) P_\phi(y^{N-1})}$
(`arXiv:2405.07252v1`, Theorem 1 & eq. 21). -/
@[expose] def mixturePredictor [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) :
    (Fin (N - 1) → Y) → PMF Y :=
  modelCondKernel hN (mixtureJointPMF p)

/-- Definitional unfolding of `mixturePredictor`. -/
lemma mixturePredictor_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) :
    mixturePredictor hN p = modelCondKernel hN (mixtureJointPMF p) := rfl

lemma toReal_mixturePredictor_apply [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) (hfin : p.support.Finite) {u : Fin (N - 1) → Y}
    (hu : ∑ P ∈ hfin.toFinset, p P * prefixPMF hN P u ≠ 0) (z : Y) :
    (mixturePredictor hN p u z).toReal =
      (∑ P ∈ hfin.toFinset, (p P).toReal * (P (snocSeq hN u z)).toReal) /
        (∑ P ∈ hfin.toFinset, (p P).toReal * (prefixPMF hN P u).toReal) := by
  have hpre : prefixPMF hN (mixtureJointPMF p) u =
      ∑ P ∈ hfin.toFinset, p P * prefixPMF hN P u := by
    rw [prefixPMF_apply_eq_sum]
    simp_rw [mixtureJointPMF_apply_eq_sum p hfin, prefixPMF_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have hpre_ne : prefixPMF hN (mixtureJointPMF p) u ≠ 0 := by
    rwa [hpre]
  rw [mixturePredictor_def, toReal_modelCondKernel_of_prefix_ne_zero hN hpre_ne,
    condProb_def, batchPrefix_snocSeq, mixtureJointPMF_apply_eq_sum p hfin, hpre,
    ENNReal.toReal_sum, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro P _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro P _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma priorExpectation_mix {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₀ : PMF α)
    (f : α → ℝ≥0∞) :
    priorExpectation (p₁.mix hab p₀) f =
      (a : ℝ≥0∞) * priorExpectation p₁ f + (b : ℝ≥0∞) * priorExpectation p₀ f := by
  simp only [priorExpectation_def, PMF.mix_apply, add_mul, mul_assoc]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

lemma mixtureJointPMF_mix {N : ℕ} {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ p₀ : PMF (PMF (Fin N → Y))) :
    mixtureJointPMF (p₁.mix hab p₀) = (mixtureJointPMF p₁).mix hab (mixtureJointPMF p₀) := by
  classical
  ext y
  simp only [mixtureJointPMF_def, PMF.map_apply, PMF.mix_apply]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun ⟨P, y'⟩ ↦ ?_
  dsimp only
  split_ifs with hy
  · simp only [priorJointPMF_apply, PMF.mix_apply]
    ring
  · simp only [mul_zero, add_zero]

/-- Restriction of a finitely supported prior `p` to its finite support subtype `hp.toFinset`. -/
@[expose] def priorSupportPMF {α : Type*} (p : PMF α) (hp : p.support.Finite) :
    PMF hp.toFinset := by
  classical
  exact PMF.ofFintype (fun s : hp.toFinset ↦ p s.1) (by
    have hsum : ∑ s : hp.toFinset, p s.1 = ∑ P ∈ hp.toFinset, p P :=
      Finset.sum_coe_sort hp.toFinset (fun P ↦ p P)
    rw [hsum]
    refine (tsum_eq_sum (s := hp.toFinset) fun P hP ↦ ?_).symm.trans p.tsum_coe
    by_contra hne
    exact hP (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne)))

@[simp]
lemma priorSupportPMF_apply {α : Type*} (p : PMF α) (hp : p.support.Finite) (s : hp.toFinset) :
    priorSupportPMF p hp s = p s.1 := by
  classical
  simp [priorSupportPMF]

/-- Joint `PMF` on `hp.toFinset × (Fin N → Y)` induced by a finitely supported prior `p`. -/
@[expose] def priorSupportJointPMF {N : ℕ} (p : PMF (PMF (Fin N → Y)))
    (hp : p.support.Finite) : PMF (hp.toFinset × (Fin N → Y)) :=
  (priorSupportPMF p hp).bind fun s ↦ s.1.map fun y ↦ (s, y)

/-- Definitional unfolding of `priorSupportJointPMF`. -/
lemma priorSupportJointPMF_def {N : ℕ} (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite) :
    priorSupportJointPMF p hp = (priorSupportPMF p hp).bind fun s ↦ s.1.map fun y ↦ (s, y) :=
  rfl

@[simp]
lemma priorSupportJointPMF_apply {N : ℕ} (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite)
    (s : hp.toFinset) (y : Fin N → Y) :
    priorSupportJointPMF p hp (s, y) = p s.1 * s.1 y := by
  classical
  rw [priorSupportJointPMF_def, PMF.bind_apply]
  refine (tsum_eq_single s fun s' hs' ↦ ?_).trans ?_
  · have hzero : (s'.1.map fun y' ↦ (s', y')) (s, y) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun y' ↦ ?_
      exact ite_eq_right fun hpair ↦ False.elim (hs' (congrArg Prod.fst hpair).symm)
    simp [hzero]
  · rw [priorSupportPMF_apply, PMF.map_apply]
    congr 1
    refine (tsum_eq_single y fun y' hy' ↦ ?_).trans ?_
    · exact ite_eq_right fun hpair ↦ False.elim (hy' (congrArg Prod.snd hpair).symm)
    · simp

/-- Conditional mutual information $I_\pi(Y_N; \Phi \mid Y^{N-1})$ under a finitely supported
prior `p` (`arXiv:2405.07252v1`, eqs. 3 & 23), defined via `InformationTheory.condMutualInfoRV`. -/
def priorCondMutualInfo [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) : ℝ≥0∞ := by
  classical
  by_cases hfin : p.support.Finite
  · have hS_ne : Nonempty hfin.toFinset := by
      obtain ⟨P, hP⟩ := p.support_nonempty
      exact ⟨⟨P, hfin.mem_toFinset.mpr hP⟩⟩
    let _ : MeasurableSpace hfin.toFinset := ⊤
    let _ : MeasurableSpace (Fin N → Y) := ⊤
    let _ : MeasurableSpace (Fin (N - 1) → Y) := ⊤
    let _ : MeasurableSpace Y := ⊤
    exact condMutualInfoRV (fun ω : hfin.toFinset × (Fin N → Y) ↦ testOutcome hN ω.2) Prod.fst
      (fun ω : hfin.toFinset × (Fin N → Y) ↦ batchPrefix hN ω.2)
      (priorSupportJointPMF p hfin).toMeasure
  · exact 0

/-- Public representation of `priorCondMutualInfo` for a finitely supported prior `p`. -/
lemma priorCondMutualInfo_of_finite [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite) :
    let _ : MeasurableSpace hp.toFinset := ⊤
    let _ : MeasurableSpace (Fin N → Y) := ⊤
    let _ : MeasurableSpace (Fin (N - 1) → Y) := ⊤
    let _ : MeasurableSpace Y := ⊤
    have _ : Nonempty hp.toFinset := by
      obtain ⟨P, hP⟩ := p.support_nonempty
      exact ⟨⟨P, hp.mem_toFinset.mpr hP⟩⟩
    priorCondMutualInfo hN p =
      condMutualInfoRV (fun ω : hp.toFinset × (Fin N → Y) ↦ testOutcome hN ω.2) Prod.fst
        (fun ω : hp.toFinset × (Fin N → Y) ↦ batchPrefix hN ω.2)
        (priorSupportJointPMF p hp).toMeasure := by
  classical
  dsimp only
  rw [priorCondMutualInfo, dite_eq_left hp]

/-- Conditional capacity $C_{c,N}(\Phi) = \sup_{\pi} I_\pi(Y_N; \Phi \mid Y^{N-1})$ of a model
family $\Phi$ (`arXiv:2405.07252v1`, eq. 3). -/
@[expose] def condCapacity [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Φ : Set (PMF (Fin N → Y))) : ℝ≥0∞ :=
  ⨆ (p : PMF (PMF (Fin N → Y))) (_ : IsFinPriorOn Φ p), priorCondMutualInfo hN p

/-- Definitional unfolding of `condCapacity`. -/
lemma condCapacity_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Φ : Set (PMF (Fin N → Y))) :
    condCapacity hN Φ =
      ⨆ (p : PMF (PMF (Fin N → Y))) (_ : IsFinPriorOn Φ p), priorCondMutualInfo hN p := rfl

lemma condCapacity_mono [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hsub : Θ ⊆ Φ) :
    condCapacity hN Θ ≤ condCapacity hN Φ := by
  refine iSup₂_le fun p hp ↦ ?_
  exact le_iSup₂_of_le p ⟨hp.1, hp.2.trans hsub⟩ le_rfl

/-- Regret objective $J(\pi) = I_\pi(Y_N; \Phi \mid Y^{N-1}) - E_\pi[D_{c,N}(P_\phi \| \Theta)]$
(`arXiv:2405.07252v1`, eq. 13 & Section III-B). -/
@[expose] def regretObjective [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (p : PMF (PMF (Fin N → Y))) : EReal :=
  (priorCondMutualInfo hN p : EReal) -
    (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal)

/-- Definitional unfolding of `regretObjective`. -/
lemma regretObjective_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (p : PMF (PMF (Fin N → Y))) :
    regretObjective hN Θ p =
      (priorCondMutualInfo hN p : EReal) -
        (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) := rfl

end RegretAndCapacity

end Papers.arxiv_2405_07252
