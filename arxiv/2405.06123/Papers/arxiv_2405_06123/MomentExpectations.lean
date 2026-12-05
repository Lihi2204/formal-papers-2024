module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Papers.arxiv_2405_06123.GeneratingFunction
public import Papers.arxiv_2405_06123.MixedPGF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial Expectation Series and Forward Generator ODE (`arXiv:2405.06123v1`, Section 4)

This module bridges Lebesgue-integral moments and factorial-moment PGF series to the
Kolmogorov forward generator ODE `hasDerivWithinAt_expectation_poly` on `[0, ∞)` under
standard Lean axioms.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 4 (`\label{Section4}`):
  series identities for `meanX`, `meanY`, `secondMomentX`, `secondMomentY`, `mixedMoment`,
  `pgfMixedSeries` evaluation at `(1, 1)`, and termwise differentiation
  `hasDerivWithinAt_expectation_poly`.

## Formalization notes

None.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123

/-! ### Expectation Series and Forward Generator Differentiation -/
section MomentsAndCovariance

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma expectation_eq_tsum_of_poly {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) (f : ℕ × ℕ → ℝ) (d : ℕ) (C : ℝ) (_hC : 0 ≤ C)
    (hbd : ∀ p : ℕ × ℕ, |f p| ≤ C * ((p.1 + p.2 : ℕ) : ℝ) ^ d) :
    Integrable (fun ω ↦ f (X t ω, Y t ω)) P ∧
      ∫ ω, f (X t ω, Y t ω) ∂P = ∑' p : ℕ × ℕ, f p * stateProb P X Y t p.1 p.2 := by
  have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  obtain ⟨_, _, hmom⟩ := uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j d ht
  obtain ⟨hsum_d, _⟩ := hmom t ⟨ht, le_rfl⟩
  have hsum_f : Summable (fun p : ℕ × ℕ ↦ |f p| * stateProb P X Y t p.1 p.2) := by
    refine Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (abs_nonneg _) (stateProb_nonneg P X Y t p.1 p.2))
      (fun p ↦ ?_) (hsum_d.mul_left C)
    have hsp := stateProb_nonneg P X Y t p.1 p.2
    calc |f p| * stateProb P X Y t p.1 p.2
        ≤ (C * ((p.1 + p.2 : ℕ) : ℝ) ^ d) * stateProb P X Y t p.1 p.2 :=
          mul_le_mul_of_nonneg_right (hbd p) hsp
      _ = C * (((p.1 + p.2 : ℕ) : ℝ) ^ d * stateProb P X Y t p.1 p.2) := by ring
  obtain ⟨hint, hhas⟩ := hasSum_integral_stateProb P X Y hX hY f hsum_f
  exact ⟨hint, hhas.tsum_eq.symm⟩

theorem meanX_eq_tsum (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = ∑' p : ℕ × ℕ, (p.1 : ℝ) * stateProb P X Y t p.1 p.2 := by
  rw [meanX_def]
  exact (expectation_eq_tsum_of_poly (X := X) (Y := Y) hlam hmu hlam_nn hmu_nn j ht
    (fun p ↦ (p.1 : ℝ)) 1 1 zero_le_one fun p ↦ by
      rw [Nat.abs_cast, pow_one, one_mul]; exact_mod_cast Nat.le_add_right p.1 p.2).2

theorem meanY_eq_tsum (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = ∑' p : ℕ × ℕ, (p.2 : ℝ) * stateProb P X Y t p.1 p.2 := by
  rw [meanY_def]
  exact (expectation_eq_tsum_of_poly (X := X) (Y := Y) hlam hmu hlam_nn hmu_nn j ht
    (fun p ↦ (p.2 : ℝ)) 1 1 zero_le_one fun p ↦ by
      rw [Nat.abs_cast, pow_one, one_mul]; exact_mod_cast Nat.le_add_left p.2 p.1).2

theorem secondMomentX_eq_tsum (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    secondMomentX P X t = ∑' p : ℕ × ℕ, (p.1 : ℝ) ^ 2 * stateProb P X Y t p.1 p.2 := by
  rw [secondMomentX_def]
  exact (expectation_eq_tsum_of_poly (X := X) (Y := Y) hlam hmu hlam_nn hmu_nn j ht
    (fun p ↦ (p.1 : ℝ) ^ 2) 2 1 zero_le_one fun p ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right p.1 p.2) 2).2

theorem secondMomentY_eq_tsum (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    secondMomentY P Y t = ∑' p : ℕ × ℕ, (p.2 : ℝ) ^ 2 * stateProb P X Y t p.1 p.2 := by
  rw [secondMomentY_def]
  exact (expectation_eq_tsum_of_poly (X := X) (Y := Y) hlam hmu hlam_nn hmu_nn j ht
    (fun p ↦ (p.2 : ℝ) ^ 2) 2 1 zero_le_one fun p ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_left p.2 p.1) 2).2

theorem mixedMoment_eq_tsum (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    mixedMoment P X Y t = ∑' p : ℕ × ℕ, (p.1 : ℝ) * (p.2 : ℝ) * stateProb P X Y t p.1 p.2 := by
  rw [mixedMoment_def]
  exact (expectation_eq_tsum_of_poly (X := X) (Y := Y) hlam hmu hlam_nn hmu_nn j ht
    (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ)) 2 1 zero_le_one fun p ↦ by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), one_mul, sq]
      exact mul_le_mul (by exact_mod_cast Nat.le_add_right p.1 p.2)
        (by exact_mod_cast Nat.le_add_left p.2 p.1) (Nat.cast_nonneg _) (by positivity)).2

theorem pgfMixedSeries_one_zero_one_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    pgfMixedSeries P X Y 1 0 1 1 t = meanX P X t := by
  rw [pgfMixedSeries_def, meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]
  refine tsum_congr fun p ↦ ?_
  simp [mul_comm]

theorem pgfMixedSeries_zero_one_one_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    pgfMixedSeries P X Y 0 1 1 1 t = meanY P Y t := by
  rw [pgfMixedSeries_def, meanY_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]
  refine tsum_congr fun p ↦ ?_
  simp [mul_comm]

theorem pgfMixedSeries_one_one_one_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    pgfMixedSeries P X Y 1 1 1 1 t = mixedMoment P X Y t := by
  rw [pgfMixedSeries_def, mixedMoment_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]
  refine tsum_congr fun p ↦ ?_
  simp only [Nat.descFactorial_one, one_pow, mul_one]
  ring

theorem pgfMixedSeries_two_zero_one_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    pgfMixedSeries P X Y 2 0 1 1 t = secondMomentX P X t - meanX P X t := by
  rw [pgfMixedSeries_def, secondMomentX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht,
    meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]
  have hs2 : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * stateProb P X Y t p.1 p.2) := by
    have h := (uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j 2 ht).choose_spec.2
      t ⟨ht, le_rfl⟩
    refine Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (sq_nonneg _) (stateProb_nonneg P X Y t _ _))
      (fun p ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right p.1 p.2) 2)
        (stateProb_nonneg P X Y t _ _)) h.1
  have hs1 : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * stateProb P X Y t p.1 p.2) := by
    have h := (uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j 1 ht).choose_spec.2
      t ⟨ht, le_rfl⟩
    refine Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (stateProb_nonneg P X Y t _ _))
      (fun p ↦ mul_le_mul_of_nonneg_right
        (by rw [pow_one]; exact_mod_cast Nat.le_add_right p.1 p.2)
        (stateProb_nonneg P X Y t _ _)) h.1
  rw [← hs2.tsum_sub hs1]
  refine tsum_congr fun p ↦ ?_
  have hdesc : p.1.descFactorial 2 = p.1 * (p.1 - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm]
  have hcast : ((p.1.descFactorial 2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.1 : ℝ) - (p.1 : ℝ) := by
    rw [hdesc]
    rcases p.1 with _ | n
    · simp
    · simp; ring
  simp only [Nat.descFactorial_zero, Nat.cast_one, one_pow, mul_one, hcast]
  ring

private noncomputable def kBirth {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (lam : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * stateProb P X Y t (n - 1) k else 0

private noncomputable def kInact {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (mu : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu t * stateProb P X Y t (n + 1) (k - 1) else 0

private noncomputable def kDiag {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (lam mu : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ) * (lam t + mu t) * stateProb P X Y t n k

private noncomputable def kRHS {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (lam mu : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  kBirth X Y lam (P := P) t n k + kInact X Y mu (P := P) t n k -
    kDiag X Y lam mu (P := P) t n k

/-- Generator ODE for polynomial expectations `∑' p, W p * p_{p.1, p.2}(t)`. -/
theorem hasDerivWithinAt_expectation_poly {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (W : ℕ × ℕ → ℝ) (d : ℕ) (CW : ℝ) (hCW : 0 ≤ CW)
    (hW : ∀ p : ℕ × ℕ, |W p| ≤ CW * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∑' p : ℕ × ℕ, W p * stateProb P X Y s p.1 p.2)
      (∑' q : ℕ × ℕ, (q.1 : ℝ) *
        (lam t * (W (q.1 + 1, q.2) - W q) + mu t * (W (q.1 - 1, q.2 + 1) - W q)) *
        stateProb P X Y t q.1 q.2)
      (Set.Ici 0) t := by
  let T : ℝ := t + 1
  have hT : 0 ≤ T := by linarith
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨tL, _, htL⟩ := isCompact_Icc.exists_isMaxOn hne (hlam.mono Set.Icc_subset_Ici_self)
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn hne (hmu.mono Set.Icc_subset_Ici_self)
  let B : ℝ := max (lam tL) 0 + max (mu tM) 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  obtain ⟨M, hM, hdom⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j (d + 1) hT
  let K : ℝ := 2 ^ (d + 4) * B * CW * M
  have hK : 0 ≤ K := by positivity
  have hterm_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ p : ℕ × ℕ,
      |W p * kBirth X Y lam (P := P) s p.1 p.2| ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ∧
      |W p * kInact X Y mu (P := P) s p.1 p.2| ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ∧
      |W p * kDiag X Y lam mu (P := P) s p.1 p.2| ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    intro s hs p
    have hlam_s : lam s ≤ B :=
      (htL hs).trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right (le_max_right _ _)))
    have hmu_s : mu s ≤ B :=
      (htM hs).trans (le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_max_right _ _)))
    have hlam_p : 0 ≤ lam s := hlam_nn s hs.1
    have hmu_p : 0 ≤ mu s := hmu_nn s hs.1
    have hWp : |W p| ≤ CW * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d := hW p
    refine ⟨?_, ?_, ?_⟩
    · simp only [kBirth]
      split_ifs with hn
      · have hdom' := hdom s hs (p.1 - 1, p.2)
        have hsub_eq : p.1 - 1 + p.2 + 1 = p.1 + p.2 := by omega
        have hinv : (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
            8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
          rw [hsub_eq]
          have hpos1 : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) ^ 3 :=
            pow_pos (by exact_mod_cast (by omega : 0 < p.1 + p.2)) 3
          have h2 : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((p.1 + p.2 : ℕ) : ℝ) ^ 3 := by
            calc ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3
                ≤ (2 * ((p.1 + p.2 : ℕ) : ℝ)) ^ 3 := by
                  gcongr; exact_mod_cast (by omega : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2))
              _ = 8 * ((p.1 + p.2 : ℕ) : ℝ) ^ 3 := by ring
          calc (((p.1 + p.2 : ℕ) : ℝ) ^ 3)⁻¹
              = 8 * (8 * ((p.1 + p.2 : ℕ) : ℝ) ^ 3)⁻¹ := by ring
            _ ≤ 8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (by norm_num)
        have hsp := stateProb_nonneg P X Y s (p.1 - 1) p.2
        have hinc : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 2 * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : p.1 + p.2 + 1 ≤ 2 * (p.1 - 1 + p.2 + 1))
        have hpow_le : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * ((p.1 - 1 : ℕ) : ℝ) ≤
            2 ^ d * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 1) := by
          have h1 : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d ≤
              2 ^ d * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ d := by
            calc ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d
                ≤ (2 * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hinc d
              _ = 2 ^ d * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ d := by rw [mul_pow]
          have h2 : ((p.1 - 1 : ℕ) : ℝ) ≤ ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : p.1 - 1 ≤ p.1 - 1 + p.2 + 1)
          rw [pow_succ]
          calc ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * ((p.1 - 1 : ℕ) : ℝ)
              ≤ (2 ^ d * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ d) *
                  ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) :=
                mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = 2 ^ d * (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ d *
                  ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ)) := by ring
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hlam_p,
          abs_of_nonneg hsp]
        calc |W p| * (((p.1 - 1 : ℕ) : ℝ) * lam s * stateProb P X Y s (p.1 - 1) p.2)
            ≤ (CW * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d) *
                (((p.1 - 1 : ℕ) : ℝ) * lam s * stateProb P X Y s (p.1 - 1) p.2) :=
              mul_le_mul_of_nonneg_right hWp (by positivity)
          _ = CW * lam s * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * ((p.1 - 1 : ℕ) : ℝ)) *
                stateProb P X Y s (p.1 - 1) p.2 := by ring
          _ ≤ CW * B * (2 ^ d * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 1)) *
                stateProb P X Y s (p.1 - 1) p.2 := by
              gcongr
          _ = 2 ^ d * B * CW *
                (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 1) * stateProb P X Y s (p.1 - 1) p.2) := by
              ring
          _ ≤ 2 ^ d * B * CW * (M * (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by gcongr
          _ ≤ 2 ^ d * B * CW * (M * (8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹)) := by gcongr
          _ ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
              have hle2 : 2 ^ d * 8 ≤ (2 : ℝ) ^ (d + 4) := by
                have : (8 : ℝ) ≤ 2 ^ 4 := by norm_num
                calc 2 ^ d * (8 : ℝ) ≤ 2 ^ d * 2 ^ 4 := by gcongr
                  _ = 2 ^ (d + 4) := by rw [pow_add]
              have hinv_nn : 0 ≤ B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
              calc 2 ^ d * B * CW * (M * (8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹))
                  = (2 ^ d * 8) * (B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by ring
                _ ≤ 2 ^ (d + 4) * (B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
                    mul_le_mul_of_nonneg_right hle2 hinv_nn
                _ = K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by simp only [K]; ring
      · rw [mul_zero, abs_zero]; positivity
    · simp only [kInact]
      split_ifs with hk
      · have hdom' := hdom s hs (p.1 + 1, p.2 - 1)
        have hsub_eq : p.1 + 1 + (p.2 - 1) + 1 = p.1 + p.2 + 1 := by omega
        rw [hsub_eq] at hdom'
        have hsp := stateProb_nonneg P X Y s (p.1 + 1) (p.2 - 1)
        have hcast : ((p.1 + 1 : ℕ) : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : p.1 + 1 ≤ p.1 + p.2 + 1)
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hmu_p,
          abs_of_nonneg hsp]
        calc |W p| * (((p.1 + 1 : ℕ) : ℝ) * mu s * stateProb P X Y s (p.1 + 1) (p.2 - 1))
            ≤ (CW * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d) *
                (((p.1 + p.2 + 1 : ℕ) : ℝ) * B * stateProb P X Y s (p.1 + 1) (p.2 - 1)) := by
              gcongr
          _ = B * CW *
                (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 1) * stateProb P X Y s (p.1 + 1) (p.2 - 1)) := by
              rw [pow_succ]; ring
          _ ≤ B * CW * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by gcongr
          _ ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
              have h1 : (1 : ℝ) ≤ 2 ^ (d + 4) := one_le_pow₀ (by norm_num)
              have hinv_nn : 0 ≤ B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
              calc B * CW * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹)
                  = 1 * (B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by ring
                _ ≤ 2 ^ (d + 4) * (B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
                    mul_le_mul_of_nonneg_right h1 hinv_nn
                _ = K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by simp only [K]; ring
      · rw [mul_zero, abs_zero]; positivity
    · simp only [kDiag]
      have hdom' := hdom s hs p
      have hsp := stateProb_nonneg P X Y s p.1 p.2
      have hcast : (p.1 : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p.1 ≤ p.1 + p.2 + 1)
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast,
        abs_of_nonneg (add_nonneg hlam_p hmu_p), abs_of_nonneg hsp]
      calc |W p| * ((p.1 : ℝ) * (lam s + mu s) * stateProb P X Y s p.1 p.2)
          ≤ (CW * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d) *
              (((p.1 + p.2 + 1 : ℕ) : ℝ) * (B + B) * stateProb P X Y s p.1 p.2) := by
            gcongr
        _ = (2 * B) * CW *
              (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 1) * stateProb P X Y s p.1 p.2) := by
            rw [pow_succ]; ring
        _ ≤ (2 * B) * CW * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by gcongr
        _ ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
            have h2 : (2 : ℝ) ≤ 2 ^ (d + 4) := by
              calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (d + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hinv_nn : 0 ≤ B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
            calc (2 * B) * CW * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹)
                = 2 * (B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by ring
              _ ≤ 2 ^ (d + 4) * (B * CW * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
                  mul_le_mul_of_nonneg_right h2 hinv_nn
              _ = K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by simp only [K]; ring
  let u : ℕ × ℕ → ℝ := fun p ↦ (3 * K) * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹
  have hu : Summable u := summable_inv_cube_prod.mul_left (3 * K)
  have hd_term : ∀ p : ℕ × ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ W p * stateProb P X Y τ p.1 p.2)
        (W p * kRHS X Y lam mu (P := P) s p.1 p.2) (Set.Icc 0 T) s := fun p s hs ↦ by
    have hd := (IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) s hs.1 p.1 p.2).mono (Set.Icc_subset_Ici_self (a := T))
    exact (hd.const_mul (W p)).congr_deriv (by
      simp only [kRHS, kBirth, kInact, kDiag])
  have hbd_term : ∀ p : ℕ × ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖W p * kRHS X Y lam mu (P := P) s p.1 p.2‖ ≤ u p := fun p s hs ↦ by
    obtain ⟨hb1, hb2, hb3⟩ := hterm_bd s hs p
    rw [Real.norm_eq_abs, kRHS, mul_sub, mul_add]
    calc |W p * kBirth X Y lam (P := P) s p.1 p.2 +
            W p * kInact X Y mu (P := P) s p.1 p.2 -
            W p * kDiag X Y lam mu (P := P) s p.1 p.2|
        ≤ |W p * kBirth X Y lam (P := P) s p.1 p.2 +
            W p * kInact X Y mu (P := P) s p.1 p.2| +
            |W p * kDiag X Y lam mu (P := P) s p.1 p.2| := abs_sub _ _
      _ ≤ |W p * kBirth X Y lam (P := P) s p.1 p.2| +
            |W p * kInact X Y mu (P := P) s p.1 p.2| +
            |W p * kDiag X Y lam mu (P := P) s p.1 p.2| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 3 * (K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by linarith
      _ = u p := by simp only [u]; ring
  have hsum_term : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Summable (fun p : ℕ × ℕ ↦ W p * stateProb P X Y s p.1 p.2) := fun s hs ↦ by
    have hmom :=
      (uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j d hs.1).choose_spec.2
    obtain ⟨_, _⟩ := hmom s ⟨hs.1, le_rfl⟩
    have hsp_bd := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j d hs.1
    obtain ⟨M₀, _, hM₀⟩ := hsp_bd
    refine Summable.of_norm_bounded (summable_inv_cube_prod.mul_left (CW * M₀)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stateProb_nonneg P X Y s p.1 p.2)]
    calc |W p| * stateProb P X Y s p.1 p.2
        ≤ (CW * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d) * stateProb P X Y s p.1 p.2 :=
          mul_le_mul_of_nonneg_right (hW p) (stateProb_nonneg P X Y s _ _)
      _ = CW * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * stateProb P X Y s p.1 p.2) := by ring
      _ ≤ CW * (M₀ * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hM₀ s ⟨hs.1, le_rfl⟩ p) hCW
      _ = (CW * M₀) * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by ring
  have hd_icc := hasDerivWithinAt_tsum_Icc hu hd_term hbd_term hsum_term
    (show t ∈ Set.Icc 0 T from ⟨ht, by linarith⟩)
  have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, by simp [T],
      fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, le_of_lt hx1⟩⟩
  have hd_ici := hd_icc.mono_of_mem_nhdsWithin hmem
  have ht_icc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, by linarith⟩
  have hb_sum : Summable (fun p : ℕ × ℕ ↦ W p * kBirth X Y lam (P := P) t p.1 p.2) :=
    Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ by
      simpa [Real.norm_eq_abs] using (hterm_bd t ht_icc p).1
  have hi_sum : Summable (fun p : ℕ × ℕ ↦ W p * kInact X Y mu (P := P) t p.1 p.2) :=
    Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ by
      simpa [Real.norm_eq_abs] using (hterm_bd t ht_icc p).2.1
  have hd_sum : Summable (fun p : ℕ × ℕ ↦ W p * kDiag X Y lam mu (P := P) t p.1 p.2) :=
    Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ by
      simpa [Real.norm_eq_abs] using (hterm_bd t ht_icc p).2.2
  have hsplit :
      (∑' p : ℕ × ℕ, W p * kRHS X Y lam mu (P := P) t p.1 p.2) =
        (∑' p : ℕ × ℕ, W p * kBirth X Y lam (P := P) t p.1 p.2) +
        (∑' p : ℕ × ℕ, W p * kInact X Y mu (P := P) t p.1 p.2) -
        (∑' p : ℕ × ℕ, W p * kDiag X Y lam mu (P := P) t p.1 p.2) := by
    have hfun : (fun p : ℕ × ℕ ↦ W p * kRHS X Y lam mu (P := P) t p.1 p.2) =
        fun p : ℕ × ℕ ↦ W p * kBirth X Y lam (P := P) t p.1 p.2 +
          W p * kInact X Y mu (P := P) t p.1 p.2 -
          W p * kDiag X Y lam mu (P := P) t p.1 p.2 := by
      ext p; simp only [kRHS]; ring
    rw [hfun, (hb_sum.add hi_sum).tsum_sub hd_sum, hb_sum.tsum_add hi_sum]
  have hbirth_eq :
      (∑' p : ℕ × ℕ, W p * kBirth X Y lam (P := P) t p.1 p.2) =
        ∑' q : ℕ × ℕ, W (q.1 + 1, q.2) * (q.1 : ℝ) * lam t * stateProb P X Y t q.1 q.2 := by
    let eB : ↑{p : ℕ × ℕ | 1 ≤ p.1} ≃ ℕ × ℕ :=
      ⟨fun p ↦ (p.1.1 - 1, p.1.2), fun q ↦ ⟨(q.1 + 1, q.2), by simp⟩,
        fun ⟨⟨n, k⟩, hn⟩ ↦ Subtype.ext (Prod.ext (Nat.sub_add_cancel hn) rfl),
        fun ⟨n, k⟩ ↦ Prod.ext (Nat.add_sub_cancel n 1) rfl⟩
    let fb : ℕ × ℕ → ℝ := fun p ↦ W p * kBirth X Y lam (P := P) t p.1 p.2
    have hsub : (∑' p : ℕ × ℕ, fb p) = ∑' p : ↑{p : ℕ × ℕ | 1 ≤ p.1}, fb p.1 := by
      symm
      refine tsum_subtype_eq_of_support_subset
        (f := fb) (s := {p : ℕ × ℕ | 1 ≤ p.1}) fun p hp ↦ ?_
      simp only [Function.mem_support, ne_eq, fb, kBirth] at hp
      by_contra hnot
      simp only [Set.mem_ofPred_eq] at hnot
      simp [hnot] at hp
    change (∑' p : ℕ × ℕ, fb p) = _
    rw [hsub, ← eB.symm.tsum_eq (fun p : ↑{p : ℕ × ℕ | 1 ≤ p.1} ↦ fb p.1)]
    refine tsum_congr fun q ↦ ?_
    simp only [fb, eB, Equiv.coe_fn_symm_mk, kBirth, show 1 ≤ q.1 + 1 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    ring
  have hinact_eq :
      (∑' p : ℕ × ℕ, W p * kInact X Y mu (P := P) t p.1 p.2) =
        ∑' q : ℕ × ℕ, W (q.1 - 1, q.2 + 1) * (q.1 : ℝ) * mu t * stateProb P X Y t q.1 q.2 := by
    let eI : ↑{p : ℕ × ℕ | 1 ≤ p.2} ≃ ↑{q : ℕ × ℕ | 1 ≤ q.1} :=
      ⟨fun p ↦ ⟨(p.1.1 + 1, p.1.2 - 1), by simp⟩,
        fun q ↦ ⟨(q.1.1 - 1, q.1.2 + 1), by simp⟩,
        fun ⟨⟨n, k⟩, hk⟩ ↦
          Subtype.ext (Prod.ext (Nat.add_sub_cancel n 1) (Nat.sub_add_cancel hk)),
        fun ⟨⟨n, k⟩, hn⟩ ↦
          Subtype.ext (Prod.ext (Nat.sub_add_cancel hn) (Nat.add_sub_cancel k 1))⟩
    let fi : ℕ × ℕ → ℝ := fun p ↦ W p * kInact X Y mu (P := P) t p.1 p.2
    let gi : ℕ × ℕ → ℝ := fun q ↦
      W (q.1 - 1, q.2 + 1) * (q.1 : ℝ) * mu t * stateProb P X Y t q.1 q.2
    have hsub1 : (∑' p : ℕ × ℕ, fi p) = ∑' p : ↑{p : ℕ × ℕ | 1 ≤ p.2}, fi p.1 := by
      symm
      refine tsum_subtype_eq_of_support_subset
        (f := fi) (s := {p : ℕ × ℕ | 1 ≤ p.2}) fun p hp ↦ ?_
      simp only [Function.mem_support, ne_eq, fi, kInact] at hp
      by_contra hnot
      simp only [Set.mem_ofPred_eq] at hnot
      simp [hnot] at hp
    have hsub2 : (∑' q : ↑{q : ℕ × ℕ | 1 ≤ q.1}, gi q.1) = ∑' q : ℕ × ℕ, gi q := by
      refine tsum_subtype_eq_of_support_subset
        (f := gi) (s := {q : ℕ × ℕ | 1 ≤ q.1}) fun q hq ↦ ?_
      simp only [Function.mem_support, ne_eq, gi] at hq
      by_contra hnot
      simp only [Set.mem_ofPred_eq] at hnot
      have hq0 : q.1 = 0 := by omega
      simp [hq0] at hq
    change (∑' p : ℕ × ℕ, fi p) = ∑' q : ℕ × ℕ, gi q
    rw [hsub1, ← eI.symm.tsum_eq (fun p : ↑{p : ℕ × ℕ | 1 ≤ p.2} ↦ fi p.1)]
    have hterm : ∀ q : ↑{q : ℕ × ℕ | 1 ≤ q.1}, fi (eI.symm q).1 = gi q.1 := by
      rintro ⟨⟨n, k⟩, hn⟩
      simp only [Set.mem_ofPred_eq] at hn
      simp only [fi, gi, eI, Equiv.coe_fn_symm_mk, kInact, show 1 ≤ k + 1 by omega,
        ↓reduceIte, Nat.add_sub_cancel, Nat.sub_add_cancel hn]
      ring
    simp_rw [hterm]
    exact hsub2
  have hlamt : 0 ≤ lam t := hlam_nn t ht
  have hmut : 0 ≤ mu t := hmu_nn t ht
  have hb_sum' : Summable
      (fun q : ℕ × ℕ ↦ W (q.1 + 1, q.2) * (q.1 : ℝ) * lam t * stateProb P X Y t q.1 q.2) := by
    have hsp_bd := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j (d + 1) ht
    obtain ⟨M₀, _, hM₀⟩ := hsp_bd
    refine Summable.of_norm_bounded (summable_inv_cube_prod.mul_left
      (2 ^ d * lam t * CW * M₀)) fun q ↦ ?_
    have hsp := stateProb_nonneg P X Y t q.1 q.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_cast,
      abs_of_nonneg hlamt, abs_of_nonneg hsp]
    have hinc : ((q.1 + 1 + q.2 + 1 : ℕ) : ℝ) ≤ 2 * ((q.1 + q.2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q.1 + 1 + q.2 + 1 ≤ 2 * (q.1 + q.2 + 1))
    have hpow : ((q.1 + 1 + q.2 + 1 : ℕ) : ℝ) ^ d ≤
        2 ^ d * ((q.1 + q.2 + 1 : ℕ) : ℝ) ^ d := by
      calc ((q.1 + 1 + q.2 + 1 : ℕ) : ℝ) ^ d
          ≤ (2 * ((q.1 + q.2 + 1 : ℕ) : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hinc d
        _ = 2 ^ d * ((q.1 + q.2 + 1 : ℕ) : ℝ) ^ d := by rw [mul_pow]
    have hq1 : (q.1 : ℝ) ≤ ((q.1 + q.2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q.1 ≤ q.1 + q.2 + 1)
    calc |W (q.1 + 1, q.2)| * (q.1 : ℝ) * lam t * stateProb P X Y t q.1 q.2
        ≤ (CW * ((q.1 + 1 + q.2 + 1 : ℕ) : ℝ) ^ d) * (q.1 : ℝ) * lam t *
            stateProb P X Y t q.1 q.2 := by
          gcongr; exact hW (q.1 + 1, q.2)
      _ ≤ (CW * (2 ^ d * ((q.1 + q.2 + 1 : ℕ) : ℝ) ^ d)) * ((q.1 + q.2 + 1 : ℕ) : ℝ) * lam t *
            stateProb P X Y t q.1 q.2 := by
          gcongr
      _ = 2 ^ d * lam t * CW *
            (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ (d + 1) * stateProb P X Y t q.1 q.2) := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ d * lam t * CW * (M₀ * (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hM₀ t ⟨ht, le_rfl⟩ q) (by positivity)
      _ = (2 ^ d * lam t * CW * M₀) * (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by ring
  have hi_sum' : Summable
      (fun q : ℕ × ℕ ↦ W (q.1 - 1, q.2 + 1) * (q.1 : ℝ) * mu t * stateProb P X Y t q.1 q.2) := by
    have hsp_bd := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j (d + 1) ht
    obtain ⟨M₀, _, hM₀⟩ := hsp_bd
    refine Summable.of_norm_bounded (summable_inv_cube_prod.mul_left
      (2 ^ d * mu t * CW * M₀)) fun q ↦ ?_
    have hsp := stateProb_nonneg P X Y t q.1 q.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_cast,
      abs_of_nonneg hmut, abs_of_nonneg hsp]
    have hinc : ((q.1 - 1 + (q.2 + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((q.1 + q.2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q.1 - 1 + (q.2 + 1) + 1 ≤ 2 * (q.1 + q.2 + 1))
    have hpow : ((q.1 - 1 + (q.2 + 1) + 1 : ℕ) : ℝ) ^ d ≤
        2 ^ d * ((q.1 + q.2 + 1 : ℕ) : ℝ) ^ d := by
      calc ((q.1 - 1 + (q.2 + 1) + 1 : ℕ) : ℝ) ^ d
          ≤ (2 * ((q.1 + q.2 + 1 : ℕ) : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hinc d
        _ = 2 ^ d * ((q.1 + q.2 + 1 : ℕ) : ℝ) ^ d := by rw [mul_pow]
    have hq1 : (q.1 : ℝ) ≤ ((q.1 + q.2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q.1 ≤ q.1 + q.2 + 1)
    calc |W (q.1 - 1, q.2 + 1)| * (q.1 : ℝ) * mu t * stateProb P X Y t q.1 q.2
        ≤ (CW * ((q.1 - 1 + (q.2 + 1) + 1 : ℕ) : ℝ) ^ d) * (q.1 : ℝ) * mu t *
            stateProb P X Y t q.1 q.2 := by
          gcongr; exact hW (q.1 - 1, q.2 + 1)
      _ ≤ (CW * (2 ^ d * ((q.1 + q.2 + 1 : ℕ) : ℝ) ^ d)) * ((q.1 + q.2 + 1 : ℕ) : ℝ) * mu t *
            stateProb P X Y t q.1 q.2 := by
          gcongr
      _ = 2 ^ d * mu t * CW *
            (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ (d + 1) * stateProb P X Y t q.1 q.2) := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ d * mu t * CW * (M₀ * (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hM₀ t ⟨ht, le_rfl⟩ q) (by positivity)
      _ = (2 ^ d * mu t * CW * M₀) * (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by ring
  have hd_sum' : Summable
      (fun q : ℕ × ℕ ↦ W q * (q.1 : ℝ) * (lam t + mu t) * stateProb P X Y t q.1 q.2) := by
    have hsp_bd := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j (d + 1) ht
    obtain ⟨M₀, _, hM₀⟩ := hsp_bd
    refine Summable.of_norm_bounded (summable_inv_cube_prod.mul_left
      ((lam t + mu t) * CW * M₀)) fun q ↦ ?_
    have hsp := stateProb_nonneg P X Y t q.1 q.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_cast,
      abs_of_nonneg (add_nonneg hlamt hmut), abs_of_nonneg hsp]
    have hq1 : (q.1 : ℝ) ≤ ((q.1 + q.2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q.1 ≤ q.1 + q.2 + 1)
    calc |W q| * (q.1 : ℝ) * (lam t + mu t) * stateProb P X Y t q.1 q.2
        ≤ (CW * ((q.1 + q.2 + 1 : ℕ) : ℝ) ^ d) * ((q.1 + q.2 + 1 : ℕ) : ℝ) * (lam t + mu t) *
            stateProb P X Y t q.1 q.2 := by
          gcongr; exact hW q
      _ = (lam t + mu t) * CW *
            (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ (d + 1) * stateProb P X Y t q.1 q.2) := by
          rw [pow_succ]; ring
      _ ≤ (lam t + mu t) * CW * (M₀ * (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hM₀ t ⟨ht, le_rfl⟩ q) (by positivity)
      _ = ((lam t + mu t) * CW * M₀) * (((q.1 + q.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by ring
  refine hd_ici.congr_deriv ?_
  rw [hsplit, hbirth_eq, hinact_eq]
  have hdiag_eq :
      (∑' p : ℕ × ℕ, W p * kDiag X Y lam mu (P := P) t p.1 p.2) =
        ∑' q : ℕ × ℕ, W q * (q.1 : ℝ) * (lam t + mu t) * stateProb P X Y t q.1 q.2 :=
    tsum_congr fun q ↦ by simp only [kDiag]; ring
  rw [hdiag_eq, ← hb_sum'.tsum_add hi_sum', ← (hb_sum'.add hi_sum').tsum_sub hd_sum']
  refine tsum_congr fun q ↦ by ring

/-- Summability of polynomially weighted state probabilities. -/
theorem summable_pow_stateProb {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) (W : ℕ × ℕ → ℝ) (d : ℕ)
    (hW : ∀ p : ℕ × ℕ, |W p| ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ d) :
    Summable (fun p : ℕ × ℕ ↦ W p * stateProb P X Y t p.1 p.2) := by
  have hmom := (uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j d ht).choose_spec.2
    t ⟨ht, le_rfl⟩
  refine Summable.of_norm_bounded hmom.1 fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stateProb_nonneg P X Y t p.1 p.2)]
  exact mul_le_mul_of_nonneg_right (hW p) (stateProb_nonneg P X Y t p.1 p.2)

end MomentsAndCovariance

end Papers.arxiv_2405_06123
