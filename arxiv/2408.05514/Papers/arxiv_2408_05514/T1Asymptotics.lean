module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.HighMoments
public import Papers.arxiv_2408_05514.SampleMoments

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# First-Half Component `T_{n,1}`, Diagonal Tail (`lem:A_j`), and Variance (`eq:maintermvaraince2`)

Formalizes the first-half component `testStatT1` (`eqn:T1equiv`), the diagonal concentration event
`diagEventA` and coordinate Taylor-remainder building blocks `ellCoord`, `deltaCoord`,
`varepsCoord`, diagonal tail negligibility (`lem:A_j`), general fourth-power covariance-sum
variance asymptotics, and the squared diagonal-deviation variance bound (`eq:maintermvaraince2`)
under standard Lean axioms.

## Main declarations

* `testStatT1`, `testStatT1_eq`, `diagEventA`, `ellCoord`, `deltaCoord`, `varepsCoord`,
  `tildeKappaJ_div_three_sub_one_mul_ind_diagEventA`: first-half statistic decomposition and
  coordinate expansion (`eqn:T1equiv`, `eqn:Ajdef`–`eqn:vejef`).
* `tendstoInProbZero_sum_tildeKappaJ_compl_diagEventA`: diagonal tail negligibility (`lem:A_j`).
* `tendsto_inv_half_pow_four_mul_var_sum_mul_div_sigmaSq1`, `obsVec_A0_props`,
  `tendsto_var_sum_diag_dev_sq`: fourth-power covariance-sum variance asymptotics and squared
  diagonal-deviation variance bound (`eq:maintermvaraince2`).

## Source correspondence

Formalizes `eqn:T1equiv`, `eqn:Ajdef`–`eqn:vejef`, Lemma B.1 (`lem:A_j`), and equation
`eq:maintermvaraince2` in `JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. First-Half Component `testStatT1` and Coordinate Building Blocks -/

section FirstHalfDefinitions

/-- First-half component `T_{n,1} = √(p n / 2) * ((κ̃ - κ) / 3 + 4 / n)` (`eqn:T1equiv`). -/
def testStatT1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  √(((p : ℝ) * n) / 2) * ((tildeKappa x - popKurtosis P S X₀) / 3 + divOne 4 (n : ℝ))

theorem testStatT1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    testStatT1 P S X₀ x =
      √(((p : ℝ) * n) / 2) * ((tildeKappa x - popKurtosis P S X₀) / 3 + divOne 4 (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem testStatT1_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    testStatT1 P S X₀ x =
      √(((p : ℝ) * n) / 2) * ((tildeKappa x - popKurtosis P S X₀) / 3 + divOne 4 (n : ℝ)) := by
  rfl

@[fun_prop]
theorem measurable_testStatT1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) :
    Measurable (testStatT1 P S X₀ : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ) := by
  change Measurable fun x ↦ testStatT1 P S X₀ x
  simp_rw [testStatT1_def]
  fun_prop

/-- Equivalent decomposition of `T_{n,1}` (`eqn:T1equiv`) when `0 < n`. -/
theorem testStatT1_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ} (hn : 0 < n)
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    testStatT1 P S X₀ x =
      √(((p : ℝ) * n) / 2) * (tildeKappa x / 3 - 1) -
        √(((p : ℝ) * n) / 2) * (popKurtosis P S X₀ / 3 - 1) + 2 * √(2 * (p : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : divOne 4 (n : ℝ) = 4 / (n : ℝ) := divOne_of_ne_zero hn_pos.ne'
  have hshift : √(((p : ℝ) * n) / 2) * (4 / (n : ℝ)) = 2 * √(2 * (p : ℝ) / n) := by
    have h4 : (4 : ℝ) / n = 2 * √(4 / (n : ℝ) ^ 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      ring
    rw [h4, mul_left_comm, ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp [hn_pos.ne']
    ring
  rw [testStatT1_def, hdiv]
  linear_combination hshift

/-- Diagonal concentration event `A_j = {|Σ̃_{jj} - 1| ≤ n^{-1/20}}` (`eqn:Ajdef`). -/
def diagEventA (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) : Prop :=
  |sampleCovFirst x j j - 1| ≤ (n : ℝ) ^ (-(1 / 20 : ℝ))

theorem diagEventA_def (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    diagEventA n x j = (|sampleCovFirst x j j - 1| ≤ (n : ℝ) ^ (-(1 / 20 : ℝ))) := by
  rfl

@[simp, grind =]
theorem diagEventA_iff (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    diagEventA n x j ↔ |sampleCovFirst x j j - 1| ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  rfl

instance instDecidableDiagEventA (n : ℕ) {p : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) : Decidable (diagEventA n x j) :=
  decidable_of_iff (|sampleCovFirst x j j - 1| ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)))
    (diagEventA_iff n x j).symm

/-- The diagonal event `{x | diagEventA n x j}` is Borel measurable. -/
theorem measurableSet_diagEventA (n p : ℕ) (j : Fin p) :
    MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin p) | diagEventA n x j} := by
  simp_rw [diagEventA_iff]
  exact measurableSet_le
    (continuous_abs.measurable.comp
      (((Matrix.measurable_iff.mp measurable_sampleCovFirst) j j).sub measurable_const))
    measurable_const

/-- Linearized coordinate fluctuation `ℓ_j` (`eq:definitionofLj`). -/
def ellCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j : Fin p) : ℝ :=
  ((1 / 3 : ℝ) * ((n / 2 : ℕ) : ℝ)⁻¹) *
      ∑ i ∈ firstHalf n, (x i j ^ 4 - ∫ ω, X₀ ω j ^ 4 ∂P) -
    2 * (sampleCovFirst x j j - 1)

theorem ellCoord_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    ellCoord P X₀ x j =
      ((1 / 3 : ℝ) * ((n / 2 : ℕ) : ℝ)⁻¹) *
          ∑ i ∈ firstHalf n, (x i j ^ 4 - ∫ ω, X₀ ω j ^ 4 ∂P) -
        2 * (sampleCovFirst x j j - 1) := by
  rfl

@[simp, grind =]
theorem ellCoord_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    ellCoord P X₀ x j =
      ((1 / 3 : ℝ) * ((n / 2 : ℕ) : ℝ)⁻¹) *
          ∑ i ∈ firstHalf n, (x i j ^ 4 - ∫ ω, X₀ ω j ^ 4 ∂P) -
        2 * (sampleCovFirst x j j - 1) := by
  rfl

@[fun_prop]
theorem measurable_ellCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ ellCoord P X₀ x j) := by
  simp_rw [ellCoord_def]
  have hcoord : ∀ i : Fin n, Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ x i j) :=
    fun i ↦ ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp (continuous_apply i)).measurable
  have hcov : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleCovFirst x j j) :=
    (Matrix.measurable_iff.mp measurable_sampleCovFirst) j j
  have hsum : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      ∑ i ∈ firstHalf n, (x i j ^ 4 - ∫ ω, X₀ ω j ^ 4 ∂P)) :=
    Finset.measurable_sum _ fun i _ ↦ ((hcoord i).pow_const 4).sub measurable_const
  exact (measurable_const.mul hsum).sub (measurable_const.mul (hcov.sub measurable_const))

/-- Quadratic coordinate bias term `Δ_j` (`eq:definitionofdeltaj`). -/
def deltaCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j : Fin p) : ℝ :=
  -(sampleCovFirst x j j - 1) ^ 2 + (∫ ω, X₀ ω j ^ 4 ∂P) / 3 - 1

theorem deltaCoord_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    deltaCoord P X₀ x j =
      -(sampleCovFirst x j j - 1) ^ 2 + (∫ ω, X₀ ω j ^ 4 ∂P) / 3 - 1 := by
  rfl

@[simp, grind =]
theorem deltaCoord_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    deltaCoord P X₀ x j =
      -(sampleCovFirst x j j - 1) ^ 2 + (∫ ω, X₀ ω j ^ 4 ∂P) / 3 - 1 := by
  rfl

@[fun_prop]
theorem measurable_deltaCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ deltaCoord P X₀ x j) := by
  simp_rw [deltaCoord_def]
  have hcov : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleCovFirst x j j) :=
    (Matrix.measurable_iff.mp measurable_sampleCovFirst) j j
  exact ((((hcov.sub measurable_const).pow_const 2).neg).add measurable_const).sub measurable_const

/-- Ratio error factor `ε_j = (1{A_j} / Σ̃_{jj}² - 1) 1{Σ̃_{jj} ≠ 0}` (`eqn:vejef`). -/
def varepsCoord (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) : ℝ :=
  if sampleCovFirst x j j = 0 then 0
  else (if diagEventA n x j then (1 : ℝ) else 0) / sampleCovFirst x j j ^ 2 - 1

theorem varepsCoord_def (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    varepsCoord n x j =
      if sampleCovFirst x j j = 0 then 0
      else (if diagEventA n x j then (1 : ℝ) else 0) / sampleCovFirst x j j ^ 2 - 1 := by
  rfl

@[simp, grind =]
theorem varepsCoord_apply (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    varepsCoord n x j =
      if sampleCovFirst x j j = 0 then 0
      else (if diagEventA n x j then (1 : ℝ) else 0) / sampleCovFirst x j j ^ 2 - 1 := by
  rfl

@[fun_prop]
theorem measurable_varepsCoord (n p : ℕ) (j : Fin p) :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ varepsCoord n x j) := by
  simp_rw [varepsCoord_def]
  have hcov : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleCovFirst x j j) :=
    (Matrix.measurable_iff.mp measurable_sampleCovFirst) j j
  refine Measurable.ite (measurableSet_eq_fun hcov measurable_const) measurable_const ?_
  refine ((Measurable.ite (measurableSet_diagEventA n p j) (measurable_const (a := (1 : ℝ)))
    (measurable_const (a := (0 : ℝ)))).div (hcov.pow_const 2)).sub measurable_const

/-- Simplified form of `ℓ_j + Δ_j` when `2 ≤ n`. -/
theorem ellCoord_add_deltaCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (hn : 2 ≤ n) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    ellCoord P X₀ x j + deltaCoord P X₀ x j =
      ((1 / 3 : ℝ) * ((n / 2 : ℕ) : ℝ)⁻¹) * ∑ i ∈ firstHalf n, x i j ^ 4 -
        sampleCovFirst x j j ^ 2 := by
  have hm : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ellCoord_def, deltaCoord_def, Finset.sum_sub_distrib, Finset.sum_const, firstHalf_card,
    nsmul_eq_mul]
  field_simp [hm]
  ring

/-- Exact algebraic identity `(κ̃_j / 3 - 1) 1{A_j} = (1 + ε_j)(ℓ_j + Δ_j)` for `2 ≤ n`. -/
theorem tildeKappaJ_div_three_sub_one_mul_ind_diagEventA {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n p : ℕ} (hn : 2 ≤ n) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (tildeKappaJ x j / 3 - 1) * (if diagEventA n x j then 1 else 0) =
      (1 + varepsCoord n x j) * (ellCoord P X₀ x j + deltaCoord P X₀ x j) := by
  have hm_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ellCoord_add_deltaCoord P hn X₀ x j]
  by_cases hA : diagEventA n x j
  · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hrpow_lt1 : (n : ℝ) ^ (-(1 / 20 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hn_gt1 (by norm_num)
    have hcov_pos : 0 < sampleCovFirst x j j := by
      have habs := (diagEventA_iff n x j).mp hA
      linarith [(abs_le.mp habs).1]
    have hcov_ne : sampleCovFirst x j j ≠ 0 := hcov_pos.ne'
    have hcov_sq_ne : sampleCovFirst x j j ^ 2 ≠ 0 := pow_ne_zero 2 hcov_ne
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h), mul_one, varepsCoord_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcov_ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hA h), tildeKappaJ_def, divOne_of_ne_zero hcov_sq_ne]
    field_simp [hcov_sq_ne]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA), mul_zero, varepsCoord_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
    by_cases h0 : sampleCovFirst x j j = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), add_zero, one_mul, h0, sq, mul_zero,
        sub_zero]
      have hsum_eq0 : ∑ i ∈ firstHalf n, x i j ^ 2 = 0 := by
        rw [sampleCovFirst_apply] at h0
        simp_rw [← sq] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hm_pos.ne')
      have hx0 : ∀ i ∈ firstHalf n, x i j = 0 := fun i hi ↦ by
        have hsq0 : x i j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq0 i hi
        exact sq_eq_zero_iff.mp hsq0
      have h4 : ∑ i ∈ firstHalf n, x i j ^ 4 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hx0 i hi]; norm_num
      rw [h4, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), zero_div, zero_sub, add_neg_cancel,
        zero_mul]

end FirstHalfDefinitions

/-! ### 2. Lemma B.1 (`lem:A_j`): Negligibility of Complement Diagonal Events -/

section LemmaAj

/-- Diagonal tail negligibility `∑_j (κ̃_j / 3 - 1) 1{A_j^c} = o_P(1)` (`lem:A_j`). -/
theorem tendstoInProbZero_sum_tildeKappaJ_compl_diagEventA
    {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    TendstoInProbZero P (fun k ω ↦ ∑ j : Fin (p k),
      (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) *
        (if diagEventA (n k) (sampleArr S u ξ k ω) j then 0 else 1)) := by
  let ind (k : ℕ) (j : Fin (p k)) (ω : Ω k) : ℝ :=
    if diagEventA (n k) (sampleArr S u ξ k ω) j then 0 else 1
  have hind_meas (k : ℕ) (j : Fin (p k)) : AEMeasurable (ind k j) (P k) :=
    (Measurable.ite (measurableSet_diagEventA (n k) (p k) j)
      (measurable_const (a := (0 : ℝ))) (measurable_const (a := (1 : ℝ)))).comp_aemeasurable
      (h.aemeasurable_sampleArr k)
  have hind_int (k : ℕ) (j : Fin (p k)) : Integrable (ind k j) (P k) := by
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    refine Integrable.of_bound (hind_meas k j).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [ind]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num
  have hsum_meas (k : ℕ) : AEMeasurable (fun ω ↦ ∑ j : Fin (p k),
      (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) * ind k j ω) (P k) :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((((measurable_tildeKappaJ (n := n k) j).div_const 3).sub
        (measurable_const (a := (1 : ℝ)))).comp_aemeasurable
        (h.aemeasurable_sampleArr k)).mul (hind_meas k j)
  have hpt (k : ℕ) (ω : Ω k) : |∑ j : Fin (p k),
      (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) * ind k j ω| ≤
      ∑ j : Fin (p k), (n k : ℝ) * ind k j ω := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 := one_le_tildeKappaJ (sampleArr S u ξ k ω) j
    have h2 := tildeKappaJ_le_half (h.n_even k) (h.n_pos k) (sampleArr S u ξ k ω) j
    have hn1 : (1 : ℝ) ≤ n k := Nat.one_le_cast.mpr (h.n_pos k)
    have habs : |tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1| ≤ (n k : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp only [ind]; rw [abs_mul]; split_ifs <;> simp [habs]
  have hbdd (k : ℕ) (ω : Ω k) : ∑ j : Fin (p k), (n k : ℝ) * ind k j ω ≤ (p k : ℝ) * (n k : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ by
      dsimp only [ind]; split_ifs <;> linarith [(Nat.cast_nonneg (n k) : (0 : ℝ) ≤ n k)]).trans_eq
      (by simp [nsmul_eq_mul])
  refine TendstoInProbZero.of_integral_abs_tendsto (Eventually.of_forall fun k ↦ ?_)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_mul_sum_prob_sampleCovFirst_diag_gt h hdiag)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_)
  · have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    refine Integrable.of_bound (hsum_meas k).aestronglyMeasurable ((p k : ℝ) * (n k : ℝ))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact (hpt k ω).trans (hbdd k ω)
  · have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    have hlhs_int : Integrable (fun ω ↦ |∑ j : Fin (p k),
        (tildeKappaJ (sampleArr S u ξ k ω) j / 3 - 1) * ind k j ω|) (P k) :=
      Integrable.of_bound (continuous_abs.measurable.comp_aemeasurable
        (hsum_meas k)).aestronglyMeasurable ((p k : ℝ) * (n k : ℝ))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact (hpt k ω).trans (hbdd k ω))
    refine (integral_mono hlhs_int (MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (hind_int k j).const_mul _) (hpt k)).trans_eq ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hind_int k j).const_mul _]
    simp_rw [integral_const_mul, ← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    let S_j : Set (Ω k) := {ω | (n k : ℝ) ^ (-(1 / 20 : ℝ)) <
      |sampleCovFirst (sampleArr S u ξ k ω) j j - 1|}
    have hnull : NullMeasurableSet S_j (P k) :=
      ((continuous_abs (G := ℝ)).measurable.comp_aemeasurable
        ((((Matrix.measurable_iff.mp measurable_sampleCovFirst) j j).comp_aemeasurable
          (h.aemeasurable_sampleArr k)).sub_const (1 : ℝ))).nullMeasurable measurableSet_Ioi
    have hind_eq : ind k j = S_j.indicator (fun _ ↦ (1 : ℝ)) := funext fun ω ↦ by
      dsimp only [ind, S_j]; rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, diagEventA_iff]
      split_ifs <;> first | rfl | (exfalso; linarith)
    change ∫ ω, ind k j ω ∂P k = (P k).real S_j
    rw [hind_eq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]

end LemmaAj

/-! ### 3. Lemma B.3 (`lem:mainterm`): Cross-Term Negligibility and Variance Bounds -/

section LemmaMainterm

private lemma memLp_of_integrable_abs_pow_t1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ k) μ) : MemLp f (k : ℝ≥0∞) μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hk.ne')
    (ENNReal.natCast_ne_top k) hf_meas, ENNReal.toReal_natCast]
  refine (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mpr ?_
  rw [show (fun ω ↦ ‖f ω‖ₑ ^ (k : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ k) from funext fun _ ↦ by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]]
  exact (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) k)).mp hf_int.hasFiniteIntegral

/-- `obsVec` coordinate powers `(x_{k,i,j})^d` belong to `L^m` when `d * m ≤ 16`. -/
theorem memLp_obsVec_coord_pow_t1 {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) {d m : ℕ} (hm : 0 < m) (hdm : d * m ≤ 16) :
    MemLp (fun ω ↦ obsVec S u ξ k i ω j ^ d) (m : ℝ≥0∞) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hmeas : AEStronglyMeasurable (fun ω ↦ obsVec S u ξ k i ω j ^ d) (P k) :=
    ((((EuclideanSpace.proj j).continuous.pow d).measurable).comp_aemeasurable
      (h.aemeasurable_obsVec k i)).aestronglyMeasurable
  by_cases hd : d = 0
  · subst hd; simpa only [pow_zero] using memLp_const (1 : ℝ)
  · have hdm_pos : 0 < d * m := Nat.mul_pos (Nat.pos_of_ne_zero hd) hm
    have hle : ((d * m : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast hdm
    have hnorm_int : Integrable (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ (d * m)) (P k) :=
      ((h.memLp_obsVec k i).mono_exponent hle).integrable_norm_pow hdm_pos.ne'
    have hint : Integrable (fun ω ↦ |obsVec S u ξ k i ω j ^ d| ^ m) (P k) :=
      hnorm_int.mono' (((continuous_abs (G := ℝ)).pow m).comp_aestronglyMeasurable hmeas)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs, abs_pow, ← pow_mul]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (PiLp.norm_apply_le (obsVec S u ξ k i ω) j) (d * m))
    exact memLp_of_integrable_abs_pow_t1 hm hmeas hint

/-- Product of two `L⁴` random variables lies in `L²`. -/
theorem memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  have hf4 : Integrable (fun ω ↦ f ω ^ 4) μ :=
    (hf.integrable_norm_pow (by decide)).mono' (hf.aestronglyMeasurable.pow 4)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
  have hg4 : Integrable (fun ω ↦ g ω ^ 4) μ :=
    (hg.integrable_norm_pow (by decide)).mono' (hg.aestronglyMeasurable.pow 4)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
  refine ((hf4.add hg4).div_const 2).mono' ((hf.aestronglyMeasurable.mul
    hg.aestronglyMeasurable).pow 2) (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]

/-- `‖f‖_{L^r}^r = ∫ |f|^r` for `MemLp f r`. -/
theorem eLpNorm_pow_eq_integral_abs_pow_t1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℕ} (hr : 0 < r) (hf : MemLp f (r : ℝ≥0∞) μ) :
    (eLpNorm f (r : ℝ≥0∞) μ).toReal ^ r = ∫ ω, |f ω| ^ r ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr.ne') (ENNReal.natCast_ne_top r)
      hf.aestronglyMeasurable, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (Nat.cast_ne_zero.mpr hr.ne'),
    Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) r)
      (((continuous_abs (G := ℝ)).pow r).comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)])

/-- `sampleCovFirst ... j j - 1` belongs to `L⁸(P k)`. -/
theorem memLp_sampleCovFirst_diag_sub_one {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) (j : Fin (p k)) :
    MemLp (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j - 1) 8 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hm_pos : 0 < n k / 2 := by obtain ⟨m, hm⟩ := h.n_even k; have := h.n_pos k; omega
  have hm_ne : ((n k / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsum_mem : MemLp (fun ω ↦ ((n k / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf (n k),
      (obsVec S u ξ k i ω j ^ 2 - 1)) 8 (P k) :=
    (MeasureTheory.memLp_finsetSum (firstHalf (n k)) fun i _ ↦
      (memLp_obsVec_coord_pow_t1 h k i j (d := 2) (m := 8) (by decide) (by decide)).sub
        (memLp_const 1)).const_mul _
  refine hsum_mem.ae_eq (Eventually.of_forall fun ω ↦ ?_)
  simp only [sampleCovFirst_apply, sampleArr_apply, ← sq, Finset.sum_sub_distrib,
    Finset.sum_const, firstHalf_card, nsmul_eq_mul]
  field_simp [hm_ne]

/-- For `MemLp f 8` and `0 < m ≤ 4`, `f^(2m)` is integrable with integral `‖f‖_{L^{2m}}^{2m}`. -/
theorem integrable_even_pow_and_eq_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {m : ℕ} (hm : 0 < m) (hm4 : m ≤ 4) (hf : MemLp f 8 μ) :
    Integrable (fun ω ↦ f ω ^ (2 * m)) μ ∧
      ∫ ω, f ω ^ (2 * m) ∂μ = (eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) μ).toReal ^ (2 * m) := by
  have h2m_le : ((2 * m : ℕ) : ℝ≥0∞) ≤ 8 := by exact_mod_cast (by omega : 2 * m ≤ 8)
  have hf_m : MemLp f ((2 * m : ℕ) : ℝ≥0∞) μ := hf.mono_exponent h2m_le
  have hint : Integrable (fun ω ↦ f ω ^ (2 * m)) μ :=
    (hf_m.integrable_norm_pow (by omega)).mono' (hf_m.aestronglyMeasurable.pow (2 * m))
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
  have heq : (fun ω ↦ |f ω| ^ (2 * m)) = fun ω ↦ f ω ^ (2 * m) := funext fun ω ↦ by
    rw [pow_mul, sq_abs, ← pow_mul]
  refine ⟨hint, ?_⟩
  rw [eLpNorm_pow_eq_integral_abs_pow_t1 (by omega) hf_m, heq]

private lemma variance_add_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Var[fun ω ↦ a ω + b ω; μ] ≤ 2 * (Var[a; μ] + Var[b; μ]) := by
  have h0 : 0 ≤ Var[fun ω ↦ a ω - b ω; μ] := variance_nonneg _ _
  rw [variance_fun_add ha hb]
  rw [variance_fun_sub ha hb] at h0
  linarith

/-- Variance of a sum of four `L²` variables is at most `4` times the sum of their variances. -/
theorem variance_sum_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {v₁ v₂ v₃ v₄ : Ω → ℝ}
    (h1 : MemLp v₁ 2 μ) (h2 : MemLp v₂ 2 μ) (h3 : MemLp v₃ 2 μ) (h4 : MemLp v₄ 2 μ) :
    Var[fun ω ↦ v₁ ω + v₂ ω + v₃ ω + v₄ ω; μ] ≤
      4 * (Var[v₁; μ] + Var[v₂; μ] + Var[v₃; μ] + Var[v₄; μ]) := by
  have h12 : MemLp (fun ω ↦ v₁ ω + v₂ ω) 2 μ := h1.add h2
  have h34 : MemLp (fun ω ↦ v₃ ω + v₄ ω) 2 μ := h3.add h4
  have htop : Var[fun ω ↦ (v₁ ω + v₂ ω) + (v₃ ω + v₄ ω); μ] ≤
      2 * (Var[fun ω ↦ v₁ ω + v₂ ω; μ] + Var[fun ω ↦ v₃ ω + v₄ ω; μ]) :=
    variance_add_le_two_mul h12 h34
  have heq : (fun ω ↦ v₁ ω + v₂ ω + v₃ ω + v₄ ω) =
      fun ω ↦ (v₁ ω + v₂ ω) + (v₃ ω + v₄ ω) := funext fun _ ↦ by ring
  rw [heq]
  linarith [variance_add_le_two_mul h1 h2, variance_add_le_two_mul h3 h4]

/-- Cauchy–Schwarz bound `(∑ j, f j)² ≤ p * ∑ j, f j ^ 2`. -/
theorem sum_sq_le_card_mul_sum_sq {p : ℕ} (f : Fin p → ℝ) :
    (∑ j : Fin p, f j) ^ 2 ≤ (p : ℝ) * ∑ j : Fin p, f j ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
    (fun _ ↦ (1 : ℝ)) f
  simpa using hcs

/-- Every row of an elliptical null array satisfies `2 ≤ n k`. -/
theorem two_n_pos {n : ℕ → ℕ} {p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) : 2 ≤ n k := by
  obtain ⟨m, hm⟩ := h.n_even k
  have := h.n_pos k
  omega

/-- `ellCoord + deltaCoord` belongs to `L⁴(P k)`. -/
theorem memLp_ell_add_delta_coord {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) (j : Fin (p k)) :
    MemLp (fun ω ↦ ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (sampleArr S u ξ k ω) j +
      deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) 4 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have h2 := two_n_pos h k
  have h4_mem : MemLp (fun ω ↦ ((1 / 3 : ℝ) * ((n k / 2 : ℕ) : ℝ)⁻¹) *
      ∑ i ∈ firstHalf (n k), obsVec S u ξ k i ω j ^ 4) 4 (P k) :=
    (MeasureTheory.memLp_finsetSum (firstHalf (n k)) fun i _ ↦
      memLp_obsVec_coord_pow_t1 h k i j (d := 4) (m := 4) (by decide) (by decide)).const_mul _
  have hcov_mem : MemLp (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j) 8 (P k) :=
    (memLp_sampleCovFirst_diag_sub_one h k j).add (memLp_const 1) |>.ae_eq
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  have hcov4 : MemLp (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j) 4 (P k) :=
    hcov_mem.mono_exponent (by norm_num)
  have hcov_sq : MemLp (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j ^ 2) 4 (P k) := by
    have hcov_sq_int : Integrable (fun ω ↦
        |sampleCovFirst (sampleArr S u ξ k ω) j j ^ 2| ^ 4) (P k) := by
      have h8 := hcov_mem.integrable_norm_pow (by decide)
      refine h8.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_pow, ← pow_mul]
    exact memLp_of_integrable_abs_pow_t1 (by decide : 0 < 4)
      ((hcov4.aestronglyMeasurable).pow 2) hcov_sq_int
  refine (h4_mem.sub hcov_sq).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [ellCoord_add_deltaCoord (P k) h2]
  simp only [sampleArr_apply]

/-- Elementary inequality `(u - v)⁴ ≤ 8 * (u⁴ + v⁴)`. -/
theorem sub_pow_four_le (u v : ℝ) : (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  have h1 : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (u ^ 2 - v ^ 2), show (u - v) ^ 4 = ((u - v) ^ 2) ^ 2 by ring]

/-- Second moment of a centered i.i.d. sample mean. -/
theorem integral_inv_card_sum_sq_eq {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace E] {X : ι → Ω → E} (hind : iIndepFun X P)
    {i₀ : ι} (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) {s : Finset ι} (hs : s.Nonempty)
    {f : E → ℝ} (hf : Measurable f) (hf2 : MemLp (fun ω ↦ f (X i₀ ω)) 2 P)
    (hf0 : ∫ ω, f (X i₀ ω) ∂P = 0) :
    ∫ ω, ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f (X i ω)) ^ 2 ∂P =
      (s.card : ℝ)⁻¹ * ∫ ω, f (X i₀ ω) ^ 2 ∂P := by
  let F : ι → Ω → ℝ := fun i ω ↦ f (X i ω)
  have hF2 (i : ι) : MemLp (F i) 2 P := ((hident i).comp hf).memLp_iff.mpr hf2
  have hF0 (i : ι) : ∫ ω, F i ω ∂P = 0 := ((hident i).comp hf).integral_eq.trans hf0
  have hsum2 : MemLp (fun ω ↦ ∑ i ∈ s, F i ω) 2 P :=
    MeasureTheory.memLp_finsetSum s fun i _ ↦ hF2 i
  have hsum0 : ∫ ω, ∑ i ∈ s, F i ω ∂P = 0 := by
    rw [MeasureTheory.integral_finsetSum s fun i _ ↦ (hF2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ hF0 i
  have hv_sum := IndepFun.variance_sum (s := s) (fun i _ ↦ hF2 i) fun i _ j _ hij ↦
    (hind.indepFun hij).comp hf hf
  rw [show (∑ i ∈ s, F i) = fun ω ↦ ∑ i ∈ s, F i ω from funext fun _ ↦ Finset.sum_apply _ _ _]
    at hv_sum
  have hvar_sum : ∫ ω, (∑ i ∈ s, F i ω) ^ 2 ∂P = (s.card : ℝ) * ∫ ω, F i₀ ω ^ 2 ∂P := by
    rw [← variance_of_integral_eq_zero hsum2.aestronglyMeasurable.aemeasurable hsum0, hv_sum]
    have hterm : ∀ i ∈ s, Var[F i; P] = ∫ ω, F i₀ ω ^ 2 ∂P := fun i _ ↦ by
      rw [variance_of_integral_eq_zero (hF2 i).aestronglyMeasurable.aemeasurable (hF0 i)]
      exact ((hident i).comp (hf.pow_const 2)).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  dsimp only [F] at hvar_sum
  have hm_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  simp_rw [mul_pow]
  rw [integral_const_mul, hvar_sum]
  field_simp [hm_ne]

private lemma cov_prod_eq_zero_of_disjoint {ι Ω E : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace E]
    {X : ι → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    {i₁ i₂ i₃ i₄ : ι} (hdisj : Disjoint ({i₁, i₂} : Finset ι) {i₃, i₄})
    {a b c d : E → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) (ha4 : MemLp (fun ω ↦ a (X i₁ ω)) 4 P)
    (hb4 : MemLp (fun ω ↦ b (X i₂ ω)) 4 P) (hc4 : MemLp (fun ω ↦ c (X i₃ ω)) 4 P)
    (hd4 : MemLp (fun ω ↦ d (X i₄ ω)) 4 P) :
    cov[fun ω ↦ a (X i₁ ω) * b (X i₂ ω), fun ω ↦ c (X i₃ ω) * d (X i₄ ω); P] = 0 := by
  let S₁ : Finset ι := {i₁, i₂}
  let S₂ : Finset ι := {i₃, i₄}
  let j₁ : S₁ := ⟨i₁, by simp [S₁]⟩
  let j₂ : S₁ := ⟨i₂, by simp [S₁]⟩
  let j₃ : S₂ := ⟨i₃, by simp [S₂]⟩
  let j₄ : S₂ := ⟨i₄, by simp [S₂]⟩
  have hφ₁ : Measurable (fun y : S₁ → E ↦ a (y j₁) * b (y j₂)) :=
    (ha.comp (measurable_pi_apply j₁)).mul (hb.comp (measurable_pi_apply j₂))
  have hφ₂ : Measurable (fun y : S₂ → E ↦ c (y j₃) * d (y j₄)) :=
    (hc.comp (measurable_pi_apply j₃)).mul (hd.comp (measurable_pi_apply j₄))
  have hi : (fun ω ↦ a (X i₁ ω) * b (X i₂ ω)) ⟂ᵢ[P] (fun ω ↦ c (X i₃ ω) * d (X i₄ ω)) :=
    (hind.indepFun_finset₀ S₁ S₂ hdisj hX).comp hφ₁ hφ₂
  exact hi.covariance_eq_zero (memLp_two_mul_of_memLp_four ha4 hb4)
    (memLp_two_mul_of_memLp_four hc4 hd4)

private lemma cov_prod_eq_zero_of_not_mem_fst {ι Ω E : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {X : ι → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    {i₁ i₂ i₃ i₄ : ι} (hnot : i₁ ∉ ({i₂, i₃, i₄} : Finset ι))
    {a b c d : E → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) (ha4 : MemLp (fun ω ↦ a (X i₁ ω)) 4 P)
    (hb4 : MemLp (fun ω ↦ b (X i₂ ω)) 4 P) (hc4 : MemLp (fun ω ↦ c (X i₃ ω)) 4 P)
    (hd4 : MemLp (fun ω ↦ d (X i₄ ω)) 4 P) (ha0 : ∫ ω, a (X i₁ ω) ∂P = 0) :
    cov[fun ω ↦ a (X i₁ ω) * b (X i₂ ω), fun ω ↦ c (X i₃ ω) * d (X i₄ ω); P] = 0 := by
  let S₁ : Finset ι := {i₁}
  let S₂ : Finset ι := {i₂, i₃, i₄}
  let j₁ : S₁ := ⟨i₁, Finset.mem_singleton_self i₁⟩
  let j₂ : S₂ := ⟨i₂, by simp [S₂]⟩
  let j₃ : S₂ := ⟨i₃, by simp [S₂]⟩
  let j₄ : S₂ := ⟨i₄, by simp [S₂]⟩
  have hindS := hind.indepFun_finset₀ S₁ S₂ (Finset.disjoint_singleton_left.mpr hnot) hX
  have hφ₁ : Measurable (fun y : S₁ → E ↦ a (y j₁)) := ha.comp (measurable_pi_apply j₁)
  have hφ₂ : Measurable (fun y : S₂ → E ↦ b (y j₂)) := hb.comp (measurable_pi_apply j₂)
  have hφ₃ : Measurable (fun y : S₂ → E ↦ b (y j₂) * (c (y j₃) * d (y j₄))) :=
    (hb.comp (measurable_pi_apply j₂)).mul
      ((hc.comp (measurable_pi_apply j₃)).mul (hd.comp (measurable_pi_apply j₄)))
  have hi12 : (fun ω ↦ a (X i₁ ω)) ⟂ᵢ[P] (fun ω ↦ b (X i₂ ω)) := hindS.comp hφ₁ hφ₂
  have hi13 : (fun ω ↦ a (X i₁ ω)) ⟂ᵢ[P]
      (fun ω ↦ b (X i₂ ω) * (c (X i₃ ω) * d (X i₄ ω))) := hindS.comp hφ₁ hφ₃
  have hab_mem := memLp_two_mul_of_memLp_four ha4 hb4
  have hcd_mem := memLp_two_mul_of_memLp_four hc4 hd4
  have he12 : ∫ ω, a (X i₁ ω) * b (X i₂ ω) ∂P = 0 := by
    rw [hi12.integral_fun_mul_eq_mul_integral ha4.aestronglyMeasurable hb4.aestronglyMeasurable,
      ha0, zero_mul]
  have he1234 : ∫ ω, (a (X i₁ ω) * b (X i₂ ω)) * (c (X i₃ ω) * d (X i₄ ω)) ∂P = 0 := by
    have hassoc : (fun ω ↦ (a (X i₁ ω) * b (X i₂ ω)) * (c (X i₃ ω) * d (X i₄ ω))) =
        fun ω ↦ a (X i₁ ω) * (b (X i₂ ω) * (c (X i₃ ω) * d (X i₄ ω))) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [hassoc, hi13.integral_fun_mul_eq_mul_integral ha4.aestronglyMeasurable
      (hb4.aestronglyMeasurable.mul hcd_mem.aestronglyMeasurable), ha0, zero_mul]
  rw [covariance_eq_sub hab_mem hcd_mem]
  dsimp only [Pi.mul_apply]
  rw [he1234, he12, zero_mul, sub_self]

private lemma cov_prod_eq_mul_cov {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace E] {X : ι → Ω → E}
    (hind : iIndepFun X P) {i₀ i₁ i₂ : ι} (hident1 : IdentDistrib (X i₁) (X i₀) P P)
    (hident2 : IdentDistrib (X i₂) (X i₀) P P) (hne : i₁ ≠ i₂)
    {a b c d : E → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) (ha4 : MemLp (fun ω ↦ a (X i₀ ω)) 4 P)
    (hb4 : MemLp (fun ω ↦ b (X i₀ ω)) 4 P) (hc4 : MemLp (fun ω ↦ c (X i₀ ω)) 4 P)
    (hd4 : MemLp (fun ω ↦ d (X i₀ ω)) 4 P) (ha0 : ∫ ω, a (X i₀ ω) ∂P = 0)
    (hb0 : ∫ ω, b (X i₀ ω) ∂P = 0) (hc0 : ∫ ω, c (X i₀ ω) ∂P = 0)
    (hd0 : ∫ ω, d (X i₀ ω) ∂P = 0) :
    cov[fun ω ↦ a (X i₁ ω) * b (X i₂ ω), fun ω ↦ c (X i₁ ω) * d (X i₂ ω); P] =
      cov[fun ω ↦ a (X i₀ ω), fun ω ↦ c (X i₀ ω); P] *
        cov[fun ω ↦ b (X i₀ ω), fun ω ↦ d (X i₀ ω); P] := by
  have ha1 : MemLp (fun ω ↦ a (X i₁ ω)) 4 P := (hident1.comp ha).memLp_iff.mpr ha4
  have hc1 : MemLp (fun ω ↦ c (X i₁ ω)) 4 P := (hident1.comp hc).memLp_iff.mpr hc4
  have hb2 : MemLp (fun ω ↦ b (X i₂ ω)) 4 P := (hident2.comp hb).memLp_iff.mpr hb4
  have hd2 : MemLp (fun ω ↦ d (X i₂ ω)) 4 P := (hident2.comp hd).memLp_iff.mpr hd4
  have ha1_0 : ∫ ω, a (X i₁ ω) ∂P = 0 := (hident1.comp ha).integral_eq.trans ha0
  have hc1_0 : ∫ ω, c (X i₁ ω) ∂P = 0 := (hident1.comp hc).integral_eq.trans hc0
  have hi := hind.indepFun hne
  have he_ab : ∫ ω, a (X i₁ ω) * b (X i₂ ω) ∂P = 0 := by
    have hmul := (hi.comp ha hb).integral_fun_mul_eq_mul_integral ha1.aestronglyMeasurable
      hb2.aestronglyMeasurable
    dsimp only [Function.comp_apply] at hmul
    rw [hmul, ha1_0, zero_mul]
  have he_cd : ∫ ω, c (X i₁ ω) * d (X i₂ ω) ∂P = 0 := by
    have hmul := (hi.comp hc hd).integral_fun_mul_eq_mul_integral hc1.aestronglyMeasurable
      hd2.aestronglyMeasurable
    dsimp only [Function.comp_apply] at hmul
    rw [hmul, hc1_0, zero_mul]
  have hprod_eq : (fun ω ↦ (a (X i₁ ω) * b (X i₂ ω)) * (c (X i₁ ω) * d (X i₂ ω))) =
      fun ω ↦ (a (X i₁ ω) * c (X i₁ ω)) * (b (X i₂ ω) * d (X i₂ ω)) := funext fun _ ↦ by ring
  rw [covariance_eq_sub (memLp_two_mul_of_memLp_four ha1 hb2) (memLp_two_mul_of_memLp_four hc1 hd2)]
  dsimp only [Pi.mul_apply]
  rw [he_ab, he_cd, mul_zero, sub_zero]
  have he_ac : ∫ ω, a (X i₁ ω) * c (X i₁ ω) ∂P = ∫ ω, a (X i₀ ω) * c (X i₀ ω) ∂P :=
    (hident1.comp (ha.mul hc)).integral_eq
  have he_bd : ∫ ω, b (X i₂ ω) * d (X i₂ ω) ∂P = ∫ ω, b (X i₀ ω) * d (X i₀ ω) ∂P :=
    (hident2.comp (hb.mul hd)).integral_eq
  have hmul_prod := (hi.comp (ha.mul hc) (hb.mul hd)).integral_fun_mul_eq_mul_integral
    (memLp_two_mul_of_memLp_four ha1 hc1).aestronglyMeasurable
    (memLp_two_mul_of_memLp_four hb2 hd2).aestronglyMeasurable
  dsimp only [Function.comp_apply, Pi.mul_apply] at hmul_prod
  rw [hprod_eq, hmul_prod, he_ac, he_bd,
    covariance_eq_sub (ha4.mono_exponent (by norm_num)) (hc4.mono_exponent (by norm_num)),
    covariance_eq_sub (hb4.mono_exponent (by norm_num)) (hd4.mono_exponent (by norm_num))]
  dsimp only [Pi.mul_apply]
  rw [ha0, hc0, hb0, hd0, zero_mul, sub_zero, sub_zero]

private lemma cov_prod_diag_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u₁ v₁ u₂ v₂ : Ω → ℝ}
    (hu₁ : MemLp u₁ 4 P) (hv₁ : MemLp v₁ 4 P) (hu₂ : MemLp u₂ 4 P) (hv₂ : MemLp v₂ 4 P)
    {M : ℝ} (h1 : ∫ ω, u₁ ω ^ 4 ∂P ≤ M) (h2 : ∫ ω, v₁ ω ^ 4 ∂P ≤ M)
    (h3 : ∫ ω, u₂ ω ^ 4 ∂P ≤ M) (h4 : ∫ ω, v₂ ω ^ 4 ∂P ≤ M) :
    cov[fun ω ↦ u₁ ω * v₁ ω, fun ω ↦ u₂ ω * v₂ ω; P] ≤ M := by
  have hvar_sub : 0 ≤ Var[fun ω ↦ (u₁ ω * v₁ ω) - (u₂ ω * v₂ ω); P] := variance_nonneg _ _
  rw [variance_fun_sub (memLp_two_mul_of_memLp_four hu₁ hv₁)
    (memLp_two_mul_of_memLp_four hu₂ hv₂)] at hvar_sub
  have hvar_le {a b : Ω → ℝ} (ha : MemLp a 4 P) (hb : MemLp b 4 P)
      (haM : ∫ ω, a ω ^ 4 ∂P ≤ M) (hbM : ∫ ω, b ω ^ 4 ∂P ≤ M) :
      Var[fun ω ↦ a ω * b ω; P] ≤ M := by
    have hab2 := memLp_two_mul_of_memLp_four ha hb
    have h4 {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ f ω ^ 4) P :=
      (hf.integrable_norm_pow (by decide)).mono' (hf.aestronglyMeasurable.pow 4)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    have hadd : Integrable (fun ω ↦ (a ω ^ 4 + b ω ^ 4) / 2) P := by
      simpa only [Pi.add_apply] using ((h4 ha).add (h4 hb)).div_const 2
    have hle := integral_mono hab2.integrable_sq hadd fun ω ↦ by
      dsimp only [Pi.pow_apply]; nlinarith [sq_nonneg (a ω ^ 2 - b ω ^ 2)]
    have hadd_eq : ∫ ω, (a ω ^ 4 + b ω ^ 4) / 2 ∂P =
        ((∫ ω, a ω ^ 4 ∂P) + ∫ ω, b ω ^ 4 ∂P) / 2 := by
      rw [integral_div, integral_add (h4 ha) (h4 hb)]
    rw [hadd_eq] at hle
    rw [variance_eq_sub hab2]
    dsimp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω, a ω * b ω ∂P)]
  linarith [hvar_le hu₁ hv₁ h1 h2, hvar_le hu₂ hv₂ h3 h4]

private lemma sum_four_eq_diag_add_off {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι × ι × ι × ι → ℝ)
    (hdisj : ∀ i₁ i₂ i₃ i₄, Disjoint ({i₁, i₂} : Finset ι) {i₃, i₄} → c (i₁, i₂, i₃, i₄) = 0)
    (hiso1 : ∀ i₁ i₂ i₃ i₄, i₁ ∉ ({i₂, i₃, i₄} : Finset ι) → c (i₁, i₂, i₃, i₄) = 0)
    (hiso2 : ∀ i₁ i₂ i₃ i₄, i₂ ∉ ({i₁, i₃, i₄} : Finset ι) → c (i₁, i₂, i₃, i₄) = 0)
    (hiso3 : ∀ i₁ i₂ i₃ i₄, i₃ ∉ ({i₁, i₂, i₄} : Finset ι) → c (i₁, i₂, i₃, i₄) = 0)
    (hiso4 : ∀ i₁ i₂ i₃ i₄, i₄ ∉ ({i₁, i₂, i₃} : Finset ι) → c (i₁, i₂, i₃, i₄) = 0) :
    ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s, c (i₁, i₂, i₃, i₄) =
      (∑ i ∈ s, c (i, i, i, i)) +
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, if i₁ = i₂ then 0 else c (i₁, i₂, i₁, i₂) + c (i₁, i₂, i₂, i₁) := by
  have hinner (i₁ i₂ : ι) (hi1 : i₁ ∈ s) (hi2 : i₂ ∈ s) :
      (∑ i₃ ∈ s, ∑ i₄ ∈ s, c (i₁, i₂, i₃, i₄)) =
        if i₁ = i₂ then c (i₁, i₁, i₁, i₁) else c (i₁, i₂, i₁, i₂) + c (i₁, i₂, i₂, i₁) := by
    by_cases h12 : i₁ = i₂
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h12 h), h12]
      rw [Finset.sum_eq_single i₂
        (fun i₃ _ h3 ↦ Finset.sum_eq_zero fun i₄ _ ↦ by
          by_cases h4 : i₄ = i₂
          · rw [h4]
            exact hiso3 i₂ i₂ i₃ i₂ (by
              simp only [Finset.mem_singleton, Finset.insert_eq_of_mem]; exact h3)
          · exact hdisj i₂ i₂ i₃ i₄ (Finset.disjoint_left.mpr fun x hx hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hx hy
              rw [hx] at hy; rcases hy with rfl | rfl <;> contradiction))
        (fun hn ↦ absurd hi2 hn)]
      exact Finset.sum_eq_single i₂ (fun i₄ _ h4 ↦ hiso4 i₂ i₂ i₂ i₄ (by
        simp only [Finset.mem_singleton, Finset.insert_eq_of_mem]; exact h4))
        (fun hn ↦ absurd hi2 hn)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h12)]
      rw [Finset.sum_eq_add i₁ i₂ h12
        (fun i₃ _ h3 ↦ Finset.sum_eq_zero fun i₄ _ ↦ by
          by_cases h43 : i₄ = i₃
          · rw [h43]; exact hdisj i₁ i₂ i₃ i₃ (Finset.disjoint_left.mpr fun x hx hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hx hy
              rw [hy] at hx; rcases hx with rfl | rfl <;> [exact h3.1 rfl; exact h3.2 rfl])
          · exact hiso3 i₁ i₂ i₃ i₄ (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h3.1, h3.2, Ne.symm h43⟩))
        (fun hn ↦ absurd hi1 hn) (fun hn ↦ absurd hi2 hn)]
      congr 1
      · refine Finset.sum_eq_single i₂ (fun i₄ _ h42 ↦ ?_) (fun hn ↦ absurd hi2 hn)
        by_cases h41 : i₄ = i₁
        · rw [h41]
          exact hiso2 i₁ i₂ i₁ i₁ (by
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem]; exact Ne.symm h12)
        · exact hiso4 i₁ i₂ i₁ i₄ (by simp [h41, h42])
      · refine Finset.sum_eq_single i₁ (fun i₄ _ h41 ↦ ?_) (fun hn ↦ absurd hi1 hn)
        by_cases h42 : i₄ = i₂
        · rw [h42]
          exact hiso1 i₁ i₂ i₂ i₂ (by
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem]; exact h12)
        · exact hiso4 i₁ i₂ i₂ i₄ (by simp [h41, h42])
  calc ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s, c (i₁, i₂, i₃, i₄)
      = ∑ i₁ ∈ s, ∑ i₂ ∈ s, ((if i₂ = i₁ then c (i₁, i₁, i₁, i₁) else 0) +
          if i₁ = i₂ then 0 else c (i₁, i₂, i₁, i₂) + c (i₁, i₂, i₂, i₁)) :=
        Finset.sum_congr rfl fun i₁ hi1 ↦ Finset.sum_congr rfl fun i₂ hi2 ↦ by
          rw [hinner i₁ i₂ hi1 hi2]; by_cases h12 : i₁ = i₂ <;> simp [h12, eq_comm]
    _ = (∑ i ∈ s, c (i, i, i, i)) + ∑ i₁ ∈ s, ∑ i₂ ∈ s,
          if i₁ = i₂ then 0 else c (i₁, i₂, i₁, i₂) + c (i₁, i₂, i₂, i₁) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i₁ hi1 ↦ ?_
        rw [Finset.sum_ite_eq' s i₁ (fun _ ↦ c (i₁, i₁, i₁, i₁)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)]

private lemma variance_sum_mul_sum_indep_le {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace E] {X : ι → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P) {i₀ : ι}
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (s : Finset ι) {p : ℕ}
    (f₀ g₀ : Fin p → E → ℝ) (hf₀ : ∀ j, Measurable (f₀ j)) (hg₀ : ∀ j, Measurable (g₀ j))
    (hf4 : ∀ j, MemLp (fun ω ↦ f₀ j (X i₀ ω)) 4 P)
    (hg4 : ∀ j, MemLp (fun ω ↦ g₀ j (X i₀ ω)) 4 P)
    (hf0 : ∀ j, ∫ ω, f₀ j (X i₀ ω) ∂P = 0) (hg0 : ∀ j, ∫ ω, g₀ j (X i₀ ω) ∂P = 0)
    {M : ℝ} (hM : ∀ j, ∫ ω, f₀ j (X i₀ ω) ^ 4 ∂P ≤ M ∧ ∫ ω, g₀ j (X i₀ ω) ^ 4 ∂P ≤ M) :
    Var[fun ω ↦ ∑ j : Fin p, (∑ i₁ ∈ s, f₀ j (X i₁ ω)) * (∑ i₂ ∈ s, g₀ j (X i₂ ω)); P] ≤
      (s.card : ℝ) ^ 2 * ∑ j : Fin p, ∑ l : Fin p,
        (|cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P] *
            cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P]| +
          |cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P] *
            cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P]|) +
      M * (s.card : ℝ) * (p : ℝ) ^ 2 := by
  classical
  let F : ι → Fin p → Ω → ℝ := fun i j ω ↦ f₀ j (X i ω)
  let G : ι → Fin p → Ω → ℝ := fun i j ω ↦ g₀ j (X i ω)
  have hF4 (i : ι) (j : Fin p) : MemLp (F i j) 4 P :=
    ((hident i).comp (hf₀ j)).memLp_iff.mpr (hf4 j)
  have hG4 (i : ι) (j : Fin p) : MemLp (G i j) 4 P :=
    ((hident i).comp (hg₀ j)).memLp_iff.mpr (hg4 j)
  have hF0 (i : ι) (j : Fin p) : ∫ ω, F i j ω ∂P = 0 :=
    ((hident i).comp (hf₀ j)).integral_eq.trans (hf0 j)
  have hG0 (i : ι) (j : Fin p) : ∫ ω, G i j ω ∂P = 0 :=
    ((hident i).comp (hg₀ j)).integral_eq.trans (hg0 j)
  let Z : Fin p × ι × ι → Ω → ℝ := fun t ω ↦ F t.2.1 t.1 ω * G t.2.2 t.1 ω
  have hZ2 (t : Fin p × ι × ι) : MemLp (Z t) 2 P :=
    memLp_two_mul_of_memLp_four (hF4 t.2.1 t.1) (hG4 t.2.2 t.1)
  let idxSet : Finset (Fin p × ι × ι) := Finset.univ ×ˢ (s ×ˢ s)
  have hsum_eq : (fun ω ↦ ∑ j : Fin p, (∑ i₁ ∈ s, F i₁ j ω) * (∑ i₂ ∈ s, G i₂ j ω)) =
      fun ω ↦ ∑ t : idxSet, Z t.1 ω := funext fun ω ↦ by
    simp only [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_coe_sort idxSet (fun t ↦ Z t ω)]
    simp only [idxSet, Finset.sum_product, Z]
  rw [hsum_eq, variance_fun_sum (X := fun t : idxSet ↦ Z t.1) (fun t ↦ hZ2 t.1)]
  have hreidx1 : (∑ t₁ : idxSet, ∑ t₂ : idxSet, cov[Z t₁.1, Z t₂.1; P]) =
      ∑ t₁ ∈ idxSet, ∑ t₂ ∈ idxSet, cov[Z t₁, Z t₂; P] := by
    rw [Finset.sum_coe_sort idxSet (fun t₁ ↦ ∑ t₂ : idxSet, cov[Z t₁, Z t₂.1; P])]
    exact Finset.sum_congr rfl fun t₁ _ ↦
      Finset.sum_coe_sort idxSet (fun t₂ ↦ cov[Z t₁, Z t₂; P])
  rw [hreidx1]
  have hreidx : ∑ t₁ ∈ idxSet, ∑ t₂ ∈ idxSet, cov[Z t₁, Z t₂; P] =
      ∑ j : Fin p, ∑ l : Fin p, ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s,
        cov[fun ω ↦ F i₁ j ω * G i₂ j ω, fun ω ↦ F i₃ l ω * G i₄ l ω; P] := by
    simp only [idxSet, Finset.sum_product, Z]
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hreidx]
  have hterm (j l : Fin p) :
      (∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s,
        cov[fun ω ↦ F i₁ j ω * G i₂ j ω, fun ω ↦ F i₃ l ω * G i₄ l ω; P]) ≤
      (s.card : ℝ) ^ 2 * (|cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P] *
          cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P]| +
        |cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P] *
          cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P]|) + M * (s.card : ℝ) := by
    let c : ι × ι × ι × ι → ℝ := fun x ↦
      cov[fun ω ↦ F x.1 j ω * G x.2.1 j ω, fun ω ↦ F x.2.2.1 l ω * G x.2.2.2 l ω; P]
    have hsplit := sum_four_eq_diag_add_off s c
      (fun i₁ i₂ i₃ i₄ hd ↦ cov_prod_eq_zero_of_disjoint hX hind hd (hf₀ j) (hg₀ j) (hf₀ l)
        (hg₀ l) (hF4 i₁ j) (hG4 i₂ j) (hF4 i₃ l) (hG4 i₄ l))
      (fun i₁ i₂ i₃ i₄ hn ↦ cov_prod_eq_zero_of_not_mem_fst hX hind hn (hf₀ j) (hg₀ j) (hf₀ l)
        (hg₀ l) (hF4 i₁ j) (hG4 i₂ j) (hF4 i₃ l) (hG4 i₄ l) (hF0 i₁ j))
      (fun i₁ i₂ i₃ i₄ hn ↦ by
        simp only [c, mul_comm (F i₁ j _) (G i₂ j _)]
        exact cov_prod_eq_zero_of_not_mem_fst hX hind hn (hg₀ j) (hf₀ j) (hf₀ l) (hg₀ l)
          (hG4 i₂ j) (hF4 i₁ j) (hF4 i₃ l) (hG4 i₄ l) (hG0 i₂ j))
      (fun i₁ i₂ i₃ i₄ hn ↦ by
        simp only [c]; rw [covariance_comm]
        have hn' : i₃ ∉ ({i₄, i₁, i₂} : Finset ι) := fun hm ↦ hn (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
        exact cov_prod_eq_zero_of_not_mem_fst hX hind hn' (hf₀ l) (hg₀ l) (hf₀ j) (hg₀ j)
          (hF4 i₃ l) (hG4 i₄ l) (hF4 i₁ j) (hG4 i₂ j) (hF0 i₃ l))
      (fun i₁ i₂ i₃ i₄ hn ↦ by
        simp only [c]; rw [covariance_comm]; simp only [mul_comm (F i₃ l _) (G i₄ l _)]
        have hn' : i₄ ∉ ({i₃, i₁, i₂} : Finset ι) := fun hm ↦ hn (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
        exact cov_prod_eq_zero_of_not_mem_fst hX hind hn' (hg₀ l) (hf₀ l) (hf₀ j) (hg₀ j)
          (hG4 i₄ l) (hF4 i₃ l) (hF4 i₁ j) (hG4 i₂ j) (hG0 i₄ l))
    change ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s, c (i₁, i₂, i₃, i₄) ≤ _
    rw [hsplit]
    have hD_le : ∑ i ∈ s, c (i, i, i, i) ≤ M * (s.card : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ cov_prod_diag_le (hF4 i j) (hG4 i j) (hF4 i l) (hG4 i l)
        (((hident i).comp ((hf₀ j).pow_const 4)).integral_eq.le.trans (hM j).1)
        (((hident i).comp ((hg₀ j).pow_const 4)).integral_eq.le.trans (hM j).2)
        (((hident i).comp ((hf₀ l).pow_const 4)).integral_eq.le.trans (hM l).1)
        (((hident i).comp ((hg₀ l).pow_const 4)).integral_eq.le.trans (hM l).2)).trans_eq
        (by simp [nsmul_eq_mul, mul_comm])
    let Mjl : ℝ :=
      |cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P] *
          cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P]| +
        |cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P] *
          cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P]|
    have hpair (i₁ i₂ : ι) :
        (if i₁ = i₂ then 0 else c (i₁, i₂, i₁, i₂) + c (i₁, i₂, i₂, i₁)) ≤ Mjl := by
      split_ifs with h12
      · positivity
      · have hc1 : c (i₁, i₂, i₁, i₂) =
            cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P] *
              cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P] :=
          cov_prod_eq_mul_cov hind (hident i₁) (hident i₂) h12 (hf₀ j) (hg₀ j) (hf₀ l) (hg₀ l)
            (hf4 j) (hg4 j) (hf4 l) (hg4 l) (hf0 j) (hg0 j) (hf0 l) (hg0 l)
        have hc2 : c (i₁, i₂, i₂, i₁) =
            cov[fun ω ↦ f₀ j (X i₀ ω), fun ω ↦ g₀ l (X i₀ ω); P] *
              cov[fun ω ↦ g₀ j (X i₀ ω), fun ω ↦ f₀ l (X i₀ ω); P] := by
          simp only [c, mul_comm (F i₂ l _) (G i₁ l _)]
          exact cov_prod_eq_mul_cov hind (hident i₁) (hident i₂) h12 (hf₀ j) (hg₀ j) (hg₀ l)
            (hf₀ l) (hf4 j) (hg4 j) (hg4 l) (hf4 l) (hf0 j) (hg0 j) (hg0 l) (hf0 l)
        rw [hc1, hc2]; exact add_le_add (le_abs_self _) (le_abs_self _)
    have hP_le : ∑ i₁ ∈ s, ∑ i₂ ∈ s,
        (if i₁ = i₂ then 0 else c (i₁, i₂, i₁, i₂) + c (i₁, i₂, i₂, i₁)) ≤
        (s.card : ℝ) ^ 2 * Mjl :=
      (Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ hpair i₁ i₂).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, sq]; ring)
    change _ ≤ (s.card : ℝ) ^ 2 * Mjl + M * (s.card : ℝ)
    linarith
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hterm j l).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Asymptotic ratio bounds relating `p k` and `(n k / 2 : ℕ)`. -/
theorem firstHalf_card_real_eq_and_p_div_le {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ k in atTop,
      ((n k / 2 : ℕ) : ℝ) = (n k : ℝ) / 2 ∧
        0 < ((n k / 2 : ℕ) : ℝ) ∧
        c₁ * (n k : ℝ) ≤ (p k : ℝ) ∧ (p k : ℝ) ≤ c₂ * (n k : ℝ) ∧
        (p k : ℝ) / ((n k / 2 : ℕ) : ℝ) ≤ 2 * c₂ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  refine ⟨c₁, hc₁, c₂, hc₂, hp_ev.mono fun k ⟨hk1, hk2⟩ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hm_eq : ((n k / 2 : ℕ) : ℝ) = (n k : ℝ) / 2 := by
    obtain ⟨m, hm⟩ := h.n_even k; simp [hm, ← two_mul]
  have hm_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := by rw [hm_eq]; positivity
  refine ⟨hm_eq, hm_pos, hk1, hk2, ?_⟩
  rw [hm_eq, div_div_eq_mul_div, mul_comm, div_le_iff₀ hn_pos]; linarith

private lemma tendsto_l2_sum_cov_ratio_zero {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ)
    {a b : ℕ → ℝ} (ha : ∃ A : ℝ, ∀ᶠ k in atTop, |a k| ≤ A)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k ↦ (∑ j : Fin (p k), ∑ l : Fin (p k),
      (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)))) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := ha
  have hA_nn : 0 ≤ A := by obtain ⟨k, hk⟩ := hA.exists; exact (abs_nonneg (a k)).trans hk
  have hp_inf : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := by
    obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
    exact tendsto_atTop_mono' atTop (hp_ev.mono fun _ hk ↦ hk.1)
      ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop hc₁)
  have hlim : Tendsto (fun k ↦ A / √(p k : ℝ) + |b k|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ A / √(p k : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        (tendsto_const_nhds (x := A)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hp_inf))
    simpa using h1.add hb.abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
      fun _ _ ↦ add_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (matEntryL4Pow_nonneg _))) ?_
  filter_upwards [hA] with k hk_a
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hp_le := card_le_matEntryL4Pow_corrMatrix (S k)
  have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) := lt_of_lt_of_le hp_pos hp_le
  have hsum_eq : (∑ j : Fin (p k), ∑ l : Fin (p k), (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) =
      |a k| * matEntryL2Sq (corrMatrix (S k)) + (p k : ℝ) ^ 2 * |b k| := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← matEntryL2Sq_def]; ring
  rw [hsum_eq, add_div]
  have hterm1 : |a k| * matEntryL2Sq (corrMatrix (S k)) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k))) ≤ A / √(p k : ℝ) := by
    calc |a k| * matEntryL2Sq (corrMatrix (S k)) /
          ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)))
        ≤ A * matEntryL2Sq (corrMatrix (S k)) /
            ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k))) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hk_a (matEntryL2Sq_nonneg _)) (by positivity)
      _ ≤ A * (√(p k : ℝ) * matEntryL4Pow (corrMatrix (S k))) /
            ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k))) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow (S k)) hA_nn)
            (by positivity)
      _ = A / √(p k : ℝ) := by
          field_simp [hp_pos.ne', hL4_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
          rw [Real.sq_sqrt hp_pos.le]
  have hterm2 : (p k : ℝ) ^ 2 * |b k| / ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k))) ≤ |b k| := by
    rw [div_le_iff₀ (mul_pos hp_pos hL4_pos)]
    calc (p k : ℝ) ^ 2 * |b k| = |b k| * ((p k : ℝ) * (p k : ℝ)) := by ring
      _ ≤ |b k| * ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_le hp_pos.le) (abs_nonneg _)
  exact add_le_add hterm1 hterm2

private lemma tendsto_inv_half_sq_sum_cov_div_sigmaSq1 {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ)
    {a b : ℕ → ℝ} (ha : ∃ A : ℝ, ∀ᶠ k in atTop, |a k| ≤ A) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k ↦ ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 2 * (∑ j : Fin (p k), ∑ l : Fin (p k),
      (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) / sigmaSq1 (S k)) atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := firstHalf_card_real_eq_and_p_div_le h
  have hlim := ((tendsto_l2_sum_cov_ratio_zero h ha hb).const_mul (3 / 8 * (2 * c₂) ^ 2))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (abs_nonneg _))) (sigmaSq1_nonneg _)) ?_
  filter_upwards [hp_ev] with k ⟨_, hm_pos, _, _, hratio_le⟩
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
    lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
  have heq : ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 2 * (∑ j : Fin (p k), ∑ l : Fin (p k),
      (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) / sigmaSq1 (S k) =
      (3 / 8 * ((p k : ℝ) / ((n k / 2 : ℕ) : ℝ)) ^ 2) * ((∑ j : Fin (p k), ∑ l : Fin (p k),
        (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) /
        ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)))) := by
    rw [sigmaSq1_def]; field_simp [hm_pos.ne', hp_pos.ne', hL4_pos.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hratio_le 2) (by norm_num))
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (abs_nonneg _)) (by positivity))

private lemma tendsto_inv_half_cubed_mul_p_sq_div_sigmaSq1 {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun k ↦ ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 3 * (M * (p k : ℝ) ^ 2) / sigmaSq1 (S k))
      atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := firstHalf_card_real_eq_and_p_div_le h
  have hm_tend : Tendsto (fun k ↦ ((n k / 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' atTop
      (Eventually.of_forall fun k ↦ by
        obtain ⟨m, hm⟩ := h.n_even k
        have h1 : (n k : ℝ) / 2 ≤ ((n k / 2 : ℕ) : ℝ) := by simp [hm, ← two_mul]
        exact h1)
      ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).atTop_div_const two_pos))
  have hlim := hm_tend.const_mul (3 * M / 8 * (2 * c₂) ^ 2)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ div_nonneg (mul_nonneg (by positivity)
      (mul_nonneg hM (sq_nonneg _))) (sigmaSq1_nonneg _)) ?_
  filter_upwards [hp_ev] with k ⟨_, hm_pos, _, _, hratio_le⟩
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hp_le := card_le_matEntryL4Pow_corrMatrix (S k)
  have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) := lt_of_lt_of_le hp_pos hp_le
  have heq : ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 3 * (M * (p k : ℝ) ^ 2) / sigmaSq1 (S k) =
      (3 * M / 8 * ((p k : ℝ) / ((n k / 2 : ℕ) : ℝ)) ^ 2) *
        ((p k : ℝ) / matEntryL4Pow (corrMatrix (S k))) * ((n k / 2 : ℕ) : ℝ)⁻¹ := by
    rw [sigmaSq1_def]; field_simp [hm_pos.ne', hp_pos.ne', hL4_pos.ne']
  rw [heq]
  have h1 : 3 * M / 8 * ((p k : ℝ) / ((n k / 2 : ℕ) : ℝ)) ^ 2 ≤ 3 * M / 8 * (2 * c₂) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_le 2) (by positivity)
  have h2 : (p k : ℝ) / matEntryL4Pow (corrMatrix (S k)) ≤ 1 := (div_le_one hL4_pos).mpr hp_le
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul h1 h2 (div_nonneg hp_pos.le hL4_pos.le) (by positivity)).trans_eq (mul_one _))
    (inv_nonneg.mpr hm_pos.le)

/-- Asymptotic vanishing of scaled variance of bilinear first-half coordinate sums over
`σ_{n,1}²`. -/
theorem tendsto_inv_half_pow_four_mul_var_sum_mul_div_sigmaSq1
    {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (f₀ g₀ : ∀ k, Fin (p k) → EuclideanSpace ℝ (Fin (p k)) → ℝ)
    (hf₀ : ∀ k j, Measurable (f₀ k j)) (hg₀ : ∀ k j, Measurable (g₀ k j))
    (hf4 : ∀ k j, MemLp (fun ω ↦ f₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)) 4 (P k))
    (hg4 : ∀ k j, MemLp (fun ω ↦ g₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)) 4 (P k))
    (hf0 : ∀ k j, ∫ ω, f₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ∂P k = 0)
    (hg0 : ∀ k j, ∫ ω, g₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ∂P k = 0)
    {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hM_ev : ∀ᶠ k in atTop, ∀ j : Fin (p k),
      ∫ ω, f₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k ≤ M ∧
        ∫ ω, g₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k ≤ M)
    {a b : ℕ → ℝ} (ha : ∃ A : ℝ, ∀ᶠ k in atTop, |a k| ≤ A) (hb : Tendsto b atTop (𝓝 0))
    (hcov_ev : ∀ᶠ k in atTop, ∀ j l : Fin (p k),
      |cov[fun ω ↦ f₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ f₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
        cov[fun ω ↦ g₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ g₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]| +
      |cov[fun ω ↦ f₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ g₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
        cov[fun ω ↦ g₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ f₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]| ≤
      |a k| * corrMatrix (S k) j l ^ 2 + |b k|) :
    Tendsto (fun k ↦ c * ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 4 *
      Var[fun ω ↦ ∑ j : Fin (p k),
        (∑ i₁ ∈ firstHalf (n k), f₀ k j (obsVec S u ξ k i₁ ω)) *
          (∑ i₂ ∈ firstHalf (n k), g₀ k j (obsVec S u ξ k i₂ ω)); P k] / sigmaSq1 (S k))
      atTop (𝓝 0) := by
  have hlim := ((tendsto_inv_half_sq_sum_cov_div_sigmaSq1 h ha hb).const_mul c).add
    ((tendsto_inv_half_cubed_mul_p_sq_div_sigmaSq1 h hM).const_mul c)
  simp only [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ div_nonneg (mul_nonneg (mul_nonneg hc (by positivity))
      (variance_nonneg _ _)) (sigmaSq1_nonneg _)) ?_
  filter_upwards [hM_ev, hcov_ev] with k hk_M hk_cov
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hm_pos : 0 < n k / 2 := by obtain ⟨m, hm⟩ := h.n_even k; have := h.n_pos k; omega
  have hm_ne : ((n k / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsig_pos : 0 < sigmaSq1 (S k) := by
    have := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k); linarith
  have hvar := variance_sum_mul_sum_indep_le (h.aemeasurable_obsVec k) (h.iIndepFun_obsVec k)
    (h.identDistrib_obsVec k) (firstHalf (n k)) (f₀ k) (g₀ k) (hf₀ k) (hg₀ k) (hf4 k) (hg4 k)
    (hf0 k) (hg0 k) hk_M
  rw [firstHalf_card] at hvar
  have hsum_le :
      (∑ j : Fin (p k), ∑ l : Fin (p k),
        (|cov[fun ω ↦ f₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
            fun ω ↦ f₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
          cov[fun ω ↦ g₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
            fun ω ↦ g₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]| +
        |cov[fun ω ↦ f₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
            fun ω ↦ g₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
          cov[fun ω ↦ g₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
            fun ω ↦ f₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]|)) ≤
      ∑ j : Fin (p k), ∑ l : Fin (p k), (|a k| * corrMatrix (S k) j l ^ 2 + |b k|) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hk_cov j l
  have hvar' :
      Var[fun ω ↦ ∑ j : Fin (p k),
        (∑ i₁ ∈ firstHalf (n k), f₀ k j (obsVec S u ξ k i₁ ω)) *
          (∑ i₂ ∈ firstHalf (n k), g₀ k j (obsVec S u ξ k i₂ ω)); P k] ≤
      ((n k / 2 : ℕ) : ℝ) ^ 2 * (∑ j : Fin (p k), ∑ l : Fin (p k),
        (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) +
      M * ((n k / 2 : ℕ) : ℝ) * (p k : ℝ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hsum_le (sq_nonneg ((n k / 2 : ℕ) : ℝ))]
  calc c * ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 4 * Var[fun ω ↦ ∑ j : Fin (p k),
          (∑ i₁ ∈ firstHalf (n k), f₀ k j (obsVec S u ξ k i₁ ω)) *
            (∑ i₂ ∈ firstHalf (n k), g₀ k j (obsVec S u ξ k i₂ ω)); P k] / sigmaSq1 (S k)
      ≤ c * ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 4 * (((n k / 2 : ℕ) : ℝ) ^ 2 *
          (∑ j : Fin (p k), ∑ l : Fin (p k), (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) +
          M * ((n k / 2 : ℕ) : ℝ) * (p k : ℝ) ^ 2) / sigmaSq1 (S k) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar' (by positivity)) hsig_pos.le
    _ = c * (((n k / 2 : ℕ) : ℝ)⁻¹ ^ 2 * (∑ j : Fin (p k), ∑ l : Fin (p k),
          (|a k| * corrMatrix (S k) j l ^ 2 + |b k|)) / sigmaSq1 (S k)) +
        c * (((n k / 2 : ℕ) : ℝ)⁻¹ ^ 3 * (M * (p k : ℝ) ^ 2) / sigmaSq1 (S k)) := by
        field_simp [hm_ne, hsig_pos.ne']

/-- Coordinate centered-square moments `A₀ x j = x j ^ 2 - 1` (`L⁴`, zero mean, bounded 4th). -/
theorem obsVec_A0_props {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    let A₀ : ∀ k, Fin (p k) → EuclideanSpace ℝ (Fin (p k)) → ℝ := fun _ j x ↦ x j ^ 2 - 1
    (∀ k j, Measurable (A₀ k j)) ∧
    (∀ k j, MemLp (fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)) 4 (P k)) ∧
    (∀ k j, ∫ ω, A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ∂P k = 0) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, ∀ j : Fin (p k),
      ∫ ω, A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k ≤ M := by
  intro A₀
  have hmeas : ∀ k j, Measurable (A₀ k j) := fun k j ↦
    ((EuclideanSpace.proj j).continuous.pow 2).measurable.sub measurable_const
  have hmem4 : ∀ k j, MemLp (fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)) 4 (P k) := by
    intro k j
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    exact (memLp_obsVec_coord_pow_t1 h k ⟨0, h.n_pos k⟩ j (d := 2) (m := 4)
      (by decide) (by decide)).sub (memLp_const 1)
  have hmean0 : ∀ k j, ∫ ω, A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ∂P k = 0 := by
    intro k j
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    change ∫ ω, (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j ^ 2 - 1) ∂P k = 0
    rw [integral_sub (integrable_obsVec_coord_even_pow h k ⟨0, h.n_pos k⟩ j le_rfl (by decide))
      (integrable_const _), integral_obsVec_coord_sq h k ⟨0, h.n_pos k⟩ j, hdiag k j,
      integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨Cₘ, hCₘ, hmom_ev⟩ := exists_obsVec_coord_even_moment_bound h hdiag
  refine ⟨hmeas, hmem4, hmean0, 8 * (Cₘ + 1), by positivity, hmom_ev.mono fun k hk_mom j ↦ ?_⟩
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  have hint8 := integrable_obsVec_coord_even_pow h k i₀ j (m := 4) (by decide) (by decide)
  have h4_int : Integrable (fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω) ^ 4) (P k) :=
    ((hmem4 k j).integrable_norm_pow (by decide)).mono' ((hmem4 k j).aestronglyMeasurable.pow 4)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
  have hpt (ω : Ω k) :
      A₀ k j (obsVec S u ξ k i₀ ω) ^ 4 ≤ 8 * (obsVec S u ξ k i₀ ω j ^ (2 * 4) + 1) := by
    dsimp only [A₀]
    refine (sub_pow_four_le _ _).trans_eq ?_
    rw [one_pow, ← pow_mul]
  refine (integral_mono h4_int ((hint8.add (integrable_const 1)).const_mul 8) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hint8 (integrable_const 1), integral_const,
    probReal_univ, one_smul]
  linarith [hk_mom 4 (by decide) (by decide) i₀ j]

/-- Variance bound `Var(∑_j (Σ̃_{jj} - 1)^2) / σ_{n,1}^2 → 0` under unit-diagonal scatter
(`eq:maintermvaraince2`). -/
theorem tendsto_var_sum_diag_dev_sq
    {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ Var[fun ω ↦ ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2; P k] / sigmaSq1 (S k))
      atTop (𝓝 0) := by
  let A₀ : ∀ k, Fin (p k) → EuclideanSpace ℝ (Fin (p k)) → ℝ := fun _ j x ↦ x j ^ 2 - 1
  obtain ⟨hA_meas, hA_mem4, hA_mean0, M, hM, hAM_ev⟩ := obsVec_A0_props h hdiag
  let r₂ : ℕ → ℝ := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  let a : ℕ → ℝ := fun k ↦ 2 * (2 * r₂ k * (2 * r₂ k + |r₂ k - 1|))
  let b : ℕ → ℝ := fun k ↦ 2 * (|r₂ k - 1| * (2 * r₂ k + |r₂ k - 1|))
  have hr2_1 : Tendsto r₂ atTop (𝓝 1) := tendsto_ellipticalRatio_one h 2 (by decide)
  have ha_lim : Tendsto a atTop (𝓝 8) := by
    have hlim := ((hr2_1.const_mul 2).mul ((hr2_1.const_mul 2).add
      ((hr2_1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs))).const_mul 2
    norm_num at hlim; exact hlim
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hlim := (((hr2_1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul
      ((hr2_1.const_mul 2).add ((hr2_1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs))).const_mul 2
    norm_num at hlim; exact hlim
  have ha_bdd : ∃ A : ℝ, ∀ᶠ k in atTop, |a k| ≤ A :=
    ⟨9, (ha_lim.eventually (Metric.ball_mem_nhds 8 one_pos)).mono fun k hk ↦ by
      rw [Real.dist_eq] at hk
      have htri := abs_sub_abs_le_abs_sub (a k) 8
      norm_num at htri; linarith⟩
  have hcov_ev : ∀ᶠ k in atTop, ∀ j l : Fin (p k),
      |cov[fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
        cov[fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]| +
      |cov[fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
        cov[fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]| ≤
      |a k| * corrMatrix (S k) j l ^ 2 + |b k| := Eventually.of_forall fun k j l ↦ by
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
    have hm_j := integrable_obsVec_coord_even_pow h k i₀ j le_rfl (by decide)
    have hm_l := integrable_obsVec_coord_even_pow h k i₀ l le_rfl (by decide)
    have hcov_eq : cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
        fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k] =
        2 * r₂ k * corrMatrix (S k) j l ^ 2 + (r₂ k - 1) := by
      change cov[fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2 - 1,
        fun ω ↦ obsVec S u ξ k i₀ ω l ^ 2 - 1; P k] = _
      rw [covariance_sub_const_left hm_j, covariance_sub_const_right hm_l,
        cov_obsVec_sq_sq h k i₀ j l, hdiag k j, hdiag k l, corrMatrix_eq_self_of_diag_one (hdiag k)]
      dsimp only [r₂]; ring
    have hR2_le : corrMatrix (S k) j l ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (abs_corrMatrix_le_one (h.sigma_posSemidef k) (h.sigma_diag_pos k) j l) 2).trans_eq
        (one_pow 2)
    have hr2_nn : 0 ≤ r₂ k := ellipticalRatio_nonneg _ _ _ _
    have hcov_abs : |cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
        fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k]| ≤ 2 * r₂ k * corrMatrix (S k) j l ^ 2 +
        |r₂ k - 1| := by
      rw [hcov_eq]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (by positivity)])
    have h1 : 2 * r₂ k * corrMatrix (S k) j l ^ 2 + |r₂ k - 1| ≤ 2 * r₂ k + |r₂ k - 1| := by
      nlinarith
    have hsq_le : cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
        fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k] ^ 2 ≤
        (2 * r₂ k * (2 * r₂ k + |r₂ k - 1|)) * corrMatrix (S k) j l ^ 2 +
          |r₂ k - 1| * (2 * r₂ k + |r₂ k - 1|) := by
      rw [← sq_abs]
      calc |cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
              fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k]| ^ 2
          ≤ (2 * r₂ k * corrMatrix (S k) j l ^ 2 + |r₂ k - 1|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcov_abs 2
        _ ≤ (2 * r₂ k + |r₂ k - 1|) * (2 * r₂ k * corrMatrix (S k) j l ^ 2 + |r₂ k - 1|) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    rw [← sq, abs_sq]
    have ha_nn : 0 ≤ a k := by dsimp only [a]; positivity
    have hb_nn : 0 ≤ b k := by dsimp only [b]; positivity
    rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
    dsimp only [a, b]; linarith
  have htot := tendsto_inv_half_pow_four_mul_var_sum_mul_div_sigmaSq1 h A₀ A₀ hA_meas hA_meas
    hA_mem4 hA_mem4 hA_mean0 hA_mean0 zero_le_one hM.le (hAM_ev.mono fun _ hk j ↦ ⟨hk j, hk j⟩)
    ha_bdd hb_lim hcov_ev
  refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hm_pos : 0 < n k / 2 := by obtain ⟨m, hm⟩ := h.n_even k; have := h.n_pos k; omega
  have hm_ne : ((n k / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hrew : (fun ω ↦ ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2) =
      fun ω ↦ ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ j : Fin (p k),
        (∑ i₁ ∈ firstHalf (n k), A₀ k j (obsVec S u ξ k i₁ ω)) *
          (∑ i₂ ∈ firstHalf (n k), A₀ k j (obsVec S u ξ k i₂ ω)) := funext fun ω ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdev : sampleCovFirst (sampleArr S u ξ k ω) j j - 1 =
        ((n k / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf (n k), A₀ k j (obsVec S u ξ k i ω) := by
      simp only [sampleCovFirst_apply, sampleArr_apply, A₀, ← sq, Finset.sum_sub_distrib,
        Finset.sum_const, firstHalf_card, nsmul_eq_mul]; field_simp [hm_ne]
    rw [hdev, sq, sq]; ring
  rw [hrew, variance_const_mul, ← pow_mul, show 2 * 2 = 4 by rfl, one_mul]

end LemmaMainterm

end Papers.arxiv_2408_05514
