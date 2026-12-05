module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Probabilistic Noise Model, Block Averaging, and Second-Moment Identities

Finite-dimensional white-noise measurement model, block averaging, variance reduction, and
Hilbert-space second-moment identities from Griebel and Jahn (2025) (`arXiv:2401.16250`).

## Main declarations

- `IsStandardWhiteNoise`, `IsStandardWhiteNoise.of_iIndepFun`,
  `IsStandardWhiteNoise.of_pairwise_indepFun`
- `rademacherFairCoin`, `rademacherProductMeasure`, `rademacherWhiteNoise`,
  `isStandardWhiteNoise_rademacherWhiteNoise`, `exists_isStandardWhiteNoise`,
  `exists_nontrivial_isStandardWhiteNoise`
- `noisyData`, `blockIndex`, `blockAverageFun`, `blockAverage`, `blockAvgNoise`,
  `blockAverage_noisyData`, `isStandardWhiteNoise_blockAvgNoise`
- `integral_inner_noise_eq_zero`, `integral_inner_noise_mul_inner_noise`,
  `integral_norm_sq_random_sum_add_det`, `integral_norm_sq_random_sum_add_det_of_orthonormal`,
  `integral_norm_sq_blockAverage_noisyData_sub`, `integral_norm_sq_biased_sum_of_orthonormal`,
  `integral_norm_sq_blockAvg_biased_sum_of_orthonormal`, `sqrt_integral_norm_sq_add_const_le`,
  `sqrt_integral_norm_sq_add_le`

## Source correspondence

- `\label{s2}` (`\eqref{s1:e2}`): `IsStandardWhiteNoise`, `noisyData`
- `\label{s3:s1}` (`\label{t2}`, line 789): `blockAverage`, `blockAvgNoise`,
  `blockAverage_noisyData`, `isStandardWhiteNoise_blockAvgNoise`
- `\eqref{s2:e11}`, `\label{t4}`, `\label{t6}`: `integral_inner_noise_mul_inner_noise`,
  `integral_norm_sq_random_sum_add_det`, `integral_norm_sq_random_sum_add_det_of_orthonormal`,
  `integral_norm_sq_blockAvg_biased_sum_of_orthonormal`, `sqrt_integral_norm_sq_add_const_le`,
  `sqrt_integral_norm_sq_add_le`
- `\label{adap}` (`\eqref{adap:e1}`): `integral_norm_sq_blockAverage_noisyData_sub`

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Standard White Noise Predicate and Independence Constructors -/

section StandardWhiteNoise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

/-- A finite family `Z : Fin m → Ω → ℝ` is standard white noise under `μ` if every coordinate
lies in `L²(μ)`, has mean `0`, second moment `1`, and distinct coordinates are `L²`-orthogonal. -/
def IsStandardWhiteNoise (μ : Measure Ω) {m : ℕ} (Z : Fin m → Ω → ℝ) : Prop :=
  (∀ l, MemLp (Z l) 2 μ) ∧ (∀ l, ∫ ω, Z l ω ∂μ = 0) ∧
  (∀ l, ∫ ω, (Z l ω) ^ 2 ∂μ = 1) ∧ (∀ l₁ l₂, l₁ ≠ l₂ → ∫ ω, Z l₁ ω * Z l₂ ω ∂μ = 0)

theorem isStandardWhiteNoise_def (μ : Measure Ω) (Z : Fin m → Ω → ℝ) :
    IsStandardWhiteNoise μ Z = ((∀ l, MemLp (Z l) 2 μ) ∧ (∀ l, ∫ ω, Z l ω ∂μ = 0) ∧
      (∀ l, ∫ ω, (Z l ω) ^ 2 ∂μ = 1) ∧ (∀ l₁ l₂, l₁ ≠ l₂ → ∫ ω, Z l₁ ω * Z l₂ ω ∂μ = 0)) := by rfl

@[grind =]
theorem isStandardWhiteNoise_iff {Z : Fin m → Ω → ℝ} :
    IsStandardWhiteNoise μ Z ↔ (∀ l, MemLp (Z l) 2 μ) ∧ (∀ l, ∫ ω, Z l ω ∂μ = 0) ∧
      (∀ l, ∫ ω, (Z l ω) ^ 2 ∂μ = 1) ∧ (∀ l₁ l₂, l₁ ≠ l₂ → ∫ ω, Z l₁ ω * Z l₂ ω ∂μ = 0) := by rfl

/-- Coordinate `MemLp 2` for standard white noise. -/
theorem IsStandardWhiteNoise.memLp {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z)
    (l : Fin m) : MemLp (Z l) 2 μ := by exact hZ.1 l
/-- On a finite measure space, every coordinate of standard white noise is integrable. -/
theorem IsStandardWhiteNoise.integrable [IsFiniteMeasure μ] {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (l : Fin m) : Integrable (Z l) μ :=
  (hZ.memLp l).integrable one_le_two
/-- Every coordinate of standard white noise has expectation zero. -/
theorem IsStandardWhiteNoise.integral_eq_zero {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (l : Fin m) : ∫ ω, Z l ω ∂μ = 0 := by exact hZ.2.1 l
/-- Every coordinate of standard white noise has unit second moment. -/
theorem IsStandardWhiteNoise.integral_sq_eq_one {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (l : Fin m) : ∫ ω, (Z l ω) ^ 2 ∂μ = 1 := by exact hZ.2.2.1 l
/-- Distinct coordinates of standard white noise have vanishing product integral. -/
theorem IsStandardWhiteNoise.integral_mul_eq_zero {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) {l₁ l₂ : Fin m} (hl : l₁ ≠ l₂) :
    ∫ ω, Z l₁ ω * Z l₂ ω ∂μ = 0 := by exact hZ.2.2.2 l₁ l₂ hl
/-- Kronecker-delta form of coordinate second moments for standard white noise. -/
theorem IsStandardWhiteNoise.integral_mul_eq_ite {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (l₁ l₂ : Fin m) :
    ∫ ω, Z l₁ ω * Z l₂ ω ∂μ = if l₁ = l₂ then 1 else 0 := by
  split_ifs with h
  · subst h; simpa only [sq] using hZ.integral_sq_eq_one l₁
  · exact hZ.integral_mul_eq_zero h

/-- Pairwise independent `L²`, mean-zero, unit-second-moment variables form standard white noise. -/
theorem IsStandardWhiteNoise.of_pairwise_indepFun {Z : Fin m → Ω → ℝ}
    (hL2 : ∀ l, MemLp (Z l) 2 μ) (hmean : ∀ l, ∫ ω, Z l ω ∂μ = 0)
    (hsq : ∀ l, ∫ ω, (Z l ω) ^ 2 ∂μ = 1) (hindep : Pairwise fun l₁ l₂ ↦ Z l₁ ⟂ᵢ[μ] Z l₂) :
    IsStandardWhiteNoise μ Z := by
  refine ⟨hL2, hmean, hsq, fun l₁ l₂ hl ↦ ?_⟩
  rw [(hindep hl).integral_fun_mul_eq_mul_integral
    (hL2 l₁).aestronglyMeasurable (hL2 l₂).aestronglyMeasurable, hmean l₁, zero_mul]

/-- Mutually independent `L²`, mean-zero, unit-second-moment variables form standard white noise. -/
theorem IsStandardWhiteNoise.of_iIndepFun {Z : Fin m → Ω → ℝ}
    (hL2 : ∀ l, MemLp (Z l) 2 μ) (hmean : ∀ l, ∫ ω, Z l ω ∂μ = 0)
    (hsq : ∀ l, ∫ ω, (Z l ω) ^ 2 ∂μ = 1) (hindep : iIndepFun Z μ) :
    IsStandardWhiteNoise μ Z :=
  .of_pairwise_indepFun hL2 hmean hsq fun _ _ hl ↦ hindep.indepFun hl

end StandardWhiteNoise

/-! ### Concrete Rademacher Non-Vacuity and Sharpness Witnesses -/

section RademacherWitness

/-- Fair-coin probability measure on `Bool` assigning probability `1 / 2` to `true` and `false`. -/
def rademacherFairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
theorem rademacherFairCoin_def :
    rademacherFairCoin = bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := by rfl
instance instIsProbabilityMeasureRademacherFairCoin : IsProbabilityMeasure rademacherFairCoin := by
  rw [rademacherFairCoin_def]; infer_instance
@[simp] theorem integral_rademacherFairCoin (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherFairCoin = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [rademacherFairCoin_def, integral_bernoulliMeasure]; norm_num

/-- Product fair-coin probability measure on `Fin m → Bool`. -/
def rademacherProductMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi fun _ : Fin m ↦ rademacherFairCoin
theorem rademacherProductMeasure_def (m : ℕ) :
    rademacherProductMeasure m = Measure.pi fun _ : Fin m ↦ rademacherFairCoin := by rfl
instance instIsProbabilityMeasureRademacherProductMeasure (m : ℕ) :
    IsProbabilityMeasure (rademacherProductMeasure m) := by
  rw [rademacherProductMeasure_def]; infer_instance

/-- Coordinate Rademacher `±1` random variables on `Fin m → Bool`. -/
def rademacherWhiteNoise (m : ℕ) (l : Fin m) (ω : Fin m → Bool) : ℝ := if ω l then 1 else -1
theorem rademacherWhiteNoise_def (m : ℕ) (l : Fin m) (ω : Fin m → Bool) :
    rademacherWhiteNoise m l ω = if ω l then 1 else -1 := by rfl
@[simp] theorem rademacherWhiteNoise_apply (m : ℕ) (l : Fin m) (ω : Fin m → Bool) :
    rademacherWhiteNoise m l ω = if ω l then 1 else -1 := by rfl

/-- Rademacher coordinate variables on `Fin m → Bool` under `rademacherProductMeasure m` form a
standard white-noise family. -/
theorem isStandardWhiteNoise_rademacherWhiteNoise (m : ℕ) :
    IsStandardWhiteNoise (rademacherProductMeasure m) (rademacherWhiteNoise m) := by
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hL2 : ∀ l : Fin m, MemLp (rademacherWhiteNoise m l) 2 (rademacherProductMeasure m) :=
    fun l ↦ MemLp.of_bound (hφ.comp (measurable_pi_apply l)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, rademacherWhiteNoise_apply]; cases ω l <;> norm_num)
  have hmean : ∀ l : Fin m,
      ∫ ω, rademacherWhiteNoise m l ω ∂(rademacherProductMeasure m) = 0 := fun l ↦ by
    have hmap : (rademacherProductMeasure m).map (fun ω : Fin m → Bool ↦ ω l) =
        rademacherFairCoin :=
      (measurePreserving_eval (fun _ : Fin m ↦ rademacherFairCoin) l).map_eq
    change ∫ ω, φ (ω l) ∂(rademacherProductMeasure m) = 0
    rw [← integral_map (measurable_pi_apply l).aemeasurable hφ.aestronglyMeasurable, hmap,
      integral_rademacherFairCoin]; simp [φ]
  have hsq : ∀ l : Fin m,
      ∫ ω, (rademacherWhiteNoise m l ω) ^ 2 ∂(rademacherProductMeasure m) = 1 := fun l ↦ by
    have hfun : (fun ω : Fin m → Bool ↦ (rademacherWhiteNoise m l ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [rademacherWhiteNoise_apply]; cases ω l <;> norm_num
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact .of_iIndepFun hL2 hmean hsq (by
    rw [rademacherProductMeasure_def]
    exact iIndepFun_pi (X := fun (_ : Fin m) (b : Bool) ↦ φ b) fun _ ↦ hφ.aemeasurable)

/-- Non-vacuity witness: every `m : ℕ` admits a probability space with standard white noise. -/
theorem exists_isStandardWhiteNoise (m : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z : Fin m → Ω → ℝ),
      IsProbabilityMeasure μ ∧ IsStandardWhiteNoise μ Z :=
  ⟨Fin m → Bool, inferInstance, rademacherProductMeasure m, rademacherWhiteNoise m,
    inferInstance, isStandardWhiteNoise_rademacherWhiteNoise m⟩
/-- Nontrivial non-vacuity witness for `m > 0`. -/
theorem exists_nontrivial_isStandardWhiteNoise {m : ℕ} (hm : 0 < m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z : Fin m → Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ IsStandardWhiteNoise μ Z := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ⟨Fin m → Bool, inferInstance, rademacherProductMeasure m, rademacherWhiteNoise m,
    inferInstance, inferInstance, isStandardWhiteNoise_rademacherWhiteNoise m⟩
/-- Sharpness witness: on a probability space with `m > 0`, constant `1` is not white noise. -/
theorem not_isStandardWhiteNoise_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) :
    ¬ IsStandardWhiteNoise μ (fun (_ : Fin m) (_ : Ω) ↦ (1 : ℝ)) := fun hZ ↦ by
  have hmean := hZ.integral_eq_zero ⟨0, hm⟩
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hmean
  exact one_ne_zero hmean
end RademacherWitness

/-! ### Noisy Point Measurements and Block Averaging -/

section BlockAveraging

/-- Noisy point measurement vector `g^δ_m(ω) = (g(l) + δ Z_l(ω))_{l}`. -/
def noisyData {Ω : Type*} {m : ℕ} (g : Fin m → ℝ) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun l ↦ g l + δ * Z l ω)
theorem noisyData_def {Ω : Type*} {m : ℕ} (g : Fin m → ℝ) (δ : ℝ) (Z : Fin m → Ω → ℝ)
    (ω : Ω) : noisyData g δ Z ω = WithLp.toLp 2 (fun l ↦ g l + δ * Z l ω) := by rfl
@[simp] theorem noisyData_apply {Ω : Type*} {m : ℕ} (g : Fin m → ℝ) (δ : ℝ) (Z : Fin m → Ω → ℝ)
    (ω : Ω) (l : Fin m) : noisyData g δ Z ω l = g l + δ * Z l ω := by rfl

/-- Decomposition of `noisyData g δ Z ω` into deterministic signal and centered noise. -/
theorem noisyData_eq_toLp_add {Ω : Type*} {m : ℕ} (g : Fin m → ℝ) (δ : ℝ) (Z : Fin m → Ω → ℝ)
    (ω : Ω) : noisyData g δ Z ω = WithLp.toLp 2 g + noisyData 0 δ Z ω := by ext l; simp

/-- Subtracting `WithLp.toLp 2 g` from `noisyData g δ Z ω` leaves `noisyData 0 δ Z ω`. -/
theorem noisyData_sub_toLp {Ω : Type*} {m : ℕ} (g : Fin m → ℝ) (δ : ℝ) (Z : Fin m → Ω → ℝ)
    (ω : Ω) : noisyData g δ Z ω - WithLp.toLp 2 g = noisyData 0 δ Z ω := by
  rw [noisyData_eq_toLp_add, add_sub_cancel_left]

/-- Block-flattened index `(i, j) ↦ i * o + j` in `Fin (m_o * o)`. -/
def blockIndex {o m_o : ℕ} (i : Fin m_o) (j : Fin o) : Fin (m_o * o) :=
  ⟨i.1 * o + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt))⟩
theorem blockIndex_def {o m_o : ℕ} (i : Fin m_o) (j : Fin o) :
    blockIndex i j = ⟨i.1 * o + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt))⟩ := by rfl
@[simp] theorem blockIndex_val {o m_o : ℕ} (i : Fin m_o) (j : Fin o) :
    (blockIndex i j : ℕ) = i.1 * o + j.1 := by rfl

/-- Injectivity of `blockIndex` in both block and offset indices. -/
theorem blockIndex_inj {o m_o : ℕ} {i₁ i₂ : Fin m_o} {j₁ j₂ : Fin o}
    (h : blockIndex i₁ j₁ = blockIndex i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have heq : ∀ (i : Fin m_o) (j : Fin o), blockIndex i j = finProdFinEquiv (i, j) :=
    fun i j ↦ by ext; simp [finProdFinEquiv]; ring
  rw [heq i₁ j₁, heq i₂ j₂] at h; exact Prod.mk.inj (finProdFinEquiv.injective h)

/-- Coordinatewise block average of `g : Fin (m_o * o) → ℝ` into `Fin m_o → ℝ`. -/
def blockAverageFun {o m_o : ℕ} (g : Fin (m_o * o) → ℝ) (i : Fin m_o) : ℝ :=
  (1 / (o : ℝ)) * ∑ j : Fin o, g (blockIndex i j)
theorem blockAverageFun_def {o m_o : ℕ} (g : Fin (m_o * o) → ℝ) (i : Fin m_o) :
    blockAverageFun g i = (1 / (o : ℝ)) * ∑ j : Fin o, g (blockIndex i j) := by rfl
@[simp] theorem blockAverageFun_apply {o m_o : ℕ} (g : Fin (m_o * o) → ℝ) (i : Fin m_o) :
    blockAverageFun g i = (1 / (o : ℝ)) * ∑ j : Fin o, g (blockIndex i j) := by rfl

/-- Block-averaging operator `EuclideanSpace ℝ (Fin (m_o * o)) → EuclideanSpace ℝ (Fin m_o)`. -/
def blockAverage {o m_o : ℕ} (v : EuclideanSpace ℝ (Fin (m_o * o))) :
    EuclideanSpace ℝ (Fin m_o) :=
  WithLp.toLp 2 (fun i : Fin m_o ↦ (1 / (o : ℝ)) * ∑ j : Fin o, v (blockIndex i j))
theorem blockAverage_def {o m_o : ℕ} (v : EuclideanSpace ℝ (Fin (m_o * o))) :
    blockAverage v =
      WithLp.toLp 2 (fun i : Fin m_o ↦ (1 / (o : ℝ)) * ∑ j : Fin o, v (blockIndex i j)) := by rfl
@[simp] theorem blockAverage_apply {o m_o : ℕ} (v : EuclideanSpace ℝ (Fin (m_o * o)))
    (i : Fin m_o) : blockAverage v i = (1 / (o : ℝ)) * ∑ j : Fin o, v (blockIndex i j) := by rfl

/-- Compatibility of `blockAverage` with `WithLp.toLp 2` and `blockAverageFun`. -/
theorem blockAverage_toLp {o m_o : ℕ} (g : Fin (m_o * o) → ℝ) :
    blockAverage (WithLp.toLp 2 g) = WithLp.toLp 2 (blockAverageFun g) := by rfl

@[simp] theorem blockAverage_add {o m_o : ℕ} (u v : EuclideanSpace ℝ (Fin (m_o * o))) :
    blockAverage (u + v) = blockAverage u + blockAverage v := by
  ext i; simp [Finset.sum_add_distrib, mul_add]
@[simp] theorem blockAverage_sub {o m_o : ℕ} (u v : EuclideanSpace ℝ (Fin (m_o * o))) :
    blockAverage (u - v) = blockAverage u - blockAverage v := by
  ext i; simp [Finset.sum_sub_distrib, mul_sub]
@[simp] theorem blockAverage_smul {o m_o : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin (m_o * o))) :
    blockAverage (c • v) = c • blockAverage v := by ext i; simp [← Finset.mul_sum]; ring

/-- Normalized block-averaged noise variables `Z̄_i = (1 / √o) ∑ j, Z_{i*o+j}`. -/
def blockAvgNoise {Ω : Type*} {o m_o : ℕ} (Z : Fin (m_o * o) → Ω → ℝ) (i : Fin m_o)
    (ω : Ω) : ℝ := (1 / Real.sqrt o) * ∑ j : Fin o, Z (blockIndex i j) ω
theorem blockAvgNoise_def {Ω : Type*} {o m_o : ℕ} (Z : Fin (m_o * o) → Ω → ℝ) (i : Fin m_o)
    (ω : Ω) : blockAvgNoise Z i ω = (1 / Real.sqrt o) * ∑ j : Fin o, Z (blockIndex i j) ω := by rfl
@[simp] theorem blockAvgNoise_apply {Ω : Type*} {o m_o : ℕ} (Z : Fin (m_o * o) → Ω → ℝ)
    (i : Fin m_o) (ω : Ω) :
    blockAvgNoise Z i ω = (1 / Real.sqrt o) * ∑ j : Fin o, Z (blockIndex i j) ω := by rfl

/-- Block averaging noisy point data yields noisy averaged data with effective noise level
`δ / √o` and normalized noise `blockAvgNoise Z`. -/
theorem blockAverage_noisyData {Ω : Type*} {o m_o : ℕ} (ho : 0 < o)
    (g : Fin (m_o * o) → ℝ) (δ : ℝ) (Z : Fin (m_o * o) → Ω → ℝ) (ω : Ω) :
    blockAverage (noisyData g δ Z ω) =
      noisyData (blockAverageFun g) (δ / Real.sqrt o) (blockAvgNoise Z) ω := by
  ext i
  simp only [blockAverage_apply, noisyData_apply, blockAverageFun_apply, blockAvgNoise_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsqrt_ne : Real.sqrt o ≠ 0 := by positivity
  field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg o)]; ring

/-- Additive decomposition of block-averaged noisy data into deterministic averaged data and
centered coarse noise. -/
theorem blockAverage_noisyData_eq_add {Ω : Type*} {o m_o : ℕ} (ho : 0 < o)
    (g : Fin (m_o * o) → ℝ) (δ : ℝ) (Z : Fin (m_o * o) → Ω → ℝ) (ω : Ω) :
    blockAverage (noisyData g δ Z ω) =
      blockAverage (WithLp.toLp 2 g) + noisyData 0 (δ / Real.sqrt o) (blockAvgNoise Z) ω := by
  rw [blockAverage_noisyData ho, noisyData_eq_toLp_add, blockAverage_toLp]

/-- Normalized block averages of a standard white-noise family with block size `o > 0` form a
standard white-noise family. -/
theorem isStandardWhiteNoise_blockAvgNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {o m_o : ℕ} (ho : 0 < o) {Z : Fin (m_o * o) → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) : IsStandardWhiteNoise μ (blockAvgNoise Z) := by
  have ho_pos : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  have ho_ne : (o : ℝ) ≠ 0 := ho_pos.ne'
  have hL2 : ∀ i : Fin m_o, MemLp (blockAvgNoise Z i) 2 μ := fun i ↦ by
    rw [show blockAvgNoise Z i = (1 / Real.sqrt o) • fun ω ↦ ∑ j : Fin o, Z (blockIndex i j) ω
      from funext fun ω ↦ by simp [smul_eq_mul]]
    exact (memLp_finsetSum Finset.univ fun j _ ↦ hZ.memLp (blockIndex i j)).const_smul _
  have hmean : ∀ i : Fin m_o, ∫ ω, blockAvgNoise Z i ω ∂μ = 0 := fun i ↦ by
    simp_rw [blockAvgNoise_apply, integral_const_mul]
    rw [integral_finsetSum _ fun j _ ↦ hZ.integrable (blockIndex i j)]
    simp [hZ.integral_eq_zero]
  have hint : ∀ i₁ i₂ : Fin m_o, ∀ j₁ ∈ (Finset.univ : Finset (Fin o)),
      ∀ j₂ ∈ (Finset.univ : Finset (Fin o)),
        Integrable (fun ω ↦ Z (blockIndex i₁ j₁) ω * Z (blockIndex i₂ j₂) ω) μ :=
    fun i₁ i₂ j₁ _ j₂ _ ↦ (hZ.memLp (blockIndex i₁ j₁)).integrable_mul (hZ.memLp _)
  have hmul : ∀ i₁ i₂ : Fin m_o, ∫ ω, blockAvgNoise Z i₁ ω * blockAvgNoise Z i₂ ω ∂μ =
      (1 / (o : ℝ)) * ∑ j₁ : Fin o, ∑ j₂ : Fin o,
        ∫ ω, Z (blockIndex i₁ j₁) ω * Z (blockIndex i₂ j₂) ω ∂μ := fun i₁ i₂ ↦ by
    have hrew : (fun ω ↦ blockAvgNoise Z i₁ ω * blockAvgNoise Z i₂ ω) = fun ω ↦
        (1 / (o : ℝ)) * ∑ j₁ : Fin o, ∑ j₂ : Fin o,
          Z (blockIndex i₁ j₁) ω * Z (blockIndex i₂ j₂) ω := by
      ext ω; simp only [blockAvgNoise_apply]
      calc (1 / Real.sqrt o * ∑ j₁ : Fin o, Z (blockIndex i₁ j₁) ω) *
              (1 / Real.sqrt o * ∑ j₂ : Fin o, Z (blockIndex i₂ j₂) ω)
          = (1 / (Real.sqrt o * Real.sqrt o)) *
              ((∑ j₁ : Fin o, Z (blockIndex i₁ j₁) ω) *
                ∑ j₂ : Fin o, Z (blockIndex i₂ j₂) ω) := by ring
        _ = (1 / (o : ℝ)) * ∑ j₁ : Fin o, ∑ j₂ : Fin o,
              Z (blockIndex i₁ j₁) ω * Z (blockIndex i₂ j₂) ω := by
            rw [Real.mul_self_sqrt ho_pos.le, Finset.sum_mul_sum]
    rw [hrew, integral_const_mul, integral_finsetSum _ fun j₁ hj₁ ↦
      integrable_finsetSum _ fun j₂ hj₂ ↦ hint i₁ i₂ j₁ hj₁ j₂ hj₂]
    exact congrArg _ (Finset.sum_congr rfl fun j₁ hj₁ ↦
      integral_finsetSum _ fun j₂ hj₂ ↦ hint i₁ i₂ j₁ hj₁ j₂ hj₂)
  refine ⟨hL2, hmean, fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩
  · simp_rw [sq, hmul i i]
    have hdiag : ∀ j₁ : Fin o,
        (∑ j₂ : Fin o, ∫ ω, Z (blockIndex i j₁) ω * Z (blockIndex i j₂) ω ∂μ) = 1 := fun j₁ ↦ by
      rw [Finset.sum_eq_single j₁]
      · simpa only [sq] using hZ.integral_sq_eq_one (blockIndex i j₁)
      · exact fun j₂ _ hj ↦ hZ.integral_mul_eq_zero fun heq ↦ hj (blockIndex_inj heq).2.symm
      · exact fun hnot ↦ absurd (Finset.mem_univ j₁) hnot
    simp [hdiag, ho_ne]
  · rw [hmul i₁ i₂]
    have hzero : ∀ j₁ j₂ : Fin o,
        ∫ ω, Z (blockIndex i₁ j₁) ω * Z (blockIndex i₂ j₂) ω ∂μ = 0 := fun j₁ j₂ ↦
      hZ.integral_mul_eq_zero fun heq ↦ hi (blockIndex_inj heq).1
    simp [hzero]

end BlockAveraging

/-! ### Expectation Identities and Squared-Norm Bounds in Real Hilbert Spaces -/

section ExpectationIdentities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For standard white noise `Z`, `ω ↦ ⟪noisyData 0 δ Z ω, u⟫_ℝ` belongs to `L²(μ)`. -/
theorem memLp_inner_noisyData {m : ℕ} {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z)
    (δ : ℝ) (u : EuclideanSpace ℝ (Fin m)) : MemLp (fun ω ↦ ⟪noisyData 0 δ Z ω, u⟫_ℝ) 2 μ := by
  have hfun : (fun ω ↦ ⟪noisyData 0 δ Z ω, u⟫_ℝ) = fun ω ↦ ∑ l : Fin m, ((δ * u l) • Z l) ω := by
    ext ω; simp only [PiLp.inner_apply, Real.inner_apply, noisyData_apply, Pi.zero_apply, zero_add,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun]; exact memLp_finsetSum Finset.univ fun l _ ↦ (hZ.memLp l).const_smul (δ * u l)

/-- On a finite measure space, `ω ↦ ⟪noisyData 0 δ Z ω, u⟫_ℝ` is integrable. -/
theorem integrable_inner_noise [IsFiniteMeasure μ] {m : ℕ} {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ω ↦ ⟪noisyData 0 δ Z ω, u⟫_ℝ) μ :=
  (memLp_inner_noisyData hZ δ u).integrable one_le_two

/-- On a finite measure space, `ω ↦ ⟪noisyData 0 δ Z ω, u⟫_ℝ` has expectation zero. -/
theorem integral_inner_noise_eq_zero [IsFiniteMeasure μ] {m : ℕ} {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, ⟪noisyData 0 δ Z ω, u⟫_ℝ ∂μ = 0 := by
  have hfun : (fun ω ↦ ⟪noisyData 0 δ Z ω, u⟫_ℝ) = fun ω ↦ ∑ l : Fin m, (δ * u l) * Z l ω := by
    ext ω; simp only [PiLp.inner_apply, Real.inner_apply, noisyData_apply, Pi.zero_apply, zero_add]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun l _ ↦ (hZ.integrable l).const_mul (δ * u l)]
  simp [integral_const_mul, hZ.integral_eq_zero]

/-- Integrability of `ω ↦ ⟪noisyData 0 δ Z ω, u₁⟫_ℝ * ⟪noisyData 0 δ Z ω, u₂⟫_ℝ`. -/
theorem integrable_inner_noise_mul_inner_noise {m : ℕ} {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ω ↦ ⟪noisyData 0 δ Z ω, u₁⟫_ℝ * ⟪noisyData 0 δ Z ω, u₂⟫_ℝ) μ :=
  (memLp_inner_noisyData hZ δ u₁).integrable_mul (memLp_inner_noisyData hZ δ u₂)

/-- Covariance identity:
`∫ ω, ⟪noisyData 0 δ Z ω, u₁⟫_ℝ * ⟪noisyData 0 δ Z ω, u₂⟫_ℝ ∂μ = δ ^ 2 * ⟪u₁, u₂⟫_ℝ`. -/
theorem integral_inner_noise_mul_inner_noise {m : ℕ} {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, ⟪noisyData 0 δ Z ω, u₁⟫_ℝ * ⟪noisyData 0 δ Z ω, u₂⟫_ℝ ∂μ = δ ^ 2 * ⟪u₁, u₂⟫_ℝ := by
  have hfun : (fun ω ↦ ⟪noisyData 0 δ Z ω, u₁⟫_ℝ * ⟪noisyData 0 δ Z ω, u₂⟫_ℝ) =
      fun ω ↦ ∑ l₁ : Fin m, ∑ l₂ : Fin m, (δ ^ 2 * (u₁ l₁ * u₂ l₂)) * (Z l₁ ω * Z l₂ ω) := by
    ext ω; simp only [PiLp.inner_apply, Real.inner_apply, noisyData_apply, Pi.zero_apply, zero_add,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by ring
  have hint : ∀ l₁ l₂ : Fin m,
      Integrable (fun ω ↦ (δ ^ 2 * (u₁ l₁ * u₂ l₂)) * (Z l₁ ω * Z l₂ ω)) μ :=
    fun l₁ l₂ ↦ ((hZ.memLp l₁).integrable_mul (hZ.memLp l₂)).const_mul _
  rw [hfun, integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint l₁ l₂]
  have hinner : ∀ l₁ : Fin m,
      (∫ ω, ∑ l₂ : Fin m, (δ ^ 2 * (u₁ l₁ * u₂ l₂)) * (Z l₁ ω * Z l₂ ω) ∂μ) =
        δ ^ 2 * (u₁ l₁ * u₂ l₁) := fun l₁ ↦ by
    rw [integral_finsetSum _ fun l₂ _ ↦ hint l₁ l₂, Finset.sum_eq_single l₁]
    · rw [integral_const_mul, show (fun ω ↦ Z l₁ ω * Z l₁ ω) = fun ω ↦ (Z l₁ ω) ^ 2 from
        funext fun ω ↦ (sq _).symm, hZ.integral_sq_eq_one l₁, mul_one]
    · exact fun l₂ _ hne ↦ by rw [integral_const_mul, hZ.integral_mul_eq_zero hne.symm, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ l₁) hnot
  simp_rw [hinner, ← Finset.mul_sum, PiLp.inner_apply, Real.inner_apply]

section HilbertSums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sq_sum_add_eq {Ω' ι : Type*} (s : Finset ι) (c : ι → Ω' → ℝ) (y : ι → H)
    (r : H) (ω : Ω') : ‖(∑ j ∈ s, c j ω • y j) + r‖ ^ 2 =
      (∑ j₁ ∈ s, ∑ j₂ ∈ s, (c j₁ ω * c j₂ ω) * ⟪y j₁, y j₂⟫_ℝ) +
        2 * (∑ j ∈ s, c j ω * ⟪y j, r⟫_ℝ) + ‖r‖ ^ 2 := by
  rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, Finset.mul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [real_inner_comm (y j₂) (y j₁)]; ring

section FixedDim

variable [IsProbabilityMeasure μ] {m : ℕ} {Z : Fin m → Ω → ℝ}

/-- Integrability of the squared norm of a `Finset`-indexed random linear combination plus `r`. -/
theorem integrable_norm_sq_random_sum_finset_add_det (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ)
    {ι : Type*} (s : Finset ι) (u : ι → EuclideanSpace ℝ (Fin m)) (y : ι → H) (r : H) :
    Integrable (fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2) μ := by
  let c : ι → Ω → ℝ := fun j ω ↦ ⟪noisyData 0 δ Z ω, u j⟫_ℝ
  rw [show (fun ω ↦ ‖(∑ j ∈ s, c j ω • y j) + r‖ ^ 2) = _ from funext (norm_sq_sum_add_eq s c y r)]
  exact ((integrable_finsetSum s fun j₁ _ ↦ integrable_finsetSum s fun j₂ _ ↦
    ((integrable_inner_noise_mul_inner_noise hZ δ (u j₁) (u j₂)).mul_const _)).add
    ((integrable_finsetSum s fun j _ ↦
      ((integrable_inner_noise hZ δ (u j)).mul_const _)).const_mul 2)).add (integrable_const _)

/-- Exact expected squared Hilbert-space norm of a `Finset`-indexed random linear combination
plus a deterministic element `r`. -/
theorem integral_norm_sq_random_sum_finset_add_det (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ)
    {ι : Type*} (s : Finset ι) (u : ι → EuclideanSpace ℝ (Fin m)) (y : ι → H) (r : H) :
    ∫ ω, ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j₁ ∈ s, ∑ j₂ ∈ s, ⟪u j₁, u j₂⟫_ℝ * ⟪y j₁, y j₂⟫_ℝ) + ‖r‖ ^ 2 := by
  let c : ι → Ω → ℝ := fun j ω ↦ ⟪noisyData 0 δ Z ω, u j⟫_ℝ
  have hI₁ : Integrable (fun ω ↦ ∑ j₁ ∈ s, ∑ j₂ ∈ s, (c j₁ ω * c j₂ ω) * ⟪y j₁, y j₂⟫_ℝ) μ :=
    integrable_finsetSum s fun j₁ _ ↦ integrable_finsetSum s fun j₂ _ ↦
      (integrable_inner_noise_mul_inner_noise hZ δ (u j₁) (u j₂)).mul_const _
  have hI₂ : Integrable (fun ω ↦ 2 * ∑ j ∈ s, c j ω * ⟪y j, r⟫_ℝ) μ :=
    (integrable_finsetSum s fun j _ ↦ (integrable_inner_noise hZ δ (u j)).mul_const _).const_mul 2
  rw [show (fun ω ↦ ‖(∑ j ∈ s, c j ω • y j) + r‖ ^ 2) = _ from funext (norm_sq_sum_add_eq s c y r),
    integral_add (by exact hI₁.add hI₂ : Integrable (fun ω ↦
      (∑ j₁ ∈ s, ∑ j₂ ∈ s, (c j₁ ω * c j₂ ω) * ⟪y j₁, y j₂⟫_ℝ) +
        2 * (∑ j ∈ s, c j ω * ⟪y j, r⟫_ℝ)) μ) (integrable_const _), integral_add hI₁ hI₂]
  have h1 : (∫ ω, ∑ j₁ ∈ s, ∑ j₂ ∈ s, (c j₁ ω * c j₂ ω) * ⟪y j₁, y j₂⟫_ℝ ∂μ) =
      δ ^ 2 * ∑ j₁ ∈ s, ∑ j₂ ∈ s, ⟪u j₁, u j₂⟫_ℝ * ⟪y j₁, y j₂⟫_ℝ := by
    rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
      (integrable_inner_noise_mul_inner_noise hZ δ (u j₁) (u j₂)).mul_const _]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ (integral_finsetSum _ fun j₂ _ ↦
      (integrable_inner_noise_mul_inner_noise hZ δ (u j₁) (u j₂)).mul_const _).trans ?_
    exact Finset.sum_congr rfl fun j₂ _ ↦ by
      rw [integral_mul_const, integral_inner_noise_mul_inner_noise hZ]; ring
  have h2 : (∫ ω, 2 * ∑ j ∈ s, c j ω * ⟪y j, r⟫_ℝ ∂μ) = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      (integrable_inner_noise hZ δ (u j)).mul_const _]
    simp [integral_mul_const, integral_inner_noise_eq_zero hZ]
  rw [h1, h2, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Integrability of the squared norm of a `Fintype`-indexed random linear combination plus `r`. -/
theorem integrable_norm_sq_random_sum_add_det (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ)
    {ι : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin m)) (y : ι → H) (r : H) :
    Integrable (fun ω ↦ ‖(∑ j : ι, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2) μ :=
  integrable_norm_sq_random_sum_finset_add_det hZ δ Finset.univ u y r
/-- Exact expected squared Hilbert-space norm of a `Fintype`-indexed random linear combination plus
`r`. -/
theorem integral_norm_sq_random_sum_add_det (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ)
    {ι : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin m)) (y : ι → H) (r : H) :
    ∫ ω, ‖(∑ j : ι, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j₁ : ι, ∑ j₂ : ι, ⟪u j₁, u j₂⟫_ℝ * ⟪y j₁, y j₂⟫_ℝ) + ‖r‖ ^ 2 :=
  integral_norm_sq_random_sum_finset_add_det hZ δ Finset.univ u y r

/-- Orthonormal `Finset` specialization: cross terms in `y` vanish when `u` is orthonormal. -/
theorem integral_norm_sq_random_sum_finset_add_det_of_orthonormal (hZ : IsStandardWhiteNoise μ Z)
    (δ : ℝ) {ι : Type*} (s : Finset ι) {u : ι → EuclideanSpace ℝ (Fin m)}
    (hu : Orthonormal ℝ u) (y : ι → H) (r : H) :
    ∫ ω, ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j ∈ s, ‖y j‖ ^ 2) + ‖r‖ ^ 2 := by
  classical
  rw [integral_norm_sq_random_sum_finset_add_det hZ δ s u y r]
  have hdiag : ∑ j₁ ∈ s, ∑ j₂ ∈ s, ⟪u j₁, u j₂⟫_ℝ * ⟪y j₁, y j₂⟫_ℝ = ∑ j ∈ s, ‖y j‖ ^ 2 :=
    Finset.sum_congr rfl fun j₁ hj₁ ↦ (Finset.sum_eq_single_of_mem j₁ hj₁ fun j₂ _ hne ↦ by
      rw [hu.inner_eq_zero hne.symm, zero_mul]).trans (by simp [hu.norm_eq_one j₁])
  rw [hdiag]
/-- Orthonormal `Fintype` specialization with deterministic offset `r`. -/
theorem integral_norm_sq_random_sum_add_det_of_orthonormal (hZ : IsStandardWhiteNoise μ Z)
    (δ : ℝ) {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℝ (Fin m)} (hu : Orthonormal ℝ u)
    (y : ι → H) (r : H) :
    ∫ ω, ‖(∑ j : ι, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j : ι, ‖y j‖ ^ 2) + ‖r‖ ^ 2 :=
  integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZ δ Finset.univ hu y r
/-- Centered orthonormal specialization (`r = 0`). -/
theorem integral_norm_sq_random_sum_of_orthonormal (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ)
    {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℝ (Fin m)} (hu : Orthonormal ℝ u)
    (y : ι → H) :
    ∫ ω, ‖∑ j : ι, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j‖ ^ 2 ∂μ = δ ^ 2 * ∑ j : ι, ‖y j‖ ^ 2 := by
  simpa only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
    integral_norm_sq_random_sum_add_det_of_orthonormal hZ δ hu y 0

/-- Biased orthonormal `Finset` specialization with deterministic bias `b` and residual `r`. -/
theorem integral_norm_sq_biased_sum_finset_add_det_of_orthonormal (hZ : IsStandardWhiteNoise μ Z)
    (δ : ℝ) {ι : Type*} (s : Finset ι) {u : ι → EuclideanSpace ℝ (Fin m)}
    (hu : Orthonormal ℝ u) (y : ι → H) (b : EuclideanSpace ℝ (Fin m)) (r : H) :
    ∫ ω, ‖(∑ j ∈ s, ⟪b + noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j ∈ s, ‖y j‖ ^ 2) + ‖(∑ j ∈ s, ⟪b, u j⟫_ℝ • y j) + r‖ ^ 2 := by
  have hrew : (fun ω ↦ ‖(∑ j ∈ s, ⟪b + noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2) =
      fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, u j⟫_ℝ • y j) +
        ((∑ j ∈ s, ⟪b, u j⟫_ℝ • y j) + r)‖ ^ 2 := by
    ext ω; simp_rw [inner_add_left, add_smul, Finset.sum_add_distrib]; abel_nf
  rw [hrew]; exact integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZ δ s hu y _
/-- Biased orthonormal `Fintype` specialization with deterministic bias `b` and residual `r`. -/
theorem integral_norm_sq_biased_sum_add_det_of_orthonormal (hZ : IsStandardWhiteNoise μ Z)
    (δ : ℝ) {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℝ (Fin m)} (hu : Orthonormal ℝ u)
    (y : ι → H) (b : EuclideanSpace ℝ (Fin m)) (r : H) :
    ∫ ω, ‖(∑ j : ι, ⟪b + noisyData 0 δ Z ω, u j⟫_ℝ • y j) + r‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j : ι, ‖y j‖ ^ 2) + ‖(∑ j : ι, ⟪b, u j⟫_ℝ • y j) + r‖ ^ 2 :=
  integral_norm_sq_biased_sum_finset_add_det_of_orthonormal hZ δ Finset.univ hu y b r
/-- Biased orthonormal specialization (`r = 0`) for deterministic bias `b`. -/
theorem integral_norm_sq_biased_sum_of_orthonormal (hZ : IsStandardWhiteNoise μ Z) (δ : ℝ)
    {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℝ (Fin m)} (hu : Orthonormal ℝ u)
    (y : ι → H) (b : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, ‖∑ j : ι, ⟪b + noisyData 0 δ Z ω, u j⟫_ℝ • y j‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j : ι, ‖y j‖ ^ 2) + ‖∑ j : ι, ⟪b, u j⟫_ℝ • y j‖ ^ 2 := by
  simpa only [add_zero] using integral_norm_sq_biased_sum_add_det_of_orthonormal hZ δ hu y b 0

end FixedDim

/-- Block-averaged biased orthonormal specialization with deterministic residual `r`. -/
theorem integral_norm_sq_blockAvg_biased_sum_add_det_of_orthonormal [IsProbabilityMeasure μ]
    {o m_o : ℕ} (ho : 0 < o) {Z : Fin (m_o * o) → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z)
    (δ : ℝ) {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℝ (Fin m_o)}
    (hu : Orthonormal ℝ u) (y : ι → H) (b : EuclideanSpace ℝ (Fin m_o)) (r : H) :
    ∫ ω, ‖(∑ j : ι, ⟪b + noisyData 0 (δ / Real.sqrt o) (blockAvgNoise Z) ω, u j⟫_ℝ • y j) +
        r‖ ^ 2 ∂μ =
      (δ ^ 2 / (o : ℝ)) * (∑ j : ι, ‖y j‖ ^ 2) + ‖(∑ j : ι, ⟪b, u j⟫_ℝ • y j) + r‖ ^ 2 := by
  rw [integral_norm_sq_biased_sum_add_det_of_orthonormal
    (isStandardWhiteNoise_blockAvgNoise ho hZ) (δ / Real.sqrt o) hu y b r, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg o)]
/-- Block-averaged biased orthonormal specialization (`r = 0`). -/
theorem integral_norm_sq_blockAvg_biased_sum_of_orthonormal [IsProbabilityMeasure μ]
    {o m_o : ℕ} (ho : 0 < o) {Z : Fin (m_o * o) → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z)
    (δ : ℝ) {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℝ (Fin m_o)}
    (hu : Orthonormal ℝ u) (y : ι → H) (b : EuclideanSpace ℝ (Fin m_o)) :
    ∫ ω, ‖∑ j : ι, ⟪b + noisyData 0 (δ / Real.sqrt o) (blockAvgNoise Z) ω, u j⟫_ℝ • y j‖ ^ 2 ∂μ =
      (δ ^ 2 / (o : ℝ)) * (∑ j : ι, ‖y j‖ ^ 2) + ‖∑ j : ι, ⟪b, u j⟫_ℝ • y j‖ ^ 2 := by
  simpa only [add_zero] using
    integral_norm_sq_blockAvg_biased_sum_add_det_of_orthonormal ho hZ δ hu y b 0

end HilbertSums

/-! ### Expected Squared Data Errors -/

section DataError

variable [IsProbabilityMeasure μ]

private lemma noisyData_sub_eq_basisFun_sum {Ω' : Type*} {m : ℕ} (g : Fin m → ℝ) (δ : ℝ)
    (Z : Fin m → Ω' → ℝ) (gExact : EuclideanSpace ℝ (Fin m)) (ω : Ω') :
    noisyData g δ Z ω - gExact =
      (∑ j : Fin m, ⟪noisyData 0 δ Z ω, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ •
          EuclideanSpace.basisFun (Fin m) ℝ j) + (WithLp.toLp 2 g - gExact) := by
  have hsum : (∑ j : Fin m, ⟪noisyData 0 δ Z ω, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ •
      EuclideanSpace.basisFun (Fin m) ℝ j) = noisyData 0 δ Z ω := by
    simp_rw [real_inner_comm _ (noisyData 0 δ Z ω)]
    exact (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr' (noisyData 0 δ Z ω)
  rw [hsum, noisyData_eq_toLp_add]; abel

/-- Integrability of the squared Euclidean data error `‖noisyData g δ Z ω - gExact‖ ^ 2`. -/
theorem integrable_norm_sq_noisyData_sub {m : ℕ} (g : Fin m → ℝ) (δ : ℝ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (gExact : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ω ↦ ‖noisyData g δ Z ω - gExact‖ ^ 2) μ := by
  simp_rw [noisyData_sub_eq_basisFun_sum g δ Z gExact]
  exact integrable_norm_sq_random_sum_add_det hZ δ (EuclideanSpace.basisFun (Fin m) ℝ)
    (EuclideanSpace.basisFun (Fin m) ℝ) (WithLp.toLp 2 g - gExact)
/-- Exact expected squared Euclidean data error:
`∫ ω, ‖noisyData g δ Z ω - gExact‖ ^ 2 ∂μ = m * δ ^ 2 + ‖WithLp.toLp 2 g - gExact‖ ^ 2`. -/
theorem integral_norm_sq_noisyData_sub {m : ℕ} (g : Fin m → ℝ) (δ : ℝ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) (gExact : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, ‖noisyData g δ Z ω - gExact‖ ^ 2 ∂μ =
      (m : ℝ) * δ ^ 2 + ‖WithLp.toLp 2 g - gExact‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  simp_rw [noisyData_sub_eq_basisFun_sum g δ Z gExact]
  rw [integral_norm_sq_random_sum_add_det_of_orthonormal hZ δ e.orthonormal e]
  simp [e.orthonormal.norm_eq_one, mul_comm]

/-- Integrability of the squared Euclidean data error of block-averaged noisy data. -/
theorem integrable_norm_sq_blockAverage_noisyData_sub {o m_o : ℕ} (ho : 0 < o)
    (g : Fin (m_o * o) → ℝ) (δ : ℝ) {Z : Fin (m_o * o) → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z)
    (gCoarse : EuclideanSpace ℝ (Fin m_o)) :
    Integrable (fun ω ↦ ‖blockAverage (noisyData g δ Z ω) - gCoarse‖ ^ 2) μ := by
  simp_rw [blockAverage_noisyData ho]
  exact integrable_norm_sq_noisyData_sub (blockAverageFun g) (δ / Real.sqrt o)
    (isStandardWhiteNoise_blockAvgNoise ho hZ) gCoarse
/-- Expected squared data error identity for block-averaged noisy data (`\eqref{adap:e1}`):
equals `(m_o / o) * δ ^ 2 + ‖blockAverage (WithLp.toLp 2 g) - gCoarse‖ ^ 2`. -/
theorem integral_norm_sq_blockAverage_noisyData_sub {o m_o : ℕ} (ho : 0 < o)
    (g : Fin (m_o * o) → ℝ) (δ : ℝ) {Z : Fin (m_o * o) → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z)
    (gCoarse : EuclideanSpace ℝ (Fin m_o)) :
    ∫ ω, ‖blockAverage (noisyData g δ Z ω) - gCoarse‖ ^ 2 ∂μ =
      ((m_o : ℝ) / (o : ℝ)) * δ ^ 2 + ‖blockAverage (WithLp.toLp 2 g) - gCoarse‖ ^ 2 := by
  simp_rw [blockAverage_noisyData ho]
  rw [integral_norm_sq_noisyData_sub (blockAverageFun g) (δ / Real.sqrt o)
    (isStandardWhiteNoise_blockAvgNoise ho hZ) gCoarse, blockAverage_toLp, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg o)]
  ring

end DataError

/-! ### Pythagorean and Minkowski Bounds for Root-Mean-Square Hilbert Errors -/

section RootMeanSquareBounds

/-- Exact Pythagorean identity for `∫ ω, ‖X ω + r‖ ^ 2 ∂μ` when `r : H` is deterministic and
orthogonal in expectation to `X`. -/
theorem integral_norm_sq_add_const_of_integral_inner_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [IsProbabilityMeasure μ]
    {X : Ω → H} (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    {r : H} (hXr : Integrable (fun ω ↦ ⟪X ω, r⟫_ℝ) μ) (horth : ∫ ω, ⟪X ω, r⟫_ℝ ∂μ = 0) :
    ∫ ω, ‖X ω + r‖ ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ + ‖r‖ ^ 2 := by
  have hI₁₂ : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, r⟫_ℝ) μ := hX.add (hXr.const_mul 2)
  rw [show (fun ω ↦ ‖X ω + r‖ ^ 2) = fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, r⟫_ℝ + ‖r‖ ^ 2 from
      funext fun ω ↦ norm_add_sq_real (X ω) r,
    integral_add hI₁₂ (integrable_const _), integral_add hX (hXr.const_mul 2),
    integral_const_mul, horth, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul]

/-- Root-mean-square Minkowski triangle inequality in `L²(μ)` for normed-group random elements
`X, Y : Ω → H`. -/
theorem sqrt_integral_norm_sq_add_le {H : Type*} [NormedAddCommGroup H] {X Y : Ω → H}
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Real.sqrt (∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  by_cases hXY : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) μ
  · have hn : ∀ W : Ω → H, Integrable (fun ω ↦ ‖W ω‖ ^ 2) μ →
        MemLp (fun ω ↦ ‖W ω‖) (ENNReal.ofReal 2) μ := fun W hW ↦ by
      have hm : AEStronglyMeasurable (fun ω ↦ ‖W ω‖) μ := by
        rw [show (fun ω ↦ ‖W ω‖) = fun ω ↦ Real.sqrt (‖W ω‖ ^ 2) from
          funext fun ω ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
        exact Real.continuous_sqrt.comp_aestronglyMeasurable hW.aestronglyMeasurable
      rwa [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num, memLp_two_iff_integrable_sq hm]
    have hLX := hn X hX; have hLY := hn Y hY
    have hcs : ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ ≤
        Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
      simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all μ fun ω ↦ norm_nonneg (X ω)) (ae_of_all μ fun ω ↦ norm_nonneg (Y ω)) hLX hLY
    have hprod : Integrable (fun ω ↦ ‖X ω‖ * ‖Y ω‖) μ := by
      rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] at hLX hLY
      exact hLX.integrable_mul hLY
    have hrew : (fun ω ↦ (‖X ω‖ + ‖Y ω‖) ^ 2) =
        fun ω ↦ ‖X ω‖ ^ 2 + 2 * (‖X ω‖ * ‖Y ω‖) + ‖Y ω‖ ^ 2 := funext fun ω ↦ by ring
    have hI₁₂ : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * (‖X ω‖ * ‖Y ω‖)) μ :=
      hX.add (hprod.const_mul 2)
    have hmono : ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ ≤ ∫ ω, (‖X ω‖ + ‖Y ω‖) ^ 2 ∂μ :=
      integral_mono hXY (hrew ▸ hI₁₂.add hY) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le _ _) 2
    have hquad : ∫ ω, (‖X ω‖ + ‖Y ω‖) ^ 2 ∂μ ≤
        (Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂μ)) ^ 2 := by
      rw [hrew, integral_add hI₁₂ hY, integral_add hX (hprod.const_mul 2), integral_const_mul]
      have hsqX : Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂μ :=
        Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
      have hsqY : Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂μ) ^ 2 = ∫ ω, ‖Y ω‖ ^ 2 ∂μ :=
        Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
      nlinarith
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hmono.trans hquad⟩
  · rw [integral_undef hXY, Real.sqrt_zero]; positivity

/-- Root-mean-square triangle bound for adding a deterministic offset `r : H`. -/
theorem sqrt_integral_norm_sq_add_const_le {H : Type*} [NormedAddCommGroup H]
    [IsProbabilityMeasure μ] {X : Ω → H} (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (r : H) :
    Real.sqrt (∫ ω, ‖X ω + r‖ ^ 2 ∂μ) ≤ Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) + ‖r‖ := by
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul,
    Real.sqrt_sq (norm_nonneg r)] using sqrt_integral_norm_sq_add_le hX (integrable_const (‖r‖ ^ 2))
end RootMeanSquareBounds
end ExpectationIdentities
end Papers.arxiv_2401_16250
