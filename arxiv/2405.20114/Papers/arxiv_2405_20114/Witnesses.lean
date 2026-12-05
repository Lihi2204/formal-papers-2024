module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v1), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2405_20114.MotefRates
public import Papers.arxiv_2405_20114.MotefPL
public import Papers.arxiv_2405_20114.MotefVRRates
import Mathlib.Probability.Independence.Integration

/-!
# Section 4.1 Synthetic Heterogeneous Least-Squares Instance on an Infinite Product Space

Formalization in Lean with standard Lean axioms of a concrete two-client (`n = 2`),
two-coordinate (`d = 2`) synthetic heterogeneous least-squares optimization instance from
Section 4.1 of `arXiv:2405.20114v1` on a countable-horizon independent product probability space
(`Measure.infinitePi`), simultaneously satisfying all standing and theorem-specific assumptions of
Theorems 1, 2, and 3 and Remarks 2, 3, and 4 with incomplete lazy gossip (`ρ = 1 / 2`),
randomized `Rand-1` compression (`α = 1 / 2`), non-zero stochastic gradient variance (`σ = 1`),
and non-zero client gradient heterogeneity at the global minimizer `x^⋆`.

## Main declarations

* `Papers.arxiv_2405_20114.syntheticMixingMatrix`,
  `Papers.arxiv_2405_20114.isMixingMatrix_syntheticMixingMatrix`: lazy 2-node gossip matrix with
  spectral gap `ρ = 1 / 2 ∈ (0, 1)`.
* `Papers.arxiv_2405_20114.syntheticObj`, `Papers.arxiv_2405_20114.syntheticGrad`,
  `Papers.arxiv_2405_20114.syntheticOptX`, `Papers.arxiv_2405_20114.syntheticFStar`:
  heterogeneous local least-squares objectives (`A_0 = I_2`, `A_1 = 2 I_2`), exact gradients,
  unique global minimizer `(-1 / 5, 2 / 5)`, and optimal value `1 / 2`, satisfying `4`-smoothness,
  the `(5 / 2)`-Polyak–Łojasiewicz inequality, and `∇f_0(x^⋆) ≠ ∇f_1(x^⋆)`.
* `Papers.arxiv_2405_20114.SyntheticCoinIdx`, `Papers.arxiv_2405_20114.SyntheticSampleSpace`,
  `Papers.arxiv_2405_20114.syntheticMeasure`, `Papers.arxiv_2405_20114.syntheticCh`,
  `Papers.arxiv_2405_20114.syntheticCg`, `Papers.arxiv_2405_20114.syntheticGradOracle`,
  `Papers.arxiv_2405_20114.syntheticInitOracle`: `Measure.infinitePi` probability space,
  independent `Rand-1` compressors (`α = 1 / 2`), and additive-noise stochastic gradient oracles
  (`σ = 1`, `ℓ = 4`).
* `Papers.arxiv_2405_20114.synthetic_motef_nonconvex_batchInit_convergence`,
  `Papers.arxiv_2405_20114.synthetic_motef_nonconvex_singleInit_convergence`,
  `Papers.arxiv_2405_20114.synthetic_motef_pl_batchInit_convergence`,
  `Papers.arxiv_2405_20114.synthetic_motef_pl_singleInit_convergence`,
  `Papers.arxiv_2405_20114.synthetic_motefVR_nonconvex_batchInit_convergence`,
  `Papers.arxiv_2405_20114.synthetic_motefVR_nonconvex_singleInit_convergence`: unconditional
  end-to-end instantiations of Theorems 1, 2, and 3 and `B_init = 1` Remarks 2, 3, and 4.

## Source correspondence

* Section 4.1 (`\label{sec:synthetic-exp}`, lines 507–523): `syntheticMixingMatrix`,
  `syntheticObj`, `syntheticGrad`, `syntheticOptX`, `syntheticFStar`, `syntheticGradOracle`.
* Section 3.2–3.3, Theorems 1–3 and Remarks 2–4: unconditional convergence instantiations.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

/-! ### 1. Lazy 2-node gossip mixing matrix (`n = 2`, `ρ = 1 / 2`) -/

section SyntheticMixingMatrix

private lemma euclidean_norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

/-- Lazy 2-client symmetric doubly stochastic gossip matrix `W = [[3/4, 1/4], [1/4, 3/4]]` with
spectral gap `ρ = 1 / 2 ∈ (0, 1)`. -/
def syntheticMixingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]

/-- Defining formula for `syntheticMixingMatrix`. -/
theorem syntheticMixingMatrix_def :
    syntheticMixingMatrix = Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]] := by rfl

/-- `syntheticMixingMatrix` satisfies `IsMixingMatrix` with spectral gap `ρ = 1 / 2`. -/
theorem isMixingMatrix_syntheticMixingMatrix :
    IsMixingMatrix syntheticMixingMatrix (1 / 2) := by
  refine isMixingMatrix_iff.2 ⟨?_, ?_, by norm_num, by norm_num, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [syntheticMixingMatrix_def]
  · rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [syntheticMixingMatrix_def]
    · ext i
      fin_cases i <;>
        norm_num [syntheticMixingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext j
      fin_cases j <;>
        norm_num [syntheticMixingMatrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [Fin.sum_univ_two] at hv
    have hmul : WithLp.toLp 2 (syntheticMixingMatrix *ᵥ v.ofLp) = (1 / 2 : ℝ) • v := by
      ext i
      fin_cases i <;>
        simp [syntheticMixingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        linarith
    rw [hmul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg v]

end SyntheticMixingMatrix

/-! ### 2. Section 4.1 heterogeneous least-squares objectives (`d = 2`, `n = 2`) -/

section SyntheticLeastSquares

/-- Local target vectors `b_0 = (1, 0)` and `b_1 = (-1, 1)` for the two-client heterogeneous
least-squares instance. -/
def syntheticTarget : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1]]

/-- Defining formula for `syntheticTarget`. -/
theorem syntheticTarget_def :
    syntheticTarget = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1]] := by rfl

/-- Target vector of client `0`. -/
@[simp, grind =] theorem syntheticTarget_zero :
    syntheticTarget 0 = WithLp.toLp 2 ![1, 0] := by rfl

/-- Target vector of client `1`. -/
@[simp, grind =] theorem syntheticTarget_one :
    syntheticTarget 1 = WithLp.toLp 2 ![-1, 1] := by rfl

/-- Local least-squares objective `f_i(x) = (1 / 2) ‖(i + 1) x - b_i‖^2` on `ℝ^2` (`A_0 = I_2`,
`A_1 = 2 I_2`). -/
def syntheticObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖((i : ℝ) + 1) • x - syntheticTarget i‖ ^ 2

/-- Defining formula for `syntheticObj`. -/
theorem syntheticObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticObj i x = (1 / 2 : ℝ) * ‖((i : ℝ) + 1) • x - syntheticTarget i‖ ^ 2 := by rfl

/-- Exact local gradient `∇f_i(x) = (i + 1) ((i + 1) x - b_i)` of `syntheticObj i`. -/
def syntheticGrad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((i : ℝ) + 1) • (((i : ℝ) + 1) • x - syntheticTarget i)

/-- Defining formula for `syntheticGrad`. -/
theorem syntheticGrad_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticGrad i x = ((i : ℝ) + 1) • (((i : ℝ) + 1) • x - syntheticTarget i) := by rfl

/-- Unique global minimizer `x^⋆ = (-1 / 5, 2 / 5)` of `globalObj syntheticObj`. -/
def syntheticOptX : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1 / 5, 2 / 5]

/-- Defining formula for `syntheticOptX`. -/
theorem syntheticOptX_def : syntheticOptX = WithLp.toLp 2 ![-1 / 5, 2 / 5] := by rfl

/-- Optimal global objective value `f^⋆ = 1 / 2` of `globalObj syntheticObj`. -/
def syntheticFStar : ℝ := 1 / 2

/-- Defining formula for `syntheticFStar`. -/
theorem syntheticFStar_def : syntheticFStar = 1 / 2 := by rfl

/-- Coordinate formula for client `0`'s objective `f_0(x) = (1 / 2) ((x_0 - 1)^2 + x_1^2)`. -/
theorem syntheticObj_zero_eq (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticObj 0 x = (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1) ^ 2) := by
  rw [syntheticObj_def, euclidean_norm_sq_fin2]
  simp [syntheticTarget_zero]

/-- Coordinate formula for client `1`'s objective
`f_1(x) = (1 / 2) ((2 x_0 + 1)^2 + (2 x_1 - 1)^2)`. -/
theorem syntheticObj_one_eq (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticObj 1 x = (1 / 2 : ℝ) * ((2 * x 0 + 1) ^ 2 + (2 * x 1 - 1) ^ 2) := by
  rw [syntheticObj_def, euclidean_norm_sq_fin2]
  simp [syntheticTarget_one]
  ring

/-- Coordinate formula for `syntheticGrad 0 x = (x_0 - 1, x_1)`. -/
theorem syntheticGrad_zero_eq (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticGrad 0 x = WithLp.toLp 2 ![x 0 - 1, x 1] := by
  ext j
  fin_cases j <;> simp [syntheticGrad_def, syntheticTarget_zero]

/-- Coordinate formula for `syntheticGrad 1 x = (4 x_0 + 2, 4 x_1 - 2)`. -/
theorem syntheticGrad_one_eq (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticGrad 1 x = WithLp.toLp 2 ![4 * x 0 + 2, 4 * x 1 - 2] := by
  ext j
  fin_cases j <;> simp [syntheticGrad_def, syntheticTarget_one] <;> ring

/-- Exact quadratic expansion `f(x) = (5 / 4) ‖x - x^⋆‖^2 + f^⋆` of `globalObj syntheticObj`. -/
theorem globalObj_syntheticObj_eq (x : EuclideanSpace ℝ (Fin 2)) :
    globalObj syntheticObj x = (5 / 4 : ℝ) * ‖x - syntheticOptX‖ ^ 2 + syntheticFStar := by
  rw [globalObj_def, Fin.sum_univ_two, syntheticObj_zero_eq, syntheticObj_one_eq,
    euclidean_norm_sq_fin2, syntheticOptX_def, syntheticFStar_def]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  ring

/-- `globalObj syntheticObj` attains `syntheticFStar` at `syntheticOptX`. -/
@[simp, grind =] theorem globalObj_syntheticObj_optX :
    globalObj syntheticObj syntheticOptX = syntheticFStar := by
  rw [globalObj_syntheticObj_eq, sub_self, norm_zero]
  ring

/-- `syntheticFStar` is a global lower bound on `globalObj syntheticObj`. -/
theorem syntheticFStar_le_globalObj (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticFStar ≤ globalObj syntheticObj x := by
  rw [globalObj_syntheticObj_eq]
  linarith [sq_nonneg ‖x - syntheticOptX‖]

/-- Initial suboptimality gap at `x₀ = 0` is `globalObj syntheticObj 0 - syntheticFStar = 1 / 4`. -/
theorem globalObj_syntheticObj_zero_sub :
    globalObj syntheticObj 0 - syntheticFStar = 1 / 4 := by
  rw [globalObj_syntheticObj_eq, zero_sub, norm_neg, euclidean_norm_sq_fin2, syntheticOptX_def]
  norm_num

/-- Exact linear formula `∇f(x) = (5 / 2) • (x - x^⋆)` for `globalGrad syntheticGrad`. -/
theorem globalGrad_syntheticGrad_eq (x : EuclideanSpace ℝ (Fin 2)) :
    globalGrad syntheticGrad x = (5 / 2 : ℝ) • (x - syntheticOptX) := by
  ext j
  rw [globalGrad_def, Fin.sum_univ_two, syntheticGrad_zero_eq, syntheticGrad_one_eq,
    syntheticOptX_def]
  fin_cases j <;> simp <;> ring

/-- Non-zero client gradient heterogeneity at the global minimizer `x^⋆`:
`∇f_0(x^⋆) = (-6 / 5, 2 / 5) ≠ (6 / 5, -2 / 5) = ∇f_1(x^⋆)`. -/
theorem syntheticGrad_heterogeneous_at_optX :
    syntheticGrad 0 syntheticOptX ≠ syntheticGrad 1 syntheticOptX := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [syntheticGrad_zero_eq, syntheticGrad_one_eq, syntheticOptX_def] at h0
  norm_num at h0

/-- Non-zero client gradient heterogeneity at the initial iterate `x₀ = 0`. -/
theorem syntheticGrad_heterogeneous_at_zero :
    syntheticGrad 0 0 ≠ syntheticGrad 1 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [syntheticGrad_zero_eq, syntheticGrad_one_eq] at h0
  norm_num at h0

/-- Each local objective `syntheticObj i` has Fréchet derivative `innerSL ℝ (syntheticGrad i x)`
at every `x ∈ ℝ^2`. -/
theorem hasFDerivAt_syntheticObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (syntheticObj i) (innerSL ℝ (syntheticGrad i x)) x := by
  let a : ℝ := (i : ℝ) + 1
  let b : EuclideanSpace ℝ (Fin 2) := syntheticTarget i
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * p0 z - b 0) (a • p0) x :=
    ((p0.hasFDerivAt (x := x)).const_mul a).sub_const (b 0)
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * p1 z - b 1) (a • p1) x :=
    ((p1.hasFDerivAt (x := x)).const_mul a).sub_const (b 1)
  have hquad : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ((a * p0 z - b 0) * (a * p0 z - b 0) +
          (a * p1 z - b 1) * (a * p1 z - b 1)))
      ((1 / 2 : ℝ) • (((a * p0 x - b 0) • (a • p0) + (a * p0 x - b 0) • (a • p0)) +
        ((a * p1 x - b 1) • (a • p1) + (a * p1 x - b 1) • (a • p1)))) x :=
    ((hp0.mul hp0).add (hp1.mul hp1)).const_mul (1 / 2 : ℝ)
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ((a * p0 z - b 0) * (a * p0 z - b 0) +
        (a * p1 z - b 1) * (a * p1 z - b 1))) = syntheticObj i := by
    ext z
    rw [syntheticObj_def, euclidean_norm_sq_fin2]
    simp [a, b, p0, p1, sq]
  rw [hfun] at hquad
  refine hquad.congr_fderiv ?_
  ext v
  simp [a, b, p0, p1, syntheticGrad_def, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `syntheticObj` is locally `4`-smooth with exact gradients `syntheticGrad`. -/
theorem isLocalSmooth_syntheticObj : IsLocalSmooth 4 syntheticObj syntheticGrad := by
  refine isLocalSmooth_iff.2 ⟨by norm_num, fun i ↦ ⟨by norm_num, hasFDerivAt_syntheticObj i, ?_⟩⟩
  intro x y
  have hdiff : syntheticGrad i x - syntheticGrad i y = (((i : ℝ) + 1) ^ 2) • (x - y) := by
    ext j
    simp [syntheticGrad_def]
    ring
  have ha2_le : ((i : ℝ) + 1) ^ 2 ≤ 4 := by
    fin_cases i <;> norm_num
  rw [hdiff, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right ha2_le (norm_nonneg _)

/-- `globalObj syntheticObj` satisfies the `(5 / 2)`-Polyak–Łojasiewicz inequality with optimal
value `syntheticFStar = 1 / 2` (`μ = 5 / 2 < 4 = L`). -/
theorem isPolyakLojasiewicz_syntheticObj :
    TauCeti.IsPolyakLojasiewicz (5 / 2) syntheticFStar
      (globalObj syntheticObj) (globalGrad syntheticGrad) := by
  refine TauCeti.isPolyakLojasiewicz_iff.2
    ⟨by norm_num, fun x ↦ ⟨syntheticFStar_le_globalObj x, ?_⟩⟩
  rw [globalObj_syntheticObj_eq, globalGrad_syntheticGrad_eq, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2), mul_pow]
  linarith [sq_nonneg ‖x - syntheticOptX‖]

end SyntheticLeastSquares

/-! ### 3. Countable-horizon product probability space via `Measure.infinitePi` -/

section SyntheticInfinitePi

/-- Countable index of independent two-coin draws driving initial mini-batch gradients, primal
`Rand-1` compressors, tracking `Rand-1` compressors, and online stochastic gradients. -/
inductive SyntheticCoinIdx (B_init : ℕ) : Type
  | init (b : Fin B_init) (i : Fin 2)
  | ch (t : ℕ) (i : Fin 2)
  | cg (t : ℕ) (i : Fin 2)
  | grad (t : ℕ) (i : Fin 2)
  deriving DecidableEq

private def syntheticCoinIdxToSum (B_init : ℕ) :
    SyntheticCoinIdx B_init →
      (Fin B_init × Fin 2) ⊕ (ℕ × Fin 2) ⊕ (ℕ × Fin 2) ⊕ (ℕ × Fin 2)
  | .init b i => Sum.inl (b, i)
  | .ch t i => Sum.inr (Sum.inl (t, i))
  | .cg t i => Sum.inr (Sum.inr (Sum.inl (t, i)))
  | .grad t i => Sum.inr (Sum.inr (Sum.inr (t, i)))

private lemma syntheticCoinIdxToSum_injective (B_init : ℕ) :
    Function.Injective (syntheticCoinIdxToSum B_init) := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- `SyntheticCoinIdx B_init` is countable for every `B_init : ℕ`. -/
instance instCountableSyntheticCoinIdx (B_init : ℕ) : Countable (SyntheticCoinIdx B_init) :=
  (syntheticCoinIdxToSum_injective B_init).countable

/-- Uniform probability measure `(1 / 4) • Measure.count` on a pair of fair coins `Bool × Bool`. -/
def syntheticPairMeasure : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

/-- Defining formula for `syntheticPairMeasure`. -/
theorem syntheticPairMeasure_def :
    syntheticPairMeasure = (4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool)) := by rfl

/-- `syntheticPairMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureSyntheticPairMeasure :
    IsProbabilityMeasure syntheticPairMeasure := by
  constructor
  rw [syntheticPairMeasure_def, smul_apply, Measure.count_univ]
  have hcard : ENat.card (Bool × Bool) = 4 := by simp
  rw [hcard]
  change (4 : ℝ≥0∞)⁻¹ * 4 = 1
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma syntheticPairMeasure_singleton (p : Bool × Bool) :
    syntheticPairMeasure.real {p} = 1 / 4 := by
  rw [measureReal_def, syntheticPairMeasure_def, smul_apply, Measure.count_singleton,
    smul_eq_mul, mul_one, ENNReal.toReal_inv]
  norm_num

private lemma integral_syntheticPairMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Bool × Bool → E) :
    (∫ p, h p ∂syntheticPairMeasure) = (1 / 4 : ℝ) • ∑ p : Bool × Bool, h p := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [syntheticPairMeasure_singleton, ← Finset.smul_sum]

/-- Countable-horizon sample space `SyntheticCoinIdx B_init → Bool × Bool`. -/
abbrev SyntheticSampleSpace (B_init : ℕ) : Type :=
  SyntheticCoinIdx B_init → Bool × Bool

/-- Infinite product probability measure on `SyntheticSampleSpace B_init` with independent
uniform `Bool × Bool` marginals at every index. -/
def syntheticMeasure (B_init : ℕ) : Measure (SyntheticSampleSpace B_init) :=
  Measure.infinitePi (fun _ ↦ syntheticPairMeasure)

/-- Defining formula for `syntheticMeasure`. -/
theorem syntheticMeasure_def (B_init : ℕ) :
    syntheticMeasure B_init = Measure.infinitePi (fun _ ↦ syntheticPairMeasure) := by rfl

/-- `syntheticMeasure B_init` is a probability measure. -/
instance instIsProbabilityMeasureSyntheticMeasure (B_init : ℕ) :
    IsProbabilityMeasure (syntheticMeasure B_init) := by
  rw [syntheticMeasure_def]
  infer_instance

/-- Uniform coordinate decoder `Bool × Bool → Fin 2` mapping `(true, _) ↦ 1` and
`(false, _) ↦ 0`. -/
def coinToFin2 (p : Bool × Bool) : Fin 2 :=
  if p.1 then 1 else 0

/-- Defining formula for `coinToFin2`. -/
theorem coinToFin2_def (p : Bool × Bool) :
    coinToFin2 p = if p.1 then 1 else 0 := by rfl

/-- Mean-zero unit-norm Rademacher noise vector `(±3 / 5, ±4 / 5) ∈ ℝ^2` (`σ = 1`). -/
def coinToNoiseVec (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(if p.1 then (3 / 5 : ℝ) else -3 / 5), (if p.2 then (4 / 5 : ℝ) else -4 / 5)]

/-- Defining formula for `coinToNoiseVec`. -/
theorem coinToNoiseVec_def (p : Bool × Bool) :
    coinToNoiseVec p =
      WithLp.toLp 2
        ![(if p.1 then (3 / 5 : ℝ) else -3 / 5), (if p.2 then (4 / 5 : ℝ) else -4 / 5)] := by
  rfl

/-- Every realization of `coinToNoiseVec p` has exact unit squared Euclidean norm
`(3 / 5)^2 + (4 / 5)^2 = 1`. -/
@[simp, grind =] theorem norm_coinToNoiseVec_sq (p : Bool × Bool) :
    ‖coinToNoiseVec p‖ ^ 2 = 1 := by
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> norm_num [coinToNoiseVec_def, euclidean_norm_sq_fin2]

/-- Every realization of `coinToNoiseVec p` has norm at most `1`. -/
theorem norm_coinToNoiseVec_le_one (p : Bool × Bool) : ‖coinToNoiseVec p‖ ≤ 1 := by
  nlinarith [norm_coinToNoiseVec_sq p, norm_nonneg (coinToNoiseVec p)]

private lemma sum_coinToNoiseVec_eq_zero :
    (∑ p : Bool × Bool, coinToNoiseVec p) = 0 := by
  ext j
  rw [Fintype.sum_prod_type]
  fin_cases j <;> simp [coinToNoiseVec_def] <;> ring

private lemma map_eval_syntheticMeasure (B_init : ℕ) (κ : SyntheticCoinIdx B_init) :
    (syntheticMeasure B_init).map (fun ω ↦ ω κ) = syntheticPairMeasure := by
  rw [syntheticMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : SyntheticCoinIdx B_init ↦ syntheticPairMeasure) κ

private lemma memLp_coinToNoiseVec_eval (B_init : ℕ) (κ : SyntheticCoinIdx B_init) :
    MemLp (fun ω : SyntheticSampleSpace B_init ↦ coinToNoiseVec (ω κ)) 2
      (syntheticMeasure B_init) := by
  have hm : Measurable (fun ω : SyntheticSampleSpace B_init ↦ coinToNoiseVec (ω κ)) :=
    (Measurable.of_discrete (f := coinToNoiseVec)).comp (measurable_pi_apply κ)
  exact MemLp.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ norm_coinToNoiseVec_le_one (ω κ))

private lemma integral_coinToNoiseVec_eval_eq_zero (B_init : ℕ) (κ : SyntheticCoinIdx B_init) :
    (∫ ω, coinToNoiseVec (ω κ) ∂syntheticMeasure B_init) = 0 := by
  have hm : AEStronglyMeasurable coinToNoiseVec
      ((syntheticMeasure B_init).map (fun ω ↦ ω κ)) :=
    (Measurable.of_discrete (f := coinToNoiseVec)).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply κ).aemeasurable hm,
    map_eval_syntheticMeasure B_init κ, integral_syntheticPairMeasure,
    sum_coinToNoiseVec_eq_zero, smul_zero]

private lemma coinToFin2_eval_prob (B_init : ℕ) (κ : SyntheticCoinIdx B_init) (k : Fin 2) :
    (syntheticMeasure B_init).real {ω | coinToFin2 (ω κ) = k} = (2 : ℝ)⁻¹ := by
  have hpre : {ω : SyntheticSampleSpace B_init | coinToFin2 (ω κ) = k} =
      (fun ω ↦ ω κ) ⁻¹' {p : Bool × Bool | coinToFin2 p = k} := rfl
  have hms : MeasurableSet {p : Bool × Bool | coinToFin2 p = k} := .of_discrete
  rw [measureReal_def, hpre, ← Measure.map_apply (measurable_pi_apply κ) hms,
    map_eval_syntheticMeasure B_init κ, ← measureReal_def, ← integral_indicator_one hms,
    integral_syntheticPairMeasure, Fintype.sum_prod_type]
  fin_cases k <;>
    simp only [Fintype.sum_bool, Set.indicator, Set.mem_ofPred_eq, coinToFin2_def, Pi.one_apply,
      smul_eq_mul] <;>
    norm_num

/-- Primal `Rand-1` compression family driven by coin `.ch t i` (`α = 1 / 2`). -/
def syntheticCh (B_init : ℕ) (t : ℕ) (i : Fin 2) (ω : SyntheticSampleSpace B_init)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  randOneCompressor (coinToFin2 (ω (.ch t i))) x

/-- Defining formula for `syntheticCh`. -/
theorem syntheticCh_def (B_init : ℕ) (t : ℕ) (i : Fin 2) (ω : SyntheticSampleSpace B_init)
    (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticCh B_init t i ω x = randOneCompressor (coinToFin2 (ω (.ch t i))) x := by rfl

/-- Gradient-tracking `Rand-1` compression family driven by coin `.cg t i` (`α = 1 / 2`). -/
def syntheticCg (B_init : ℕ) (t : ℕ) (i : Fin 2) (ω : SyntheticSampleSpace B_init)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  randOneCompressor (coinToFin2 (ω (.cg t i))) x

/-- Defining formula for `syntheticCg`. -/
theorem syntheticCg_def (B_init : ℕ) (t : ℕ) (i : Fin 2) (ω : SyntheticSampleSpace B_init)
    (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticCg B_init t i ω x = randOneCompressor (coinToFin2 (ω (.cg t i))) x := by rfl

/-- Online additive-noise stochastic gradient oracle `g_i^t(x, ω) = ∇f_i(x) + ξ_i^t(ω)` driven
by coin `.grad t i` (`σ = 1`, `ℓ = 4`). -/
def syntheticGradOracle (B_init : ℕ) (t : ℕ) (i : Fin 2) (ω : SyntheticSampleSpace B_init)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  syntheticGrad i x + coinToNoiseVec (ω (.grad t i))

/-- Defining formula for `syntheticGradOracle`. -/
theorem syntheticGradOracle_def (B_init : ℕ) (t : ℕ) (i : Fin 2)
    (ω : SyntheticSampleSpace B_init) (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticGradOracle B_init t i ω x = syntheticGrad i x + coinToNoiseVec (ω (.grad t i)) := by
  rfl

/-- Initial mini-batch additive-noise stochastic gradient oracle driven by coin `.init b i`
(`σ = 1`). -/
def syntheticInitOracle (B_init : ℕ) (b : Fin B_init) (i : Fin 2)
    (ω : SyntheticSampleSpace B_init) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  syntheticGrad i x + coinToNoiseVec (ω (.init b i))

/-- Defining formula for `syntheticInitOracle`. -/
theorem syntheticInitOracle_def (B_init : ℕ) (b : Fin B_init) (i : Fin 2)
    (ω : SyntheticSampleSpace B_init) (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticInitOracle B_init b i ω x =
      syntheticGrad i x + coinToNoiseVec (ω (.init b i)) := by rfl

/-- Exact unit variance `𝔼[‖g_i^t(x) - ∇f_i(x)‖^2] = 1` of `syntheticGradOracle`, confirming
non-degenerate noise `σ = 1 > 0`. -/
theorem syntheticGradOracle_exact_variance (B_init : ℕ) (t : ℕ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, ‖syntheticGradOracle B_init t i ω x - syntheticGrad i x‖ ^ 2
      ∂syntheticMeasure B_init) = 1 := by
  simp [syntheticGradOracle_def, integral_const]

/-! ### 4. Finite-coin history restriction and independence -/

private def initCoins (B_init : ℕ) : Finset (SyntheticCoinIdx B_init) :=
  (Finset.univ : Finset (Fin B_init × Fin 2)).image fun p ↦ .init p.1 p.2

private def stepCoins (B_init : ℕ) (s : ℕ) : Finset (SyntheticCoinIdx B_init) :=
  ((Finset.univ : Finset (Fin 2)).image (.ch s) ∪
    (Finset.univ : Finset (Fin 2)).image (.cg s)) ∪
    (Finset.univ : Finset (Fin 2)).image (.grad s)

private def histCoins (B_init : ℕ) (t : ℕ) : Finset (SyntheticCoinIdx B_init) :=
  initCoins B_init ∪ (Finset.range t).biUnion (stepCoins B_init)

private def postGradCoins (B_init : ℕ) (t : ℕ) : Finset (SyntheticCoinIdx B_init) :=
  histCoins B_init t ∪ (Finset.univ : Finset (Fin 2)).image (.grad t)

private lemma mem_histCoins_init (B_init : ℕ) (t : ℕ) (b : Fin B_init) (i : Fin 2) :
    .init b i ∈ histCoins B_init t := by
  refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)

private lemma mem_histCoins_ch {B_init t s : ℕ} (hs : s < t) (i : Fin 2) :
    .ch s i ∈ histCoins B_init t := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, ?_⟩)
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp)))

private lemma mem_histCoins_cg {B_init t s : ℕ} (hs : s < t) (i : Fin 2) :
    .cg s i ∈ histCoins B_init t := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, ?_⟩)
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp)))

private lemma mem_histCoins_grad {B_init t s : ℕ} (hs : s < t) (i : Fin 2) :
    .grad s i ∈ histCoins B_init t := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, ?_⟩)
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))

private lemma ch_notMem_histCoins (B_init : ℕ) (t : ℕ) (i : Fin 2) :
    .ch t i ∉ histCoins B_init t := by
  simp [histCoins, initCoins, stepCoins]

private lemma grad_notMem_histCoins (B_init : ℕ) (t : ℕ) (i : Fin 2) :
    .grad t i ∉ histCoins B_init t := by
  simp [histCoins, initCoins, stepCoins]

private lemma cg_notMem_postGradCoins (B_init : ℕ) (t : ℕ) (i : Fin 2) :
    .cg t i ∉ postGradCoins B_init t := by
  simp [postGradCoins, histCoins, initCoins, stepCoins]

private def extendCoins {B_init : ℕ} (S : Finset (SyntheticCoinIdx B_init))
    (r : S → Bool × Bool) : SyntheticSampleSpace B_init :=
  fun κ ↦ if h : κ ∈ S then r ⟨κ, h⟩ else (false, false)

private lemma sameHistory_of_eq_on_histCoins {B_init : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2))
    {t : ℕ} {ω₁ ω₂ : SyntheticSampleSpace B_init}
    (heq : ∀ κ ∈ histCoins B_init t, ω₁ κ = ω₂ κ) :
    SameHistory (batchInitState B_init (syntheticInitOracle B_init) x₀)
      (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init) t ω₁ ω₂ := by
  refine sameHistory_iff.2 ⟨?_, fun s hs i ↦ ⟨?_, ?_, ?_⟩⟩
  · have hM : batchAvgGradMatrix B_init (syntheticInitOracle B_init) ω₁ (replicateCol x₀) =
        batchAvgGradMatrix B_init (syntheticInitOracle B_init) ω₂ (replicateCol x₀) := by
      rw [batchAvgGradMatrix_def, batchAvgGradMatrix_def]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ext j i
      simp [stochGradMatrix_def, syntheticInitOracle_def, heq _ (mem_histCoins_init B_init t b i)]
    rw [batchInitState_def, batchInitState_def, hM]
  · ext x j
    simp [syntheticCh_def, heq _ (mem_histCoins_ch hs i)]
  · ext x j
    simp [syntheticCg_def, heq _ (mem_histCoins_cg hs i)]
  · ext x j
    simp [syntheticGradOracle_def, heq _ (mem_histCoins_grad hs i)]

private lemma samePostGradHistory_of_eq_on_postGradCoins {B_init : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℕ} {ω₁ ω₂ : SyntheticSampleSpace B_init}
    (heq : ∀ κ ∈ postGradCoins B_init t, ω₁ κ = ω₂ κ) :
    SamePostGradHistory (batchInitState B_init (syntheticInitOracle B_init) x₀)
      (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init) t ω₁ ω₂ := by
  refine samePostGradHistory_iff.2 ⟨sameHistory_of_eq_on_histCoins x₀ fun κ hκ ↦
    heq κ (Finset.mem_union_left _ hκ), fun i ↦ ?_⟩
  have hmem : .grad t i ∈ postGradCoins B_init t :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  ext x j
  simp [syntheticGradOracle_def, heq _ hmem]

private lemma indepFun_restrict_of_notMem {B_init : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {S : Finset (SyntheticCoinIdx B_init)} {κ₀ : SyntheticCoinIdx B_init} (hκ₀ : κ₀ ∉ S)
    {Y : SyntheticSampleSpace B_init → α}
    (hY_eq : ∀ ω : SyntheticSampleSpace B_init, Y ω = Y (extendCoins S (fun κ ↦ ω κ.1)))
    (f : Bool × Bool → β) :
    Y ⟂ᵢ[syntheticMeasure B_init] (fun ω ↦ f (ω κ₀)) := by
  have hiind : iIndepFun (fun κ (ω : SyntheticSampleSpace B_init) ↦ ω κ)
      (syntheticMeasure B_init) := by
    rw [syntheticMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : SyntheticCoinIdx B_init ↦ syntheticPairMeasure)
      (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
  have hdisj : Disjoint S ({κ₀} : Finset (SyntheticCoinIdx B_init)) :=
    Finset.disjoint_singleton_right.2 hκ₀
  have hfin := hiind.indepFun_finset S ({κ₀} : Finset (SyntheticCoinIdx B_init)) hdisj
    (fun κ ↦ measurable_pi_apply κ)
  let φ : (S → Bool × Bool) → α := fun r ↦ Y (extendCoins S r)
  let ψ : (({κ₀} : Finset (SyntheticCoinIdx B_init)) → Bool × Bool) → β :=
    fun r ↦ f (r ⟨κ₀, Finset.mem_singleton_self κ₀⟩)
  have hcomp := hfin.comp (Measurable.of_discrete : Measurable φ)
    (Measurable.of_discrete : Measurable ψ)
  exact hcomp.congr (Filter.Eventually.of_forall fun ω ↦ (hY_eq ω).symm)
    Filter.EventuallyEq.rfl

private lemma indepFun_of_dependsOnHistory {B_init : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℕ} {Y : SyntheticSampleSpace B_init → α}
    (hdY : DependsOnHistory (batchInitState B_init (syntheticInitOracle B_init) x₀)
      (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init) t Y)
    {κ₀ : SyntheticCoinIdx B_init} (hκ₀ : κ₀ ∉ histCoins B_init t) (f : Bool × Bool → β) :
    Y ⟂ᵢ[syntheticMeasure B_init] (fun ω ↦ f (ω κ₀)) := by
  refine indepFun_restrict_of_notMem hκ₀ (fun ω ↦ ?_) f
  rw [dependsOnHistory_def] at hdY
  exact hdY (sameHistory_of_eq_on_histCoins x₀ fun κ hκ ↦ by simp [extendCoins, hκ])

private lemma indepFun_of_dependsOnPostGradHistory {B_init : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℕ} {Y : SyntheticSampleSpace B_init → α}
    (hdY : DependsOnPostGradHistory (batchInitState B_init (syntheticInitOracle B_init) x₀)
      (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init) t Y)
    {κ₀ : SyntheticCoinIdx B_init} (hκ₀ : κ₀ ∉ postGradCoins B_init t) (f : Bool × Bool → β) :
    Y ⟂ᵢ[syntheticMeasure B_init] (fun ω ↦ f (ω κ₀)) := by
  refine indepFun_restrict_of_notMem hκ₀ (fun ω ↦ ?_) f
  rw [dependsOnPostGradHistory_def] at hdY
  exact hdY (samePostGradHistory_of_eq_on_postGradCoins x₀ fun κ hκ ↦ by simp [extendCoins, hκ])

private lemma integral_inner_coinToNoiseVec_eq_zero {B_init : ℕ}
    {U : SyntheticSampleSpace B_init → EuclideanSpace ℝ (Fin 2)}
    {κ : SyntheticCoinIdx B_init}
    (hU : MemLp U 2 (syntheticMeasure B_init))
    (hind : U ⟂ᵢ[syntheticMeasure B_init] (fun ω ↦ coinToNoiseVec (ω κ))) :
    (∫ ω, ⟪U ω, coinToNoiseVec (ω κ)⟫_ℝ ∂syntheticMeasure B_init) = 0 := by
  have hbil := hind.integral_bilin (hU.integrable one_le_two)
    ((memLp_coinToNoiseVec_eval B_init κ).integrable one_le_two) (innerSL ℝ)
  change (∫ ω, ⟪U ω, coinToNoiseVec (ω κ)⟫_ℝ ∂syntheticMeasure B_init) =
    ⟪∫ x, U x ∂syntheticMeasure B_init,
      ∫ x, coinToNoiseVec (x κ) ∂syntheticMeasure B_init⟫_ℝ at hbil
  rw [integral_coinToNoiseVec_eval_eq_zero B_init κ, inner_zero_right] at hbil
  exact hbil

private lemma indepFun_eval_ne {B_init : ℕ} {κ₁ κ₂ : SyntheticCoinIdx B_init} (hne : κ₁ ≠ κ₂) :
    (fun ω : SyntheticSampleSpace B_init ↦ coinToNoiseVec (ω κ₁)) ⟂ᵢ[syntheticMeasure B_init]
      (fun ω ↦ coinToNoiseVec (ω κ₂)) := by
  refine indepFun_restrict_of_notMem (S := {κ₁}) (Finset.notMem_singleton.2 hne.symm)
    (fun (ω : SyntheticSampleSpace B_init) ↦ ?_) coinToNoiseVec
  simp [extendCoins]

/-! ### 5. Verification of joint compressor and stochastic oracle assumptions -/

/-- `syntheticInitOracle B_init` satisfies `IsInitBatchGradOracle` with `σ = 1`. -/
theorem isInitBatchGradOracle_syntheticInitOracle (B_init : ℕ) :
    IsInitBatchGradOracle B_init syntheticGrad (syntheticInitOracle B_init)
      (syntheticMeasure B_init) 1 := by
  refine isInitBatchGradOracle_iff.2 ⟨zero_le_one, fun b ↦ ?_, fun b₁ b₂ i₁ i₂ hne x ↦ ?_⟩
  · refine isStochasticGradOracle_iff.2 ⟨zero_le_one, fun i x ↦ ?_⟩
    have hZ := memLp_coinToNoiseVec_eval B_init (.init b i)
    refine ⟨?_, fun u ↦ ?_, ?_⟩
    · simp_rw [syntheticInitOracle_def]
      exact (memLp_const (syntheticGrad i x)).add hZ
    · simp_rw [syntheticInitOracle_def, add_sub_cancel_left]
      exact integral_inner_coinToNoiseVec_eq_zero (memLp_const u)
        (indepFun_const_left u _)
    · simp [syntheticInitOracle_def, integral_const]
  · have hκ : (SyntheticCoinIdx.init b₁ i₁ : SyntheticCoinIdx B_init) ≠ .init b₂ i₂ := by
      intro h; cases h; exact hne rfl
    simp_rw [syntheticInitOracle_def, add_sub_cancel_left]
    exact integral_inner_coinToNoiseVec_eq_zero
      (memLp_coinToNoiseVec_eval B_init (.init b₁ i₁)) (indepFun_eval_ne hκ)

/-- `syntheticCh B_init` satisfies `IsAdaptedContractiveCompressor` with `α = 1 / 2`. -/
theorem isAdaptedContractiveCompressor_syntheticCh (B_init : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsAdaptedContractiveCompressor (syntheticCh B_init) (syntheticMeasure B_init)
      (DependsOnHistory (batchInitState B_init (syntheticInitOracle B_init) x₀)
        (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init))
      (1 / 2) := by
  simpa [syntheticCh_def] using
    isAdaptedContractiveCompressor_randOneCompressor (d := 2) (n := 2)
      (fun t i (ω : SyntheticSampleSpace B_init) ↦ coinToFin2 (ω (.ch t i)))
      (μ := syntheticMeasure B_init)
      (fun t i ↦ (Measurable.of_discrete (f := coinToFin2)).comp
        (measurable_pi_apply (SyntheticCoinIdx.ch t i)))
      (fun t i k ↦ coinToFin2_eval_prob B_init (.ch t i) k)
      (fun t i Y _ hdY ↦ (indepFun_of_dependsOnHistory x₀ hdY
        (ch_notMem_histCoins B_init t i) coinToFin2).symm)

/-- `syntheticCg B_init` satisfies `IsAdaptedContractiveCompressor` with `α = 1 / 2`. -/
theorem isAdaptedContractiveCompressor_syntheticCg (B_init : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsAdaptedContractiveCompressor (syntheticCg B_init) (syntheticMeasure B_init)
      (DependsOnPostGradHistory (batchInitState B_init (syntheticInitOracle B_init) x₀)
        (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init))
      (1 / 2) := by
  simpa [syntheticCg_def] using
    isAdaptedContractiveCompressor_randOneCompressor (d := 2) (n := 2)
      (fun t i (ω : SyntheticSampleSpace B_init) ↦ coinToFin2 (ω (.cg t i)))
      (μ := syntheticMeasure B_init)
      (fun t i ↦ (Measurable.of_discrete (f := coinToFin2)).comp
        (measurable_pi_apply (SyntheticCoinIdx.cg t i)))
      (fun t i k ↦ coinToFin2_eval_prob B_init (.cg t i) k)
      (fun t i Y _ hdY ↦ (indepFun_of_dependsOnPostGradHistory x₀ hdY
        (cg_notMem_postGradCoins B_init t i) coinToFin2).symm)

/-- `syntheticGradOracle B_init` satisfies `IsAdaptedStochasticGradOracle` with `σ = 1`. -/
theorem isAdaptedStochasticGradOracle_syntheticGradOracle (B_init : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsAdaptedStochasticGradOracle syntheticGrad
      (batchInitState B_init (syntheticInitOracle B_init) x₀)
      (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init)
      (syntheticMeasure B_init) 1 := by
  refine isAdaptedStochasticGradOracle_iff.2
    ⟨zero_le_one, fun t i Y U hY hU _ hdU ↦ ?_, fun t i j hij Y₁ Y₂ _ _ _ _ ↦ ?_⟩
  · have hgradY : MemLp (fun ω ↦ syntheticGrad i (Y ω)) 2 (syntheticMeasure B_init) := by
      simp_rw [syntheticGrad_def]
      exact ((hY.const_smul ((i : ℝ) + 1)).sub (memLp_const (syntheticTarget i))).const_smul
        ((i : ℝ) + 1)
    have hZ := memLp_coinToNoiseVec_eval B_init (.grad t i)
    refine ⟨?_, hgradY, ?_, ?_⟩
    · simp_rw [syntheticGradOracle_def]
      exact hgradY.add hZ
    · simp_rw [syntheticGradOracle_def, add_sub_cancel_left]
      exact integral_inner_coinToNoiseVec_eq_zero hU
        (indepFun_of_dependsOnHistory x₀ hdU (grad_notMem_histCoins B_init t i) coinToNoiseVec)
    · simp [syntheticGradOracle_def, integral_const]
  · have hκ : (SyntheticCoinIdx.grad t i : SyntheticCoinIdx B_init) ≠ .grad t j := by
      intro h; cases h; exact hij rfl
    simp_rw [syntheticGradOracle_def, add_sub_cancel_left]
    exact integral_inner_coinToNoiseVec_eq_zero
      (memLp_coinToNoiseVec_eval B_init (.grad t i)) (indepFun_eval_ne hκ)

/-- `syntheticGradOracle B_init` satisfies `IsAdaptedMeanSquaredSmooth` with `ℓ = 4`. -/
theorem isAdaptedMeanSquaredSmooth_syntheticGradOracle (B_init : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsAdaptedMeanSquaredSmooth (batchInitState B_init (syntheticInitOracle B_init) x₀)
      (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init)
      (syntheticMeasure B_init) 4 := by
  refine isAdaptedMeanSquaredSmooth_iff.2 ⟨by norm_num, fun t i X_var Y_var hX hY _ _ ↦ ?_⟩
  have hcancel (ω : SyntheticSampleSpace B_init) :
      syntheticGradOracle B_init t i ω (X_var ω) -
        syntheticGradOracle B_init t i ω (Y_var ω) =
      syntheticGrad i (X_var ω) - syntheticGrad i (Y_var ω) := by
    simp [syntheticGradOracle_def]
  have hgrad_sub : MemLp (fun ω ↦ syntheticGrad i (X_var ω) - syntheticGrad i (Y_var ω)) 2
      (syntheticMeasure B_init) := by
    have hsub (ω : SyntheticSampleSpace B_init) :
        syntheticGrad i (X_var ω) - syntheticGrad i (Y_var ω) =
          (((i : ℝ) + 1) ^ 2) • (X_var ω - Y_var ω) := by
      ext j; simp [syntheticGrad_def]; ring
    simp_rw [hsub]
    exact (hX.sub hY).const_smul (((i : ℝ) + 1) ^ 2)
  have hint_lhs : Integrable
      (fun ω ↦ ‖syntheticGrad i (X_var ω) - syntheticGrad i (Y_var ω)‖ ^ 2)
      (syntheticMeasure B_init) :=
    (memLp_two_iff_integrable_sq_norm hgrad_sub.aestronglyMeasurable).1 hgrad_sub
  have hint_xy : Integrable (fun ω ↦ ‖X_var ω - Y_var ω‖ ^ 2) (syntheticMeasure B_init) :=
    (memLp_two_iff_integrable_sq_norm (hX.sub hY).aestronglyMeasurable).1 (hX.sub hY)
  simp_rw [hcancel]
  rw [← integral_const_mul]
  refine integral_mono hint_lhs (hint_xy.const_mul (4 ^ 2)) fun ω ↦ ?_
  have hlip := isLocalSmooth_syntheticObj.lipschitz i (X_var ω) (Y_var ω)
  exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (by ring)

end SyntheticInfinitePi

/-! ### 6. Unconditional instantiations of Theorems 1, 2, 3 and Remarks 2, 3, 4 -/

section EndToEndInstantiations

private lemma exists_nat_horizon (R : ℝ) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → 0 < T ∧ R ≤ (T : ℝ) := by
  refine ⟨max 1 ⌈R⌉₊, le_max_left 1 _, fun T hT ↦ ⟨by omega, ?_⟩⟩
  exact (Nat.le_ceil R).trans (Nat.cast_le.2 ((le_max_right 1 ⌈R⌉₊).trans hT))

private lemma exists_nat_batch {c : ℝ} (hc : 0 < c) :
    ∃ B_init : ℕ, 1 ≤ B_init ∧ (1 : ℝ) ^ 2 ≤ (B_init : ℝ) * c := by
  refine ⟨max 1 ⌈c⁻¹⌉₊, le_max_left 1 _, ?_⟩
  have hle : c⁻¹ ≤ ((max 1 ⌈c⁻¹⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil c⁻¹).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hm := mul_le_mul_of_nonneg_right hle hc.le
  rw [inv_mul_cancel₀ hc.ne'] at hm
  linarith

private lemma motefInitDelta0_synthetic_pos :
    0 < motefInitDelta0 syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 0 := by
  rw [motefInitDelta0_def, globalObj_syntheticObj_zero_sub, motefConstC6_def]
  positivity

private lemma motefPLInitDelta0_synthetic_pos :
    0 < motefPLInitDelta0 syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 0 := by
  rw [motefPLInitDelta0_def, globalObj_syntheticObj_zero_sub, motefPLConstB6_def]
  positivity

private lemma motefVRInitDelta0_synthetic_pos :
    0 < motefVRInitDelta0 syntheticObj syntheticGrad syntheticFStar 4 (1 / 2) 0 := by
  rw [motefVRInitDelta0_def, globalObj_syntheticObj_zero_sub, motefVRConstD6_def]
  positivity

/-- End-to-end non-convex stationarity guarantee (`motef_nonconvex_convergence_batchInit`) on the
two-client heterogeneous least-squares `infinitePi` instance from `x₀ = 0`. -/
theorem synthetic_motef_nonconvex_batchInit_convergence {ε : ℝ} (hε : 0 < ε) :
    ∃ B_init : ℕ, 1 ≤ B_init ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let τ := motefOptTau (1 / 2) (1 / 2) 2 4 1 ε
      let γ := motefConstCGam * (1 / 2) * (1 / 2)
      let lmb := motefConstCLmb * (1 / 2) * (1 / 2) ^ 3 * τ
      let η := motefConstCEta * (1 / 2) * (1 / 2) ^ 3 * τ / 4
      let S := motefIter γ η lmb syntheticMixingMatrix
        (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init)
        (batchInitState B_init (syntheticInitOracle B_init) 0)
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        expectedGradSq syntheticGrad (syntheticMeasure B_init) S t ≤ ε ^ 2 := by
  have hΔ := motefInitDelta0_synthetic_pos
  obtain ⟨B_init, hB1, hB_bound⟩ := exists_nat_batch (c :=
    (1 / 2 : ℝ) * 4 * motefInitDelta0 syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 0)
    (by positivity)
  have : NeZero B_init := ⟨by omega⟩
  obtain ⟨T₀, hT0, hT_all⟩ := exists_nat_horizon
    (3 * motefNonconvexConst * 4 *
      motefInitDelta0 syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 0 *
      (1 ^ 2 / ((2 : ℕ) * ε ^ 4) +
        1 / ((1 / 2) * (1 / 2 : ℝ) ^ ((5 : ℝ) / 2) * ε ^ 3) +
        1 / ((1 / 2) * (1 / 2 : ℝ) ^ 3 * ε ^ 2)))
  refine ⟨B_init, hB1, T₀, hT0, fun T hT ↦ ?_⟩
  obtain ⟨hT_pos, hT_le⟩ := hT_all T hT
  exact motef_nonconvex_convergence_batchInit
    syntheticFStar_le_globalObj isMixingMatrix_syntheticMixingMatrix isLocalSmooth_syntheticObj 0
    (isInitBatchGradOracle_syntheticInitOracle B_init)
    (isAdaptedContractiveCompressor_syntheticCh B_init 0)
    (isAdaptedContractiveCompressor_syntheticCg B_init 0)
    (isAdaptedStochasticGradOracle_syntheticGradOracle B_init 0)
    (by linarith) hε hT_pos hT_le

/-- End-to-end unconditional non-convex stationarity and consensus guarantee
(`motef_nonconvex_convergence_general`) with single-sample initialization `B_init = 1` on the
two-client `infinitePi` instance. -/
theorem synthetic_motef_nonconvex_singleInit_convergence {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let s₀ := batchInitState 1 (syntheticInitOracle 1) 0
      let τ := motefOptTau (1 / 2) (1 / 2) 2 4 1 ε
      let γ := motefConstCGam * (1 / 2) * (1 / 2)
      let lmb := motefConstCLmb * (1 / 2) * (1 / 2) ^ 3 * τ
      let η := motefConstCEta * (1 / 2) * (1 / 2) ^ 3 * τ / 4
      let S := motefIter γ η lmb syntheticMixingMatrix
        (syntheticCh 1) (syntheticCg 1) (syntheticGradOracle 1) s₀
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          expectedGradSq syntheticGrad (syntheticMeasure 1) S t ≤ ε ^ 2 ∧
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            expectedGradSq syntheticGrad (syntheticMeasure 1) S t +
          (2 * motefConstC7 * 4 ^ 2 / (motefConstCEta * (1 / 2) ^ 4 * τ ^ 2)) *
            ((T : ℝ)⁻¹ * (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              Omega3_err (syntheticMeasure 1) S t) ≤ ε ^ 2 := by
  let s₀ := batchInitState 1 (syntheticInitOracle 1) 0
  obtain ⟨T₀, hT0, hT_all⟩ := exists_nat_horizon
    (motefNonconvexConst * 4 *
      motefStdLyapunov syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 1
        (syntheticMeasure 1) (fun _ ↦ s₀) 0 *
      (1 ^ 2 / ((2 : ℕ) * ε ^ 4) +
        1 / ((1 / 2) * (1 / 2 : ℝ) ^ ((5 : ℝ) / 2) * ε ^ 3) +
        1 / ((1 / 2) * (1 / 2 : ℝ) ^ 3 * ε ^ 2)))
  refine ⟨T₀, hT0, fun T hT ↦ ?_⟩
  obtain ⟨hT_pos, hT_le⟩ := hT_all T hT
  exact motef_nonconvex_convergence_general
    syntheticFStar_le_globalObj isMixingMatrix_syntheticMixingMatrix isLocalSmooth_syntheticObj
    (isAdaptedContractiveCompressor_syntheticCh 1 0)
    (isAdaptedContractiveCompressor_syntheticCg 1 0)
    (isAdaptedStochasticGradOracle_syntheticGradOracle 1 0)
    (stateMemLp_batchInitState (isInitBatchGradOracle_syntheticInitOracle 1) 0)
    (avgCol_batchInitState_V_eq_M 1 (syntheticInitOracle 1) 0)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp [batchInitState_X])
    hε hT_pos hT_le

/-- End-to-end unconditional Polyak–Łojasiewicz optimality-gap guarantee
(`motef_pl_convergence_batchInit`) on the two-client heterogeneous least-squares `infinitePi`
instance (`μ = 5 / 2`, `L = 4`). -/
theorem synthetic_motef_pl_batchInit_convergence {ε : ℝ} (hε : 0 < ε) :
    ∃ B_init : ℕ, 1 ≤ B_init ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let τ := motefPLOptTau (1 / 2) (1 / 2) 2 (5 / 2) 4 1 ε
      let γ := motefPLConstCGam * (1 / 2) * (1 / 2)
      let lmb := motefPLConstCLmb * (1 / 2) * (1 / 2) ^ 3 * τ
      let η := motefPLConstCEta * (1 / 2) * (1 / 2) ^ 3 * τ / 4
      let S := motefIter γ η lmb syntheticMixingMatrix
        (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init)
        (batchInitState B_init (syntheticInitOracle B_init) 0)
      F_err syntheticObj syntheticFStar (syntheticMeasure B_init) S T ≤ ε := by
  have hΔ := motefPLInitDelta0_synthetic_pos
  obtain ⟨B_init, hB1, hB_bound⟩ := exists_nat_batch (c :=
    (1 / 2 : ℝ) * 4 * motefPLInitDelta0 syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 0)
    (by positivity)
  have : NeZero B_init := ⟨by omega⟩
  obtain ⟨T₀, hT0, hT_all⟩ := exists_nat_horizon
    (motefPLRateConst *
      max 1 (Real.log
        (9 * motefPLInitDelta0 syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 0 / ε)) *
      (4 * 1 ^ 2 / ((5 / 2 : ℝ) ^ 2 * (2 : ℕ) * ε) +
        4 * 1 / ((1 / 2) * (1 / 2 : ℝ) ^ ((5 : ℝ) / 2) *
          (5 / 2 : ℝ) ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
        4 / ((5 / 2) * (1 / 2) * (1 / 2 : ℝ) ^ 3)))
  refine ⟨B_init, hB1, T₀, hT0, fun T hT ↦ ?_⟩
  obtain ⟨_, hT_le⟩ := hT_all T hT
  exact motef_pl_convergence_batchInit
    isMixingMatrix_syntheticMixingMatrix isLocalSmooth_syntheticObj
    isPolyakLojasiewicz_syntheticObj (isInitBatchGradOracle_syntheticInitOracle B_init) 0
    (isAdaptedContractiveCompressor_syntheticCh B_init 0)
    (isAdaptedContractiveCompressor_syntheticCg B_init 0)
    (isAdaptedStochasticGradOracle_syntheticGradOracle B_init 0)
    (by linarith) hε T hT_le

/-- End-to-end unconditional Polyak–Łojasiewicz optimality-gap guarantee
(`motef_pl_convergence_general`) with single-sample initialization `B_init = 1` on the two-client
`infinitePi` instance. -/
theorem synthetic_motef_pl_singleInit_convergence {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let s₀ := batchInitState 1 (syntheticInitOracle 1) 0
      let τ := motefPLOptTau (1 / 2) (1 / 2) 2 (5 / 2) 4 1 ε
      let γ := motefPLConstCGam * (1 / 2) * (1 / 2)
      let lmb := motefPLConstCLmb * (1 / 2) * (1 / 2) ^ 3 * τ
      let η := motefPLConstCEta * (1 / 2) * (1 / 2) ^ 3 * τ / 4
      let S := motefIter γ η lmb syntheticMixingMatrix
        (syntheticCh 1) (syntheticCg 1) (syntheticGradOracle 1) s₀
      F_err syntheticObj syntheticFStar (syntheticMeasure 1) S T ≤ ε := by
  let s₀ := batchInitState 1 (syntheticInitOracle 1) 0
  obtain ⟨T₀, hT0, hT_all⟩ := exists_nat_horizon
    (motefPLRateConst *
      max 1 (Real.log
        (3 * motefPLStdLyapunov syntheticObj syntheticGrad 4 syntheticFStar (1 / 2) 1
          (syntheticMeasure 1) (fun _ ↦ s₀) 0 / ε)) *
      (4 * 1 ^ 2 / ((5 / 2 : ℝ) ^ 2 * (2 : ℕ) * ε) +
        4 * 1 / ((1 / 2) * (1 / 2 : ℝ) ^ ((5 : ℝ) / 2) *
          (5 / 2 : ℝ) ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
        4 / ((5 / 2) * (1 / 2) * (1 / 2 : ℝ) ^ 3)))
  refine ⟨T₀, hT0, fun T hT ↦ ?_⟩
  obtain ⟨_, hT_le⟩ := hT_all T hT
  exact motef_pl_convergence_general
    isMixingMatrix_syntheticMixingMatrix isLocalSmooth_syntheticObj
    isPolyakLojasiewicz_syntheticObj
    (isAdaptedContractiveCompressor_syntheticCh 1 0)
    (isAdaptedContractiveCompressor_syntheticCg 1 0)
    (isAdaptedStochasticGradOracle_syntheticGradOracle 1 0)
    (stateMemLp_batchInitState (isInitBatchGradOracle_syntheticInitOracle 1) 0)
    (avgCol_batchInitState_V_eq_M 1 (syntheticInitOracle 1) 0)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp [batchInitState_X])
    hε T hT_le

/-- End-to-end unconditional variance-reduced stationarity guarantee
(`motefVR_nonconvex_convergence_batchInit`) on the two-client heterogeneous least-squares
`infinitePi` instance (`ℓ = 4`, `σ = 1`). -/
theorem synthetic_motefVR_nonconvex_batchInit_convergence {ε : ℝ} (hε : 0 < ε) :
    ∃ B_init : ℕ, 1 ≤ B_init ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let s₀ := batchInitState B_init (syntheticInitOracle B_init) 0
      let τ := motefVROptTau (1 / 2) (1 / 2) 2 4 1 ε
      let γ := motefVRConstCGam * (1 / 2) * (1 / 2)
      let lmb := motefVRConstCLmb * (1 / 2) ^ 2 * (1 / 2) ^ 6 * τ ^ 2 / 2
      let η := motefVRConstCEta * (1 / 2) * (1 / 2) ^ 3 * τ / 4
      let S := motefVRIter γ η lmb syntheticMixingMatrix
        (syntheticCh B_init) (syntheticCg B_init) (syntheticGradOracle B_init) s₀
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        expectedGradSq syntheticGrad (syntheticMeasure B_init) S t ≤ ε ^ 2 := by
  have hΔ := motefVRInitDelta0_synthetic_pos
  have hτ_pos : 0 < motefVROptTau (1 / 2) (1 / 2) 2 4 1 ε :=
    motefVROptTau_pos (by norm_num) (by norm_num) (by norm_num) hε
  obtain ⟨B_init, hB1, hB_bound⟩ := exists_nat_batch (c :=
    (1 / 2 : ℝ) * (1 / 2) ^ 3 * motefVROptTau (1 / 2) (1 / 2) 2 4 1 ε * 4 *
      motefVRInitDelta0 syntheticObj syntheticGrad syntheticFStar 4 (1 / 2) 0)
    (by positivity)
  have : NeZero B_init := ⟨by omega⟩
  obtain ⟨T₀, hT0, hT_all⟩ := exists_nat_horizon
    (3 * motefVRRateConst * 4 *
      motefVRInitDelta0 syntheticObj syntheticGrad syntheticFStar 4 (1 / 2) 0 *
      (1 / ((2 : ℕ) * ε ^ 3) +
        (1 : ℝ) ^ ((2 : ℝ) / 3) /
          (((2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) *
            (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)) +
        1 / ((1 / 2) * (1 / 2 : ℝ) ^ 3 * ε ^ 2)))
  refine ⟨B_init, hB1, T₀, hT0, fun T hT ↦ ?_⟩
  obtain ⟨hT_pos, hT_le⟩ := hT_all T hT
  have hmvr := motefVR_nonconvex_convergence_batchInit
    syntheticFStar_le_globalObj isMixingMatrix_syntheticMixingMatrix hasFDerivAt_syntheticObj 0
    (isInitBatchGradOracle_syntheticInitOracle B_init)
    (isAdaptedStochasticGradOracle_syntheticGradOracle B_init 0)
    (isAdaptedMeanSquaredSmooth_syntheticGradOracle B_init 0)
    (isAdaptedContractiveCompressor_syntheticCh B_init 0)
    (isAdaptedContractiveCompressor_syntheticCg B_init 0)
    hε (by linarith) hT_pos hT_le
  simpa using hmvr

/-- End-to-end unconditional variance-reduced stationarity guarantee
(`motefVR_nonconvex_convergence_general`) with single-sample initialization `B_init = 1` on the
two-client `infinitePi` instance. -/
theorem synthetic_motefVR_nonconvex_singleInit_convergence {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let s₀ := batchInitState 1 (syntheticInitOracle 1) 0
      let τ := motefVROptTau (1 / 2) (1 / 2) 2 4 1 ε
      let γ := motefVRConstCGam * (1 / 2) * (1 / 2)
      let lmb := motefVRConstCLmb * (1 / 2) ^ 2 * (1 / 2) ^ 6 * τ ^ 2 / 2
      let η := motefVRConstCEta * (1 / 2) * (1 / 2) ^ 3 * τ / 4
      let S := motefVRIter γ η lmb syntheticMixingMatrix
        (syntheticCh 1) (syntheticCg 1) (syntheticGradOracle 1) s₀
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        expectedGradSq syntheticGrad (syntheticMeasure 1) S t ≤ ε ^ 2 := by
  let s₀ := batchInitState 1 (syntheticInitOracle 1) 0
  let τ := motefVROptTau (1 / 2) (1 / 2) 2 4 1 ε
  obtain ⟨T₀, hT0, hT_all⟩ := exists_nat_horizon
    (motefVRRateConst * 4 *
      motefVRStdLyapunov syntheticObj syntheticGrad syntheticFStar 4 (1 / 2) (1 / 2) τ
        (syntheticMeasure 1) (fun _ ↦ s₀) 0 *
      (1 / ((2 : ℕ) * ε ^ 3) +
        (1 : ℝ) ^ ((2 : ℝ) / 3) /
          (((2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) *
            (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)) +
        1 / ((1 / 2) * (1 / 2 : ℝ) ^ 3 * ε ^ 2)))
  refine ⟨T₀, hT0, fun T hT ↦ ?_⟩
  obtain ⟨hT_pos, hT_le⟩ := hT_all T hT
  have hmvr := motefVR_nonconvex_convergence_general
    syntheticFStar_le_globalObj isMixingMatrix_syntheticMixingMatrix hasFDerivAt_syntheticObj
    (isAdaptedStochasticGradOracle_syntheticGradOracle 1 0)
    (isAdaptedMeanSquaredSmooth_syntheticGradOracle 1 0)
    (isAdaptedContractiveCompressor_syntheticCh 1 0)
    (isAdaptedContractiveCompressor_syntheticCg 1 0)
    (stateMemLp_batchInitState (isInitBatchGradOracle_syntheticInitOracle 1) 0)
    (avgCol_batchInitState_V_eq_M 1 (syntheticInitOracle 1) 0)
    hε hT_pos hT_le
  simpa using hmvr

end EndToEndInstantiations

end Papers.arxiv_2405_20114
