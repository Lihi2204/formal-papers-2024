module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06249.Existence
public import Papers.arxiv_2406_06249.PressureAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Parametric Homogeneous Activities and Thermodynamic Pressure

Parametric homogeneous activities `paramActivity d μ J α` with chemical potential `μ`, coupling
constant `J`, and fractional exponent `α ∈ (0, 1)`, together with their finite thermodynamic
pressure `paramPressure d μ J α`, stability threshold `θ* = μ`, monotonicity in `μ` and `J`,
antitone excess pressure `μ ↦ p(μ, J, α) - μ`, and 1-Lipschitz continuity under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_06249.paramActivity`,
  `Papers.arxiv_2406_06249.isHomogeneous_paramActivity`,
  `Papers.arxiv_2406_06249.paramActivity_mono_mu`,
  `Papers.arxiv_2406_06249.paramActivity_antitone_J`,
  `Papers.arxiv_2406_06249.summable_neg_scales_paramActivity`,
  `Papers.arxiv_2406_06249.partitionFn_paramActivity_lt_top`,
  `Papers.arxiv_2406_06249.stabilityThreshold_paramActivity`: parametric homogeneous activity and
  its stability threshold `θ* = μ`.
* `Papers.arxiv_2406_06249.pressureENNReal_paramActivity_lt_top`,
  `Papers.arxiv_2406_06249.paramPressure`,
  `Papers.arxiv_2406_06249.pressure_paramActivity`,
  `Papers.arxiv_2406_06249.partialPressure_le_paramPressure`,
  `Papers.arxiv_2406_06249.tendsto_partialPressure_paramPressure`,
  `Papers.arxiv_2406_06249.le_paramPressure`,
  `Papers.arxiv_2406_06249.paramPressure_mono`,
  `Papers.arxiv_2406_06249.paramPressure_antitone_J`,
  `Papers.arxiv_2406_06249.paramPressure_sub_antitone`,
  `Papers.arxiv_2406_06249.continuous_paramPressure`: finiteness, monotonicity, excess-pressure
  anti-monotonicity, and 1-Lipschitz continuity of `paramPressure`.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v1`), Section 2.3 (parametric activities `z(μ, J, α)`, stability
threshold, and pressure regularity) and Section 3.3 (pressure properties for parametric activities).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section ParametricActivityAndPressure

/-- Parametric homogeneous activity with chemical potential `μ`, coupling constant `J`, and
fractional exponent `α`, supported on scales `0 ≤ B.scale`. -/
noncomputable def paramActivity (d : ℕ) (μ J α : ℝ) (B : HierCube d) : ℝ≥0 :=
  if 0 ≤ B.scale then
    Real.toNNReal (Real.exp ((2 : ℝ) ^ ((d : ℤ) * B.scale) * μ -
      ((2 : ℝ) ^ ((d : ℤ) * B.scale)) ^ α * J))
  else 0

theorem paramActivity_def (d : ℕ) (μ J α : ℝ) (B : HierCube d) :
    paramActivity d μ J α B = if 0 ≤ B.scale then
      Real.toNNReal (Real.exp ((2 : ℝ) ^ ((d : ℤ) * B.scale) * μ -
        ((2 : ℝ) ^ ((d : ℤ) * B.scale)) ^ α * J))
    else 0 := by
  rw [paramActivity]

private lemma two_zpow_rpow_eq (d : ℕ) (α : ℝ) (j : ℤ) :
    ((2 : ℝ) ^ ((d : ℤ) * j)) ^ α = (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) := by
  rw [← Real.rpow_intCast 2 ((d : ℤ) * j), ← Real.rpow_mul zero_le_two]
  congr 1; push_cast; ring

/-- At negative scales, `paramActivity` vanishes. -/
@[simp] theorem paramActivity_of_neg {d : ℕ} (μ J α : ℝ) {B : HierCube d} (h : B.scale < 0) :
    paramActivity d μ J α B = 0 := by
  rw [paramActivity_def, ite_eq_right_iff.2 fun h' ↦ absurd h' (not_le_of_gt h)]

/-- At nonnegative scales, the real coercion of `paramActivity` is an explicit exponential. -/
theorem coe_paramActivity_of_nonneg {d : ℕ} (μ J α : ℝ) {B : HierCube d} (h : 0 ≤ B.scale) :
    (paramActivity d μ J α B : ℝ) = Real.exp ((2 : ℝ) ^ ((d : ℤ) * B.scale) * μ -
      (2 : ℝ) ^ (α * (d : ℝ) * (B.scale : ℝ)) * J) := by
  rw [paramActivity_def, ite_eq_left_iff.2 fun h' ↦ absurd h h',
    Real.coe_toNNReal _ (Real.exp_pos _).le, two_zpow_rpow_eq]

/-- Explicit real coercion of `paramActivity` at nonnegative-scale origin cubes. -/
@[simp] theorem coe_paramActivity_originCube_nat (d : ℕ) (μ J α : ℝ) (n : ℕ) :
    (paramActivity d μ J α (originCube d (n : ℤ)) : ℝ) =
      Real.exp ((2 : ℝ) ^ ((d : ℤ) * (n : ℤ)) * μ -
        (2 : ℝ) ^ (α * (d : ℝ) * (n : ℝ)) * J) := by
  simpa using coe_paramActivity_of_nonneg μ J α (B := originCube d (n : ℤ)) (by simp)

/-- Explicit real coercion of `paramActivity` at the unit cube. -/
@[simp] theorem coe_paramActivity_unitCube (d : ℕ) (μ J α : ℝ) :
    (paramActivity d μ J α (unitCube d) : ℝ) = Real.exp (μ - J) := by
  have h := coe_paramActivity_originCube_nat d μ J α 0
  simpa using h

/-- `paramActivity d μ J α` is homogeneous on hierarchical dyadic cubes. -/
@[simp] theorem isHomogeneous_paramActivity (d : ℕ) (μ J α : ℝ) :
    IsHomogeneous (paramActivity d μ J α) := by
  rw [isHomogeneous_def]; intro B B' hs
  rw [paramActivity_def, paramActivity_def, hs]

/-- Pointwise monotonicity of `paramActivity` in the chemical potential `μ`. -/
theorem paramActivity_mono_mu {d : ℕ} {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (J α : ℝ) (B : HierCube d) :
    paramActivity d μ₁ J α B ≤ paramActivity d μ₂ J α B := by
  by_cases h : 0 ≤ B.scale
  · rw [← NNReal.coe_le_coe, coe_paramActivity_of_nonneg μ₁ J α h,
      coe_paramActivity_of_nonneg μ₂ J α h, Real.exp_le_exp]
    have hpow : 0 ≤ (2 : ℝ) ^ ((d : ℤ) * B.scale) := by positivity
    linarith [mul_le_mul_of_nonneg_left hμ hpow]
  · have hneg : B.scale < 0 := lt_of_not_ge h
    rw [paramActivity_of_neg μ₁ J α hneg, paramActivity_of_neg μ₂ J α hneg]

/-- Pointwise antitone property of `paramActivity` in the coupling constant `J`. -/
theorem paramActivity_antitone_J {d : ℕ} (μ : ℝ) {J₁ J₂ : ℝ} (hJ : J₁ ≤ J₂) (α : ℝ)
    (B : HierCube d) : paramActivity d μ J₂ α B ≤ paramActivity d μ J₁ α B := by
  by_cases h : 0 ≤ B.scale
  · rw [← NNReal.coe_le_coe, coe_paramActivity_of_nonneg μ J₂ α h,
      coe_paramActivity_of_nonneg μ J₁ α h, Real.exp_le_exp]
    have hpow : 0 ≤ (2 : ℝ) ^ (α * (d : ℝ) * (B.scale : ℝ)) := Real.rpow_nonneg zero_le_two _
    linarith [mul_le_mul_of_nonneg_left hJ hpow]
  · have hneg : B.scale < 0 := lt_of_not_ge h
    rw [paramActivity_of_neg μ J₂ α hneg, paramActivity_of_neg μ J₁ α hneg]

/-- The small-scale summability condition holds unconditionally for `paramActivity`. -/
theorem summable_neg_scales_paramActivity {d : ℕ} (μ J α : ℝ) :
    Summable (fun j : ℕ ↦
      (2 : ℝ≥0) ^ (d * j) * paramActivity d μ J α (originCube d (-(j : ℤ)))) := by
  refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun j hj ↦ ?_
  have hj_pos : 0 < j := Nat.pos_of_ne_zero (by simpa using hj)
  have hneg : (originCube d (-(j : ℤ))).scale < 0 := by simp; omega
  rw [paramActivity_of_neg μ J α hneg, mul_zero]

section
variable {d : ℕ} [NeZero d]

/-- Every cube has a finite partition function for `paramActivity`. -/
theorem partitionFn_paramActivity_lt_top (μ J α : ℝ) (Λ : HierCube d) :
    partitionFn (paramActivity d μ J α) Λ < ⊤ :=
  (partitionFn_lt_top_iff_summable _ Λ).2
    ((summable_blocksBelow_iff_of_isHomogeneous (isHomogeneous_paramActivity d μ J α) Λ).2
      (summable_neg_scales_paramActivity μ J α))

/-- Negative-scale origin cubes have partition function `1` for `paramActivity`. -/
theorem partitionFn_paramActivity_originCube_neg (μ J α : ℝ) {j : ℤ} (hj : j < 0) :
    partitionFn (paramActivity d μ J α) (originCube d j) = 1 :=
  partitionFn_eq_one_of_forall_eq_zero _ _ fun B hB ↦
    paramActivity_of_neg μ J α ((scale_le_of_le hB).trans_lt (by simpa using hj))

/-- Negative-scale partial pressures vanish for `paramActivity`. -/
theorem partialPressure_paramActivity_of_neg (μ J α : ℝ) {j : ℤ} (hj : j < 0) :
    partialPressure (paramActivity d μ J α) j = 0 := by
  have hfin := partitionFn_paramActivity_lt_top μ J α (originCube d j)
  rw [← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
    (isHomogeneous_paramActivity d μ J α) hfin,
    partitionFn_paramActivity_originCube_neg μ J α hj, ENNReal.toReal_one, Real.log_one, mul_zero]

/-- For `α ∈ (0, 1)`, the stability threshold of `paramActivity d μ J α` equals `μ`. -/
theorem stabilityThreshold_paramActivity (μ J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    stabilityThreshold (paramActivity d μ J α) = (μ : EReal) := by
  rw [stabilityThreshold_eq_limsup_nat]
  have hpt : ∀ j : ℕ, (((2 : ℝ) ^ (-(d : ℤ) * (j : ℤ)) : ℝ) : EReal) *
      ENNReal.log (paramActivity d μ J α (originCube d (j : ℤ)) : ℝ≥0∞) =
      ((μ - (2 : ℝ) ^ ((α - 1) * (d : ℝ) * (j : ℝ)) * J : ℝ) : EReal) := fun j ↦ by
    have hcoe : (paramActivity d μ J α (originCube d (j : ℤ)) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) * μ -
          (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J)) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_paramActivity_originCube_nat]
    rw [hcoe, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
    refine congrArg ((↑) : ℝ → EReal) ?_
    have h1 : (2 : ℝ) ^ (-(d : ℤ) * (j : ℤ)) * ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) * μ) = μ := by
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero]; ring_nf; simp
    have h2 : (2 : ℝ) ^ (-(d : ℤ) * (j : ℤ)) * ((2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J) =
        (2 : ℝ) ^ ((α - 1) * (d : ℝ) * (j : ℝ)) * J := by
      rw [← mul_assoc, ← Real.rpow_intCast 2 (-(d : ℤ) * (j : ℤ)), ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    rw [mul_sub, h1, h2]
  simp_rw [hpt]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  have hcoef_neg : (α - 1) * (d : ℝ) < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hα.2) hd_pos
  have hexp_bot : Tendsto (fun j : ℕ ↦ Real.log 2 * ((α - 1) * (d : ℝ) * (j : ℝ)))
      atTop atBot := by
    have h1 : Tendsto (fun j : ℕ ↦ ((α - 1) * (d : ℝ)) * (j : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hcoef_neg
    exact h1.const_mul_atBot (Real.log_pos one_lt_two)
  have hrpow_zero : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ ((α - 1) * (d : ℝ) * (j : ℝ)))
      atTop (nhds 0) := by
    refine (Real.tendsto_exp_atBot.comp hexp_bot).congr fun j ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.rpow_def_of_pos two_pos]
  have htend : Tendsto (fun j : ℕ ↦ μ - (2 : ℝ) ^ ((α - 1) * (d : ℝ) * (j : ℝ)) * J)
      atTop (nhds μ) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hrpow_zero.mul_const J)
  exact (EReal.tendsto_coe.2 htend).limsup_eq

private lemma partialPressure_paramActivity_le_geom (μ J : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    partialPressure (paramActivity d μ J α) (k : ℤ) ≤
      max (μ + max (-J) 0) 0 +
        ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(d : ℤ) * (m : ℤ)) * Real.log 2 := by
  let z := paramActivity d μ J α
  let M : ℝ := max (μ + max (-J) 0) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hz_le : ∀ m : ℕ, (z (originCube d (m : ℤ)) : ℝ) ≤
      Real.exp ((2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) * M) := fun m ↦ by
    rw [coe_paramActivity_originCube_nat, Real.exp_le_exp]
    have hpow_le : (2 : ℝ) ^ (α * (d : ℝ) * (m : ℝ)) ≤ (2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) := by
      rw [← Real.rpow_intCast 2 ((d : ℤ) * (m : ℤ))]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hdm : 0 ≤ (d : ℝ) * (m : ℝ) := by positivity
      push_cast; nlinarith [hα.1, hα.2]
    have hJ1 : -J ≤ max (-J) 0 := le_max_left _ _
    have hJ2 : -((2 : ℝ) ^ (α * (d : ℝ) * (m : ℝ)) * J) ≤
        (2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) * max (-J) 0 := by
      calc -((2 : ℝ) ^ (α * (d : ℝ) * (m : ℝ)) * J)
          = (2 : ℝ) ^ (α * (d : ℝ) * (m : ℝ)) * (-J) := by ring
        _ ≤ (2 : ℝ) ^ (α * (d : ℝ) * (m : ℝ)) * max (-J) 0 :=
            mul_le_mul_of_nonneg_left hJ1 (Real.rpow_nonneg zero_le_two _)
        _ ≤ (2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) * max (-J) 0 :=
            mul_le_mul_of_nonneg_right hpow_le (le_max_right _ _)
    have hM1 : μ + max (-J) 0 ≤ M := le_max_left _ _
    calc (2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) * μ - (2 : ℝ) ^ (α * (d : ℝ) * (m : ℝ)) * J
        ≤ (2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) * (μ + max (-J) 0) := by linarith
      _ ≤ (2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
  have hpart_rec : ∀ m : ℕ, (partitionFn z (originCube d (m : ℤ))).toReal =
      (z (originCube d (m : ℤ)) : ℝ) +
        (partitionFn z (originCube d ((m : ℤ) - 1))).toReal ^ (2 ^ d) := fun m ↦ by
    have h1 := partitionFn_recurrence z (originCube d (m : ℤ))
    rw [prod_children_partitionFn_of_isHomogeneous (isHomogeneous_paramActivity d μ J α),
      originCube_scale] at h1
    have hfin1 : partitionFn z (originCube d ((m : ℤ) - 1)) < ⊤ :=
      partitionFn_paramActivity_lt_top μ J α _
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.pow_ne_top hfin1.ne), ENNReal.coe_toReal,
      ENNReal.toReal_pow] at h2
  have hpart_exp : ∀ m : ℕ, (partitionFn z (originCube d (m : ℤ))).toReal =
      Real.exp ((2 : ℝ) ^ ((d : ℤ) * (m : ℤ)) * partialPressure z (m : ℤ)) := fun m ↦ by
    have hfin := partitionFn_paramActivity_lt_top μ J α (originCube d (m : ℤ))
    have hpos : 0 < (partitionFn z (originCube d (m : ℤ))).toReal :=
      ENNReal.toReal_pos (partitionFn_ne_zero z _) hfin.ne
    rw [← Real.exp_log hpos,
      ← two_zpow_neg_mul_log_partitionFn_eq_partialPressure (isHomogeneous_paramActivity d μ J α)
        hfin,
      ← mul_assoc, ← zpow_add₀ two_ne_zero]
    have hz0 : (d : ℤ) * (m : ℤ) + -(d : ℤ) * (m : ℤ) = 0 := by ring
    rw [hz0, zpow_zero, one_mul]
  let S : ℕ → ℝ := fun n ↦
    M + ∑ m ∈ Finset.range (n + 1), (2 : ℝ) ^ (-(d : ℤ) * (m : ℤ)) * Real.log 2
  have hS_mono : ∀ n : ℕ, M ≤ S n := fun n ↦
    le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (Real.log_nonneg one_le_two))
  induction k with
  | zero =>
    have hrec0 := hpart_rec 0
    dsimp only [z] at hrec0
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by simp,
      partitionFn_paramActivity_originCube_neg μ J α (j := -1) (by omega),
      ENNReal.toReal_one, one_pow] at hrec0
    rw [Nat.cast_zero] at hrec0
    have h1 : (partitionFn z (originCube d (0 : ℤ))).toReal ≤ 2 * Real.exp M := by
      have hz0 := hz_le 0
      simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul] at hz0
      have hexp1 : 1 ≤ Real.exp M := Real.one_le_exp hM0
      change (partitionFn (paramActivity d μ J α) (originCube d 0)).toReal ≤ 2 * Real.exp M
      linarith
    have h2 : Real.exp (partialPressure z 0) ≤ Real.exp (M + Real.log 2) := by
      have hp0 := hpart_exp 0
      simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul] at hp0
      rw [← hp0, Real.exp_add, Real.exp_log two_pos]
      linarith
    have h3 := Real.exp_le_exp.1 h2
    simpa [S, Finset.sum_range_one] using h3
  | succ k ih =>
    have hSk_nonneg : 0 ≤ S k := hM0.trans (hS_mono k)
    have hz_succ : (z (originCube d ((k + 1 : ℕ) : ℤ)) : ℝ) ≤
        Real.exp ((2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) * S k) := by
      refine (hz_le (k + 1)).trans (Real.exp_le_exp.2 ?_)
      exact mul_le_mul_of_nonneg_left (hS_mono k) (by positivity)
    have hpow_succ : (partitionFn z (originCube d (k : ℤ))).toReal ^ (2 ^ d) ≤
        Real.exp ((2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) * S k) := by
      rw [hpart_exp k, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hmul_eq : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) * partialPressure z k) =
          (2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) * partialPressure z k := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) d, ← mul_assoc,
          ← zpow_add₀ two_ne_zero]
        congr 2; push_cast; ring
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    have hle_exp :
        Real.exp ((2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) *
          partialPressure z ((k + 1 : ℕ) : ℤ)) ≤
        Real.exp ((2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) * S (k + 1)) := by
      have hpe := hpart_exp (k + 1)
      have hrec := hpart_rec (k + 1)
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at hrec
      rw [← hpe, hrec]
      have hsum_step : S (k + 1) =
          S k + (2 : ℝ) ^ (-(d : ℤ) * ((k + 1 : ℕ) : ℤ)) * Real.log 2 := by
        dsimp only [S]; rw [Finset.sum_range_succ]; ring
      have hexp_eq : Real.exp ((2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) * S (k + 1)) =
          2 * Real.exp ((2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) * S k) := by
        rw [hsum_step, mul_add, Real.exp_add]
        have hcancel : (2 : ℝ) ^ ((d : ℤ) * ((k + 1 : ℕ) : ℤ)) *
            ((2 : ℝ) ^ (-(d : ℤ) * ((k + 1 : ℕ) : ℤ)) * Real.log 2) = Real.log 2 := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero]; ring_nf; simp
        rw [hcancel, Real.exp_log two_pos, mul_comm]
      rw [hexp_eq]; linarith
    have hmul_le := Real.exp_le_exp.1 hle_exp
    exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- For `α ∈ (0, 1)`, the thermodynamic pressure `pressureENNReal (paramActivity d μ J α)` is
always finite. -/
theorem pressureENNReal_paramActivity_lt_top (μ J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    pressureENNReal (paramActivity d μ J α) < ⊤ := by
  let z := paramActivity d μ J α
  let r : ℝ := ((2 : ℝ) ^ d)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (NeZero.ne d))
  let B : ℝ := max (μ + max (-J) 0) 0 + Real.log 2 * (1 - r)⁻¹
  have hbound_nat : ∀ k : ℕ, partialPressure z (k : ℤ) ≤ B := fun k ↦ by
    refine (partialPressure_paramActivity_le_geom μ J hα k).trans ?_
    refine add_le_add le_rfl ?_
    have hsum_eq : ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(d : ℤ) * (m : ℤ)) * Real.log 2 =
        Real.log 2 * ∑ m ∈ Finset.range (k + 1), r ^ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm (Real.log 2), show (2 : ℝ) ^ (-(d : ℤ) * (m : ℤ)) = r ^ m by
        dsimp only [r]; rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
        congr 1; push_cast; ring]
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg one_le_two)
    exact (sum_le_hasSum (Finset.range (k + 1)) (fun m _ ↦ pow_nonneg hr0 m)
      (hasSum_geometric_of_lt_one hr0 hr1)).trans_eq rfl
  let a : ℤ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * j) * Real.log (1 + (effActivity z (originCube d j) : ℝ)))
  have hle_B : pressureENNReal z ≤ ENNReal.ofReal B := by
    rw [pressureENNReal_def]
    change (∑' j : ℤ, a j) ≤ ENNReal.ofReal B
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    let K : ℕ := F.sup Int.natAbs
    have hK : ∀ j ∈ F, j ≤ (K : ℤ) := fun j hj ↦ by
      have := Finset.le_sup (f := Int.natAbs) hj
      omega
    have hF_le : ∑ j ∈ F, a j ≤ partialPressureENNReal z (K : ℤ) := by
      rw [partialPressureENNReal_def]
      change (∑ j ∈ F, a j) ≤ ∑' k : ↑{k : ℤ | k ≤ (K : ℤ)}, a k.1
      rw [tsum_subtype {k : ℤ | k ≤ (K : ℤ)} a]
      calc ∑ j ∈ F, a j
          = ∑ j ∈ F, ({k : ℤ | k ≤ (K : ℤ)}).indicator a j := Finset.sum_congr rfl fun j hj ↦
              (Set.indicator_of_mem (show j ∈ {k : ℤ | k ≤ (K : ℤ)} from hK j hj) a).symm
        _ ≤ ∑' j : ℤ, ({k : ℤ | k ≤ (K : ℤ)}).indicator a j := sum_le_tsum F
    have hpart_fin : partialPressureENNReal z (K : ℤ) < ⊤ :=
      partialPressureENNReal_lt_top (isHomogeneous_paramActivity d μ J α)
        (partitionFn_paramActivity_lt_top μ J α _)
    refine hF_le.trans ?_
    rw [← ENNReal.ofReal_toReal hpart_fin.ne, ← partialPressure_def]
    exact ENNReal.ofReal_le_ofReal (hbound_nat K)
  exact hle_B.trans_lt ENNReal.ofReal_lt_top

end

/-- Real-valued thermodynamic pressure `paramPressure d μ J α` of `paramActivity d μ J α`. -/
noncomputable def paramPressure (d : ℕ) [NeZero d] (μ J α : ℝ) : ℝ :=
  (pressureENNReal (paramActivity d μ J α)).toReal

theorem paramPressure_def (d : ℕ) [NeZero d] (μ J α : ℝ) :
    paramPressure d μ J α = (pressureENNReal (paramActivity d μ J α)).toReal := by
  rw [paramPressure]

section
variable {d : ℕ} [NeZero d]

/-- For `α ∈ (0, 1)`, `pressure (paramActivity d μ J α)` equals
`(paramPressure d μ J α : EReal)`. -/
theorem pressure_paramActivity (μ J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    pressure (paramActivity d μ J α) = (paramPressure d μ J α : EReal) := by
  rw [pressure_def, paramPressure_def,
    EReal.coe_ennreal_toReal (pressureENNReal_paramActivity_lt_top μ J hα).ne]

/-- Every partial pressure of `paramActivity` is bounded above by `paramPressure`. -/
theorem partialPressure_le_paramPressure (μ J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (j : ℤ) : partialPressure (paramActivity d μ J α) j ≤ paramPressure d μ J α := by
  rw [partialPressure_def, paramPressure_def]
  refine ENNReal.toReal_mono (pressureENNReal_paramActivity_lt_top μ J hα).ne ?_
  rw [partialPressureENNReal_def, pressureENNReal_def]
  exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun k : ℤ ↦
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * k) *
      Real.log (1 + (effActivity (paramActivity d μ J α) (originCube d k) : ℝ)))

/-- Partial pressures of `paramActivity` converge to `paramPressure d μ J α` as `j → ∞`. -/
theorem tendsto_partialPressure_paramPressure (μ J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun j : ℤ ↦ partialPressure (paramActivity d μ J α) j) Filter.atTop
      (nhds (paramPressure d μ J α)) := by
  have ht := tendsto_log_partitionFn_pressure (isHomogeneous_paramActivity d μ J α)
    (fun j ↦ partitionFn_paramActivity_lt_top μ J α (originCube d j))
  rw [pressure_paramActivity μ J hα] at ht
  have hcongr : (fun j : ℤ ↦ (partialPressure (paramActivity d μ J α) j : EReal)) =
      fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (partitionFn (paramActivity d μ J α) (originCube d j)) := by
    ext j
    have hfin := partitionFn_paramActivity_lt_top μ J α (originCube d j)
    rw [ENNReal.log_pos_real (partitionFn_ne_zero _ _) hfin.ne, ← EReal.coe_mul,
      two_zpow_neg_mul_log_partitionFn_eq_partialPressure
        (isHomogeneous_paramActivity d μ J α) hfin]
  rw [← EReal.tendsto_coe, hcongr]
  exact ht

/-- The thermodynamic pressure dominates the chemical potential: `μ ≤ paramPressure d μ J α`. -/
theorem le_paramPressure (μ J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    μ ≤ paramPressure d μ J α := by
  have hle : ∀ j : ℤ,
      (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (paramActivity d μ J α (originCube d j) : ℝ≥0∞) ≤
      (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (partitionFn (paramActivity d μ J α) (originCube d j)) := fun j ↦ by
    have hz_le : (paramActivity d μ J α (originCube d j) : ℝ≥0∞) ≤
        partitionFn (paramActivity d μ J α) (originCube d j) :=
      le_self_add.trans_eq (partitionFn_recurrence _ _).symm
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hz_le)
      (EReal.coe_nonneg.2 (by positivity))
  have ht := tendsto_log_partitionFn_pressure (isHomogeneous_paramActivity d μ J α)
    (fun j ↦ partitionFn_paramActivity_lt_top μ J α (originCube d j))
  rw [← EReal.coe_le_coe_iff, ← stabilityThreshold_paramActivity (d := d) μ J hα,
    ← pressure_paramActivity (d := d) μ J hα, stabilityThreshold_def, ← ht.limsup_eq]
  exact Filter.limsup_le_limsup (Eventually.of_forall hle)

/-- `paramPressure d μ J α` is monotone in the chemical potential `μ`. -/
theorem paramPressure_mono (J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Monotone (fun μ ↦ paramPressure d μ J α) := fun μ₁ μ₂ hμ ↦ by
  refine le_of_tendsto_of_tendsto (tendsto_partialPressure_paramPressure μ₁ J hα)
    (tendsto_partialPressure_paramPressure μ₂ J hα) (Eventually.of_forall fun j ↦ ?_)
  dsimp only
  have hfin₁ := partitionFn_paramActivity_lt_top μ₁ J α (originCube d j)
  have hfin₂ := partitionFn_paramActivity_lt_top μ₂ J α (originCube d j)
  rw [← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
      (isHomogeneous_paramActivity d μ₁ J α) hfin₁,
    ← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
      (isHomogeneous_paramActivity d μ₂ J α) hfin₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.log_le_log (ENNReal.toReal_pos (partitionFn_ne_zero _ _) hfin₁.ne) ?_
  exact ENNReal.toReal_mono hfin₂.ne (partitionFn_mono_activity _ fun B _ ↦
    paramActivity_mono_mu hμ J α B)

/-- `paramPressure d μ J α` is antitone in the coupling constant `J`. -/
theorem paramPressure_antitone_J (μ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Antitone (fun J ↦ paramPressure d μ J α) := fun J₁ J₂ hJ ↦ by
  refine le_of_tendsto_of_tendsto (tendsto_partialPressure_paramPressure μ J₂ hα)
    (tendsto_partialPressure_paramPressure μ J₁ hα) (Eventually.of_forall fun j ↦ ?_)
  dsimp only
  have hfin₁ := partitionFn_paramActivity_lt_top μ J₁ α (originCube d j)
  have hfin₂ := partitionFn_paramActivity_lt_top μ J₂ α (originCube d j)
  rw [← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
      (isHomogeneous_paramActivity d μ J₂ α) hfin₂,
    ← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
      (isHomogeneous_paramActivity d μ J₁ α) hfin₁]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.log_le_log (ENNReal.toReal_pos (partitionFn_ne_zero _ _) hfin₂.ne) ?_
  exact ENNReal.toReal_mono hfin₁.ne (partitionFn_mono_activity _ fun B _ ↦
    paramActivity_antitone_J μ hJ α B)

/-- The excess pressure `μ ↦ paramPressure d μ J α - μ` is antitone in `μ`. -/
theorem paramPressure_sub_antitone (J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Antitone (fun μ ↦ paramPressure d μ J α - μ) := fun μ₁ μ₂ hμ ↦ by
  have hp_le : ∀ j : ℕ, partialPressure (paramActivity d μ₂ J α) (j : ℤ) - μ₂ ≤
      partialPressure (paramActivity d μ₁ J α) (j : ℤ) - μ₁ := fun j ↦ by
    let Λ := originCube d (j : ℤ)
    let z₁ := paramActivity d μ₁ J α
    let z₂ := paramActivity d μ₂ J α
    have hcfg : ∀ ℬ : {ℬ : Finset (HierCube d) //
        (ℬ : Set (HierCube d)) ⊆ blocksBelow Λ ∧ IsNonOverlap (ℬ : Set (HierCube d))},
        ∏ B ∈ ℬ.1, (z₂ B : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) * (μ₂ - μ₁))) *
            ∏ B ∈ ℬ.1, (z₁ B : ℝ≥0∞) := fun ℬ ↦ by
      by_cases hneg : ∃ B ∈ ℬ.1, B.scale < 0
      · obtain ⟨B, hB, hBneg⟩ := hneg
        have hprod0 : ∏ C ∈ ℬ.1, (z₂ C : ℝ≥0∞) = 0 :=
          Finset.prod_eq_zero hB (by simp [z₂, paramActivity_of_neg μ₂ J α hBneg])
        rw [hprod0]; exact zero_le
      · push Not at hneg
        have hvol_sum : (∑ B ∈ ℬ.1, (2 : ℝ) ^ ((d : ℤ) * B.scale)) ≤
            (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) := by
          have hvol_B : ∀ B : HierCube d,
              volume B.toSet = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * B.scale)) := fun B ↦ by
            rw [HierCube.volume_toSet, ← zpow_natCast ((2 : ℝ) ^ B.scale) d, ← zpow_mul, mul_comm]
          have hdisj : (ℬ.1 : Set (HierCube d)).PairwiseDisjoint HierCube.toSet :=
            isNonOverlap_iff.1 ℬ.2.2
          have hm_union : volume (⋃ B ∈ ℬ.1, B.toSet) = ∑ B ∈ ℬ.1, volume B.toSet :=
            measure_biUnion_finset hdisj fun B _ ↦ B.measurableSet_toSet
          have hsub : (⋃ B ∈ ℬ.1, B.toSet) ⊆ Λ.toSet :=
            Set.iUnion₂_subset fun B hB ↦ le_iff_toSet_subset.1 (mem_blocksBelow.1 (ℬ.2.1 hB))
          have hle_enn : ENNReal.ofReal (∑ B ∈ ℬ.1, (2 : ℝ) ^ ((d : ℤ) * B.scale)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
            simp_rw [← hvol_B]
            rw [← hm_union, ← originCube_scale d (j : ℤ), ← hvol_B (originCube d (j : ℤ))]
            exact measure_mono hsub
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_enn
        have hterm : ∀ B ∈ ℬ.1, (z₂ B : ℝ≥0∞) =
            ENNReal.ofReal (Real.exp ((2 : ℝ) ^ ((d : ℤ) * B.scale) * (μ₂ - μ₁))) *
              (z₁ B : ℝ≥0∞) := fun B hB ↦ by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            coe_paramActivity_of_nonneg μ₂ J α (hneg B hB),
            coe_paramActivity_of_nonneg μ₁ J α (hneg B hB),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hprod_exp : (∏ B ∈ ℬ.1,
            ENNReal.ofReal (Real.exp ((2 : ℝ) ^ ((d : ℤ) * B.scale) * (μ₂ - μ₁)))) =
            ENNReal.ofReal (Real.exp
              ((∑ B ∈ ℬ.1, (2 : ℝ) ^ ((d : ℤ) * B.scale)) * (μ₂ - μ₁))) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
            ← Real.exp_sum, Finset.sum_mul]
        rw [hprod_exp]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hvol_sum (sub_nonneg.2 hμ)))
    have hpf_le : partitionFn z₂ Λ ≤
        ENNReal.ofReal (Real.exp ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) * (μ₂ - μ₁))) *
          partitionFn z₁ Λ := by
      rw [partitionFn_def, partitionFn_def, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hcfg
    have hfin₁ := partitionFn_paramActivity_lt_top μ₁ J α Λ
    have hfin₂ := partitionFn_paramActivity_lt_top μ₂ J α Λ
    have hr_le := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁.ne) hpf_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr_le
    have hlog := Real.log_le_log (ENNReal.toReal_pos (partitionFn_ne_zero _ _) hfin₂.ne) hr_le
    rw [Real.log_mul (Real.exp_pos _).ne'
      (ENNReal.toReal_pos (partitionFn_ne_zero _ _) hfin₁.ne).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2 : ℝ) ^ (-(d : ℤ) * (j : ℤ)))
    rw [two_zpow_neg_mul_log_partitionFn_eq_partialPressure
        (isHomogeneous_paramActivity d μ₂ J α) hfin₂,
      mul_add, ← mul_assoc, ← zpow_add₀ two_ne_zero,
      show -(d : ℤ) * (j : ℤ) + (d : ℤ) * (j : ℤ) = 0 by ring, zpow_zero, one_mul,
      two_zpow_neg_mul_log_partitionFn_eq_partialPressure
        (isHomogeneous_paramActivity d μ₁ J α) hfin₁] at hmul
    linarith
  have h1 : Tendsto (fun j : ℕ ↦ partialPressure (paramActivity d μ₂ J α) (j : ℤ) - μ₂)
      atTop (nhds (paramPressure d μ₂ J α - μ₂)) :=
    ((tendsto_partialPressure_paramPressure μ₂ J hα).comp tendsto_natCast_atTop_atTop).sub_const _
  have h2 : Tendsto (fun j : ℕ ↦ partialPressure (paramActivity d μ₁ J α) (j : ℤ) - μ₁)
      atTop (nhds (paramPressure d μ₁ J α - μ₁)) :=
    ((tendsto_partialPressure_paramPressure μ₁ J hα).comp tendsto_natCast_atTop_atTop).sub_const _
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall hp_le)

/-- `μ ↦ paramPressure d μ J α` is 1-Lipschitz and hence continuous. -/
theorem continuous_paramPressure (J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun μ ↦ paramPressure d μ J α) := by
  refine LipschitzWith.continuous (K := 1) (lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have h1 := paramPressure_mono (d := d) J hα hxy
    have h2 := paramPressure_sub_antitone (d := d) J hα hxy
    dsimp only at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := paramPressure_mono (d := d) J hα hyx
    have h2 := paramPressure_sub_antitone (d := d) J hα hyx
    dsimp only at h1 h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

end

end ParametricActivityAndPressure

end Papers.arxiv_2406_06249
