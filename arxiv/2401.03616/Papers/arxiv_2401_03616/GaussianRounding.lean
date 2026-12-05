module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, Ojas Parekh, "An improved
   Quantum Max Cut approximation via matching", arXiv:2401.03616,
   https://arxiv.org/abs/2401.03616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Constructions.Pi
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Gaussian Rounding and Approximation Ratio Inequalities

Formalization of the 3D Gaussian hyperplane/vector rounding identity (`\cite{BOV14}`, Lemma 2.1
for `m = 3`) and the analytic approximation ratio bounds used in the proof of the main theorem
and bipartite remark of Lee and Parekh, *An improved Quantum Max Cut approximation via Maximum
Matching* (`arXiv:2401.03616`, `main.tex:370-432`).

## Main definitions

* `Papers.arxiv_2401_03616.f3`: the exact BOV14 rounding function for `m = 3`,
  `f_3(x) = (2/3) (Γ(2) / Γ(3/2))² x ₂F₁(1/2, 1/2; 5/2; x²)`.
* `Papers.arxiv_2401_03616.f3Coeff`: the power-series coefficients of `f_3(x)`.
* `Papers.arxiv_2401_03616.f3Typo`: the literal `c = 2` formula printed at `main.tex:385`
  (documented in `## Formalization Notes`).
* `Papers.arxiv_2401_03616.gaussianMatrixMeasure`: law of a `3 × d` i.i.d. standard Gaussian
  matrix `R` (3 independent rows from `stdGaussian (EuclideanSpace ℝ ι)`).
* `Papers.arxiv_2401_03616.roundedUnitVec`: normalized rounded vector `u = R v / ‖R v‖ ∈ S²`
  (defaulting to `![1, 0, 0]` on the measure-zero event `R v = 0`).

## Main results

* `Papers.arxiv_2401_03616.bov14_expected_dot_eq_f3`: for unit vectors `v₁, v₂`,
  `𝔼_R [u₁ · u₂] = f_3(⟪v₁, v₂⟫)` (proved via Schwinger parameterization and Tonelli/Fubini
  uniformly for all `⟪v₁, v₂⟫ ∈ [-1, 1]`).
* `Papers.arxiv_2401_03616.f3Typo_one_gt_one`: disproof witness showing `1 < f3Typo 1`,
  confirming that the `c = 2` parameter in `main.tex:385` is a typo for `c = 5/2`.
* `Papers.arxiv_2401_03616.approx_ratio_pointwise_595`: pointwise `0.595` bound on `[-1, 1/3]`
  for general graphs (`p = 0.674`, matching scaling `6/5`, `main.tex:413-428`).
* `Papers.arxiv_2401_03616.approx_ratio_pointwise_606`: pointwise `0.606` bound on `[-1, 1/3]`
  for bipartite graphs (`p = 0.744`, matching scaling `3/2`, `main.tex:430-432`).
-/

public section

namespace Papers.arxiv_2401_03616

open scoped BigOperators RealInnerProductSpace ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Finset

/-! ### Hypergeometric function `f_3` and its Taylor coefficients -/

section HypergeometricF3

/-- The exact BOV14 Lemma 2.1 rounding function for dimension `m = 3`:
`f_3(x) = (2 / 3) * (Γ(2) / Γ(3/2))² * x * ₂F₁(1/2, 1/2; 5/2; x²)`. -/
noncomputable def f3 (x : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (Real.Gamma 2 / Real.Gamma (3 / 2 : ℝ)) ^ 2 * x *
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (5 / 2 : ℝ) (x ^ 2)

/-- The literal formula printed at `main.tex:385` with denominator parameter `c = 2` instead of
`m/2 + 1 = 5/2`. -/
noncomputable def f3Typo (x : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (Real.Gamma 2 / Real.Gamma (3 / 2 : ℝ)) ^ 2 * x *
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (2 : ℝ) (x ^ 2)

/-- The `k`-th coefficient of `f_3(x) = ∑_{k=0}^∞ f3Coeff k * x^(2k+1)`. -/
noncomputable def f3Coeff (k : ℕ) : ℝ :=
  (8 / (3 * Real.pi)) *
    (((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2) *
      (ascPochhammer ℝ k).eval (1 / 2)) * ((ascPochhammer ℝ k).eval (5 / 2))⁻¹)

theorem f3_prefactor_eq :
    (2 / 3 : ℝ) * (Real.Gamma 2 / Real.Gamma (3 / 2 : ℝ)) ^ 2 = 8 / (3 * Real.pi) := by
  have hG2 : Real.Gamma 2 = 1 := by
    have : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    have : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hG2, hG32, div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

theorem f3_eq_tsum (x : ℝ) : f3 x = ∑' k : ℕ, f3Coeff k * x ^ (2 * k + 1) := by
  unfold f3
  rw [f3_prefactor_eq, ordinaryHypergeometric_eq_tsum]
  rw [mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  funext k
  simp only [f3Coeff, smul_eq_mul, pow_add, pow_mul, pow_one]
  ring

private theorem ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

theorem f3Coeff_zero : f3Coeff 0 = 8 / (3 * Real.pi) := by
  simp [f3Coeff]

theorem f3Coeff_one : f3Coeff 1 = 4 / (15 * Real.pi) := by
  simp only [f3Coeff, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ascPochhammer_one,
    Polynomial.eval_X]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

theorem f3Coeff_pos (k : ℕ) : 0 < f3Coeff k := by
  unfold f3Coeff
  have h1 := ascPochhammer_eval_pos (a := (1 / 2 : ℝ)) (by norm_num) k
  have h5 := ascPochhammer_eval_pos (a := (5 / 2 : ℝ)) (by norm_num) k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem f3Coeff_succ (k : ℕ) :
    f3Coeff (k + 1) =
      f3Coeff k * (((k : ℝ) + 1 / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 5 / 2))) := by
  unfold f3Coeff
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  have h5 : (ascPochhammer ℝ k).eval (5 / 2) ≠ 0 :=
    ne_of_gt (ascPochhammer_eval_pos (by norm_num) k)
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk5 : (k : ℝ) + 5 / 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [h5, hfac, hk1, hk5, hpi]
  ring

theorem f3Coeff_antitone : Antitone f3Coeff := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [f3Coeff_succ]
  have hpos := f3Coeff_pos k
  have hratio : ((k : ℝ) + 1 / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 5 / 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  nlinarith

theorem f3Coeff_le_one {k : ℕ} (hk : 1 ≤ k) : f3Coeff k ≤ f3Coeff 1 :=
  f3Coeff_antitone hk

private theorem f3Coeff_le_inv_sq (k : ℕ) :
    f3Coeff k ≤ (8 / (3 * Real.pi)) / ((k : ℝ) + 1) ^ 2 := by
  induction k with
  | zero =>
    rw [f3Coeff_zero]
    simp
  | succ k ih =>
    rw [f3Coeff_succ]
    have hstep : ((k : ℝ) + 1 / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 5 / 2)) ≤
        ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 2) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [sq_nonneg ((k : ℝ))]
    calc
      f3Coeff k * (((k : ℝ) + 1 / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 5 / 2)))
        ≤ ((8 / (3 * Real.pi)) / ((k : ℝ) + 1) ^ 2) *
            (((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 2) ^ 2) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = (8 / (3 * Real.pi)) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have hk1 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          push_cast
          field_simp [hk1]
          ring

private theorem summable_inv_add_one_sq : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
    simp only [one_div]; exact Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1

theorem summable_f3Coeff_mul_pow {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun k : ℕ ↦ f3Coeff k * x ^ (2 * k + 1) := by
  refine Summable.of_norm_bounded (summable_inv_add_one_sq.mul_left (8 / (3 * Real.pi))) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (f3Coeff_pos k), abs_pow]
  have hpow : |x| ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  calc
    f3Coeff k * |x| ^ (2 * k + 1) ≤ f3Coeff k * 1 :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt (f3Coeff_pos k))
    _ = f3Coeff k := mul_one _
    _ ≤ (8 / (3 * Real.pi)) / ((k : ℝ) + 1) ^ 2 := f3Coeff_le_inv_sq k
    _ = (8 / (3 * Real.pi)) * (1 / ((k : ℝ) + 1) ^ 2) := by ring

/-- Formalization-note witness: the literal `c = 2` formula printed at `main.tex:385` satisfies
`1 < f3Typo 1`, whereas `𝔼[u · u] = 1` for every unit vector `u ∈ S²`. -/
theorem f3Typo_one_gt_one : 1 < f3Typo 1 := by
  unfold f3Typo
  rw [f3_prefactor_eq, one_pow, mul_one, ordinaryHypergeometric_eq_tsum]
  let c : ℕ → ℝ := fun k ↦
    (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2) *
      (ascPochhammer ℝ k).eval (1 / 2) * ((ascPochhammer ℝ k).eval 2)⁻¹
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    have h1 := ascPochhammer_eval_pos (a := (1 / 2 : ℝ)) (by norm_num) k
    have h2 := ascPochhammer_eval_pos (a := (2 : ℝ)) (by norm_num) k
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    dsimp only [c]; positivity
  have hc_succ : ∀ k,
      c (k + 1) = c k * (((k : ℝ) + 1 / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := fun k ↦ by
    dsimp only [c]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h2 : (ascPochhammer ℝ k).eval 2 ≠ 0 := ne_of_gt (ascPochhammer_eval_pos (by norm_num) k)
    have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h2, hfac, hk1, hk2]; ring
  have hc_le : ∀ k, c k ≤ 1 / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [hc_succ]
      have hstep : ((k : ℝ) + 1 / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
          ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg ((k : ℝ))]
      calc
        c k * (((k : ℝ) + 1 / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
          ≤ (1 / ((k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 2) ^ 2) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            have hk1 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            push_cast; field_simp [hk1]; ring
  have hsum : Summable c :=
    Summable.of_nonneg_of_le (fun k ↦ le_of_lt (hc_pos k)) hc_le summable_inv_add_one_sq
  have hc0 : c 0 = 1 := by simp [c]
  have hc1 : c 1 = 1 / 8 := by rw [hc_succ 0, hc0]; norm_num
  have hc2 : c 2 = 3 / 64 := by rw [hc_succ 1, hc1]; norm_num
  have hc3 : c 3 = 25 / 1024 := by rw [hc_succ 2, hc2]; norm_num
  have htsum_ge : (1225 / 1024 : ℝ) ≤ ∑' k : ℕ, c k := by
    have hge := hsum.sum_le_tsum (Finset.range 4) fun k _ ↦ le_of_lt (hc_pos k)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hc0, hc1, hc2, hc3] at hge
    linarith
  have hEq : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (1 / 2) * ((ascPochhammer ℝ n).eval 2)⁻¹) • (1 : ℝ) ^ n) =
      ∑' k : ℕ, c k := by congr 1; funext k; simp [c]
  dsimp only
  rw [hEq]
  have hpi_lt : Real.pi < 31416 / 10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have hpref : (8 : ℝ) / (3 * (31416 / 10000)) < 8 / (3 * Real.pi) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  nlinarith

end HypergeometricF3

/-! ### Gaussian rounding distribution and BOV14 Lemma 2.1 (`m = 3`) -/

section GaussianRoundingDef

private theorem sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have ⟨h1, h2⟩ := abs_le.mp hx
  nlinarith

private theorem abs_le_one_of_sq_le_one {x : ℝ} (hx : x ^ 2 ≤ 1) : |x| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Law of a `3 × d` i.i.d. standard Gaussian matrix `R` whose 3 rows are independent copies
of `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`. -/
noncomputable def gaussianMatrixMeasure (ι : Type*) [Fintype ι] :
    Measure (Fin 3 → EuclideanSpace ℝ ι) :=
  Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)

instance isProbabilityMeasure_gaussianMatrixMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussianMatrixMeasure ι) := by
  unfold gaussianMatrixMeasure
  infer_instance

/-- Three-dimensional Gaussian rounding `u = R v / ‖R v‖ ∈ S²` (`main.tex:206`), defaulting to
the unit vector `![1, 0, 0]` on the measure-zero event `R v = 0`. -/
noncomputable def roundedUnitVec {ι : Type*} [Fintype ι]
    (R : Fin 3 → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) : Fin 3 → ℝ :=
  let g : Fin 3 → ℝ := fun r ↦ ⟪v, R r⟫
  let n : ℝ := √(∑ r : Fin 3, g r ^ 2)
  if n = 0 then ![1, 0, 0] else fun r ↦ g r / n

theorem roundedUnitVec_norm_sq {ι : Type*} [Fintype ι]
    (R : Fin 3 → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    ∑ r : Fin 3, roundedUnitVec R v r ^ 2 = 1 := by
  unfold roundedUnitVec
  dsimp only
  split_ifs with hn
  · simp [Fin.sum_univ_three]
  · have hpos : 0 < ∑ r : Fin 3, ⟪v, R r⟫ ^ 2 := by
      have hnn : 0 ≤ ∑ r : Fin 3, ⟪v, R r⟫ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine lt_of_le_of_ne hnn fun h0 ↦ hn ?_
      rw [← h0, Real.sqrt_zero]
    have hne : ∑ r : Fin 3, ⟪v, R r⟫ ^ 2 ≠ 0 := ne_of_gt hpos
    simp only [div_pow, Real.sq_sqrt (le_of_lt hpos), ← Finset.sum_div]
    exact div_self hne

theorem abs_dot_roundedUnitVec_le_one {ι : Type*} [Fintype ι]
    (R : Fin 3 → EuclideanSpace ℝ ι) (v₁ v₂ : EuclideanSpace ℝ ι) :
    |∑ r : Fin 3, roundedUnitVec R v₁ r * roundedUnitVec R v₂ r| ≤ 1 := by
  have h1 := roundedUnitVec_norm_sq R v₁
  have h2 := roundedUnitVec_norm_sq R v₂
  have hcs : (∑ r : Fin 3, roundedUnitVec R v₁ r * roundedUnitVec R v₂ r) ^ 2 ≤
      (∑ r : Fin 3, roundedUnitVec R v₁ r ^ 2) * (∑ r : Fin 3, roundedUnitVec R v₂ r ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  rw [h1, h2, mul_one] at hcs
  exact abs_le_one_of_sq_le_one hcs

theorem measurable_roundedUnitVec {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    Measurable fun R : Fin 3 → EuclideanSpace ℝ ι ↦ roundedUnitVec R v := by
  unfold roundedUnitVec
  have hg : ∀ r : Fin 3, Measurable fun R : Fin 3 → EuclideanSpace ℝ ι ↦ ⟪v, R r⟫ := fun r ↦
    (continuous_const.inner (continuous_apply r)).measurable
  have hn : Measurable fun R : Fin 3 → EuclideanSpace ℝ ι ↦ √(∑ r : Fin 3, ⟪v, R r⟫ ^ 2) :=
    (Finset.measurable_sum Finset.univ fun r _ ↦ (hg r).pow_const 2).sqrt
  refine Measurable.ite (measurableSet_eq_fun hn measurable_const) measurable_const ?_
  exact Measurable.of_eval fun r ↦ (hg r).div hn

theorem integrable_dot_roundedUnitVec {ι : Type*} [Fintype ι] (v₁ v₂ : EuclideanSpace ℝ ι) :
    Integrable (fun R ↦ ∑ r : Fin 3, roundedUnitVec R v₁ r * roundedUnitVec R v₂ r)
      (gaussianMatrixMeasure ι) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun R ↦ ?_)
  · exact (Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_pi_apply r).comp (measurable_roundedUnitVec v₁)).mul
      ((measurable_pi_apply r).comp (measurable_roundedUnitVec v₂))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_dot_roundedUnitVec_le_one R v₁ v₂

end GaussianRoundingDef

/-! ### Elementary Schwinger-parameter proof of BOV14 Lemma 2.1 (`m = 3`) -/

section BOV14Proof

/-- Schwinger identity `∫_{s > 0} s^(-1/2) exp(-a s) ds = √(π / a)` for `a > 0`. -/
private theorem integral_Ioi_rpow_neg_half_exp (a : ℝ) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * Real.exp (-a * s) = √(Real.pi / a) := by
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro hs; exact ⟨√s, Real.sqrt_pos.mpr hs, Real.sq_sqrt (le_of_lt hs)⟩
  have hinj : Set.InjOn (fun u : ℝ ↦ u ^ 2) (Ioi (0 : ℝ)) := by
    intro u hu v hv hEq
    have hsq : u ^ 2 = v ^ 2 := hEq
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (le_of_lt hu), Real.sqrt_sq (le_of_lt hv)] at this
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * u) (Ioi 0) u :=
    fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt.congr_deriv (by ring)
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ |2 * u| • ((u ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-a * u ^ 2)))
      (fun u : ℝ ↦ 2 * Real.exp (-a * u ^ 2)) (Ioi (0 : ℝ)) := by
    intro u hu
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * u)]
    have hrpow : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (le_of_lt hu0)]
      norm_num
      exact Real.rpow_neg_one u
    rw [hrpow]
    have hune : u ≠ 0 := ne_of_gt hu0
    field_simp [hune]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_gaussian_Ioi]
  ring

private theorem lintegral_Ioi_rpow_neg_half_exp {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * Real.exp (-a * s)) =
      ENNReal.ofReal (√(Real.pi / a)) := by
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-a * s)) (Ioi 0) := by
    simpa [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := a)
        (by norm_num) (by norm_num) ha
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-a * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (le_of_lt (Real.exp_pos _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_neg_half_exp a]

/-- Second Gaussian moment `∫ x, x² exp(-b x²) = √(π / b) / (2 b)` for `b > 0`, deduced from
`ProbabilityTheory.variance_id_gaussianReal`. -/
private theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(Real.pi / b) / (2 * b) := by
  let v : ℝ≥0 := Real.toNNReal (2 * b)⁻¹
  have hv_val : (v : ℝ) = (2 * b)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hv_ne : v ≠ 0 := by
    intro h; have h1 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv_val] at h1; exact inv_ne_zero (by positivity) h1
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  rw [integral_gaussianReal_eq_integral_smul hv_ne] at hvar
  have hcongr : (fun x : ℝ ↦ gaussianPDFReal 0 v x • x ^ 2) =
      (fun x : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * (x ^ 2 * Real.exp (-b * x ^ 2))) := by
    funext x
    simp only [gaussianPDFReal_def, sub_zero, smul_eq_mul]
    rw [hv_val]
    have harg : -x ^ 2 / (2 * (2 * b)⁻¹) = -b * x ^ 2 := by
      have hbne : b ≠ 0 := ne_of_gt hb
      field_simp [hbne]
    rw [harg]
    ring
  rw [hcongr, integral_const_mul] at hvar
  have hsqrt : √(2 * Real.pi * (v : ℝ)) = √(Real.pi / b) := by
    congr 1; rw [hv_val]; have hbne : b ≠ 0 := ne_of_gt hb; field_simp [hbne]
  rw [hsqrt, hv_val] at hvar
  have hsp_ne : √(Real.pi / b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb))
  have hmul := congrArg (√(Real.pi / b) * ·) hvar
  rw [← mul_assoc, mul_inv_cancel₀ hsp_ne, one_mul] at hmul
  rw [hmul]; ring

/-- Shifted Gaussian integral `∫ h, exp(-a (h + m)²) = √(π / a)`. -/
private theorem integral_exp_neg_mul_add_sq {a : ℝ} (m : ℝ) :
    ∫ h : ℝ, Real.exp (-a * (h + m) ^ 2) = √(Real.pi / a) := by
  rw [integral_add_right_eq_self (fun h : ℝ ↦ Real.exp (-a * h ^ 2)) m, integral_gaussian]

/-- Shifted odd Gaussian integral `∫ h, h * exp(-a (h + m)²) = -m * √(π / a)` for `a > 0`. -/
private theorem integral_mul_exp_neg_mul_add_sq {a : ℝ} (ha : 0 < a) (m : ℝ) :
    ∫ h : ℝ, h * Real.exp (-a * (h + m) ^ 2) = -m * √(Real.pi / a) := by
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun u : ℝ ↦ (u - m) * Real.exp (-a * u ^ 2)) m
  have heq : (fun h : ℝ ↦ (h + m - m) * Real.exp (-a * (h + m) ^ 2)) =
      fun h : ℝ ↦ h * Real.exp (-a * (h + m) ^ 2) := by funext h; simp
  rw [heq] at hshift; rw [hshift]
  have hsub : (fun u : ℝ ↦ (u - m) * Real.exp (-a * u ^ 2)) =
      fun u : ℝ ↦ u * Real.exp (-a * u ^ 2) - m * Real.exp (-a * u ^ 2) := by funext u; ring
  rw [hsub, integral_sub (integrable_mul_exp_neg_mul_sq ha)
    ((integrable_exp_neg_mul_sq ha).const_mul m)]
  have hodd : ∫ u : ℝ, u * Real.exp (-a * u ^ 2) = 0 := by
    have hneg := integral_neg_eq_self (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2)) volume
    have hflip : (fun u : ℝ ↦ -u * Real.exp (-a * (-u) ^ 2)) =
        fun u : ℝ ↦ -(u * Real.exp (-a * u ^ 2)) := by funext u; ring_nf
    rw [hflip, integral_neg] at hneg
    linarith
  rw [hodd, integral_const_mul, integral_gaussian]; ring

private theorem schwinger_denom_pos {x s t : ℝ} (hx : |x| ≤ 1) (hs : 0 < s) (ht : 0 < t) :
    0 < (1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := sq_le_one_of_abs_le_one hx
  nlinarith [mul_pos hs ht]

/-- 2D correlated Gaussian Laplace transform:
`𝔼_{(g,w) ~ correlatedGaussian x} [exp(-s g² - t w²)] = ((1 + 2s)(1 + 2t) - 4 s t x²)^(-1/2)`. -/
private theorem integral_correlatedGaussian_exp {x s t : ℝ} (hx : |x| ≤ 1) (hs : 0 < s)
    (ht : 0 < t) :
    ∫ q : ℝ × ℝ, Real.exp (-s * q.1 ^ 2 - t * q.2 ^ 2) ∂correlatedGaussian x =
      ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [correlatedGaussian_def]
  have hφ : Measurable fun g : ℝ × ℝ ↦ (g.1, x * g.1 + √(1 - x ^ 2) * g.2) := by fun_prop
  have hcont : Continuous fun q : ℝ × ℝ ↦ Real.exp (-s * q.1 ^ 2 - t * q.2 ^ 2) := by fun_prop
  rw [integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
  dsimp only
  have hint_prod : Integrable (fun g : ℝ × ℝ ↦
      Real.exp (-s * g.1 ^ 2 - t * (x * g.1 + √(1 - x ^ 2) * g.2) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnonpos : -s * g.1 ^ 2 - t * (x * g.1 + √(1 - x ^ 2) * g.2) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg g.1, sq_nonneg (x * g.1 + √(1 - x ^ 2) * g.2)]
    exact Real.exp_le_one_iff.mpr hnonpos
  rw [integral_prod _ hint_prod]
  let c := √(1 - x ^ 2)
  have hc2 : c ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith [sq_le_one_of_abs_le_one hx])
  let A : ℝ := 1 + 2 * t * c ^ 2
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hD_pos : 0 < (1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2 := schwinger_denom_pos hx hs ht
  have hinner : ∀ g : ℝ,
      ∫ h : ℝ, Real.exp (-s * g ^ 2 - t * (x * g + √(1 - x ^ 2) * h) ^ 2) ∂gaussianReal 0 1 =
        (√A)⁻¹ * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) := fun g ↦ by
    rw [integral_gaussianReal_eq_integral_smul (one_ne_zero)]
    have hcomp : ∀ h : ℝ,
        gaussianPDFReal 0 1 h • Real.exp (-s * g ^ 2 - t * (x * g + √(1 - x ^ 2) * h) ^ 2) =
          (√(2 * Real.pi))⁻¹ * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) *
            Real.exp (-(A / 2) * (h + (2 * t * x * c / A) * g) ^ 2) := fun h ↦ by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      have hAne : A ≠ 0 := ne_of_gt hA_pos
      dsimp only [A, c] at hAne ⊢
      field_simp [hAne]; ring
    simp_rw [hcomp, integral_const_mul, integral_exp_neg_mul_add_sq]
    have hsq : √(Real.pi / (A / 2)) = √(2 * Real.pi) * (√A)⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ne_of_gt hA_pos]
    rw [hsq]
    have h2pi : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [h2pi]
  simp_rw [hinner, integral_const_mul]
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero)]
  let D : ℝ := (1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2
  have hDA : A * (1 + 2 * s) + 2 * t * x ^ 2 = D := by dsimp only [A, D]; rw [hc2]; ring
  have houter : ∀ g : ℝ,
      gaussianPDFReal 0 1 g • Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) =
        (√(2 * Real.pi))⁻¹ * Real.exp (-(D / (2 * A)) * g ^ 2) := fun g ↦ by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have hAne : A ≠ 0 := ne_of_gt hA_pos
    field_simp [hAne]
    linear_combination -g ^ 2 * hDA
  simp_rw [houter, integral_const_mul, integral_gaussian]
  have hsq2 : √(Real.pi / (D / (2 * A))) = √(2 * Real.pi) * √A * (√D)⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [ne_of_gt hA_pos, ne_of_gt hD_pos]
  rw [hsq2]
  have h2pi : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hsqA : √A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
  rw [Real.rpow_neg (le_of_lt hD_pos), ← Real.sqrt_eq_rpow]
  field_simp [h2pi, hsqA]
  dsimp only [D]; ring_nf

/-- Elementary Gaussian-product bound `|a b exp(-s a² - t b²)| ≤ (2 √(s t))⁻¹` for `s, t > 0`. -/
private theorem abs_mul_exp_neg_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a b : ℝ) :
    |a * b * Real.exp (-s * a ^ 2 - t * b ^ 2)| ≤ (2 * √(s * t))⁻¹ := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |a * b| ≤ (s * a ^ 2 + t * b ^ 2) / (2 * √(s * t)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : 0 ≤ (√s * |a| - √t * |b|) ^ 2 := sq_nonneg _
    have hmul : √s * √t = √(s * t) := (Real.sqrt_mul (le_of_lt hs) t).symm
    have hexp : (√s * |a| - √t * |b|) ^ 2 =
        s * a ^ 2 + t * b ^ 2 - 2 * √(s * t) * (|a| * |b|) := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hs), Real.sq_sqrt (le_of_lt ht),
        sq_abs, sq_abs]
      linear_combination -2 * |a| * |b| * hmul
    rw [abs_mul]; linarith
  have h2 : (s * a ^ 2 + t * b ^ 2) * Real.exp (-s * a ^ 2 - t * b ^ 2) ≤ 1 := by
    have hu : s * a ^ 2 + t * b ^ 2 + 1 ≤ Real.exp (s * a ^ 2 + t * b ^ 2) := by
      linarith [Real.add_one_le_exp (s * a ^ 2 + t * b ^ 2)]
    have hexp : Real.exp (-s * a ^ 2 - t * b ^ 2) = (Real.exp (s * a ^ 2 + t * b ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
  calc
    |a * b| * Real.exp (-s * a ^ 2 - t * b ^ 2)
      ≤ ((s * a ^ 2 + t * b ^ 2) / (2 * √(s * t))) * Real.exp (-s * a ^ 2 - t * b ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    _ = (2 * √(s * t))⁻¹ * ((s * a ^ 2 + t * b ^ 2) * Real.exp (-s * a ^ 2 - t * b ^ 2)) := by ring
    _ ≤ (2 * √(s * t))⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * √(s * t))⁻¹ := mul_one _

/-- 2D correlated Gaussian weighted Laplace transform:
`𝔼_{(g,w) ~ correlatedGaussian x} [g w exp(-s g² - t w²)] = x * D(s, t, x)^(-3/2)`. -/
private theorem integral_correlatedGaussian_mul_exp {x s t : ℝ} (hx : |x| ≤ 1) (hs : 0 < s)
    (ht : 0 < t) :
    ∫ q : ℝ × ℝ, q.1 * q.2 * Real.exp (-s * q.1 ^ 2 - t * q.2 ^ 2) ∂correlatedGaussian x =
      x * ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [correlatedGaussian_def]
  have hφ : Measurable fun g : ℝ × ℝ ↦ (g.1, x * g.1 + √(1 - x ^ 2) * g.2) := by fun_prop
  have hcont : Continuous fun q : ℝ × ℝ ↦ q.1 * q.2 * Real.exp (-s * q.1 ^ 2 - t * q.2 ^ 2) := by
    fun_prop
  rw [integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
  dsimp only
  have hint_prod : Integrable (fun g : ℝ × ℝ ↦
      g.1 * (x * g.1 + √(1 - x ^ 2) * g.2) *
        Real.exp (-s * g.1 ^ 2 - t * (x * g.1 + √(1 - x ^ 2) * g.2) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (by fun_prop) (2 * √(s * t))⁻¹
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_exp_neg_le hs ht g.1 (x * g.1 + √(1 - x ^ 2) * g.2)
  rw [integral_prod _ hint_prod]
  let c := √(1 - x ^ 2)
  have hc2 : c ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith [sq_le_one_of_abs_le_one hx])
  let A : ℝ := 1 + 2 * t * c ^ 2
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let D : ℝ := (1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2
  have hD_pos : 0 < D := schwinger_denom_pos hx hs ht
  have hDA : A * (1 + 2 * s) + 2 * t * x ^ 2 = D := by dsimp only [A, D]; rw [hc2]; ring
  have hinner : ∀ g : ℝ,
      ∫ h : ℝ, g * (x * g + √(1 - x ^ 2) * h) *
          Real.exp (-s * g ^ 2 - t * (x * g + √(1 - x ^ 2) * h) ^ 2) ∂gaussianReal 0 1 =
        (x / A) * (√A)⁻¹ * g ^ 2 * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) := fun g ↦ by
    rw [integral_gaussianReal_eq_integral_smul (one_ne_zero)]
    let K : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2)
    let m : ℝ := (2 * t * x * c / A) * g
    have hcomp : ∀ h : ℝ,
        gaussianPDFReal 0 1 h • (g * (x * g + √(1 - x ^ 2) * h) *
            Real.exp (-s * g ^ 2 - t * (x * g + √(1 - x ^ 2) * h) ^ 2)) =
          (K * x * g ^ 2) * Real.exp (-(A / 2) * (h + m) ^ 2) +
          (K * c * g) * (h * Real.exp (-(A / 2) * (h + m) ^ 2)) := fun h ↦ by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
      have hexp : Real.exp (-h ^ 2 / 2) * Real.exp (-s * g ^ 2 - t * (x * g + c * h) ^ 2) =
          Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) * Real.exp (-(A / 2) * (h + m) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        have hAne : A ≠ 0 := ne_of_gt hA_pos
        dsimp only [A, m] at hAne ⊢; field_simp [hAne]; ring
      change (√(2 * Real.pi))⁻¹ * Real.exp (-h ^ 2 / 2) *
          (g * (x * g + c * h) * Real.exp (-s * g ^ 2 - t * (x * g + c * h) ^ 2)) = _
      calc
        (√(2 * Real.pi))⁻¹ * Real.exp (-h ^ 2 / 2) *
            (g * (x * g + c * h) * Real.exp (-s * g ^ 2 - t * (x * g + c * h) ^ 2))
          = (√(2 * Real.pi))⁻¹ * (g * (x * g + c * h)) *
              (Real.exp (-h ^ 2 / 2) * Real.exp (-s * g ^ 2 - t * (x * g + c * h) ^ 2)) := by ring
        _ = (√(2 * Real.pi))⁻¹ * (g * (x * g + c * h)) *
              (Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) *
                Real.exp (-(A / 2) * (h + m) ^ 2)) := by rw [hexp]
        _ = (K * x * g ^ 2) * Real.exp (-(A / 2) * (h + m) ^ 2) +
            (K * c * g) * (h * Real.exp (-(A / 2) * (h + m) ^ 2)) := by dsimp only [K]; ring
    have hint1 : Integrable (fun h : ℝ ↦ Real.exp (-(A / 2) * (h + m) ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < A / 2)).comp_add_right m
    have hint2 : Integrable (fun h : ℝ ↦ h * Real.exp (-(A / 2) * (h + m) ^ 2)) := by
      have h1 := (integrable_mul_exp_neg_mul_sq (by positivity : 0 < A / 2)).comp_add_right m
      have h2 := hint1.const_mul m
      have hEq : (fun h : ℝ ↦ h * Real.exp (-(A / 2) * (h + m) ^ 2)) =
          (fun h : ℝ ↦ (h + m) * Real.exp (-(A / 2) * (h + m) ^ 2)) -
          (fun h : ℝ ↦ m * Real.exp (-(A / 2) * (h + m) ^ 2)) := by
        funext h; simp only [Pi.sub_apply]; ring
      rw [hEq]; exact h1.sub h2
    simp_rw [hcomp]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_add_sq, integral_mul_exp_neg_mul_add_sq (by positivity)]
    have hsq : √(Real.pi / (A / 2)) = √(2 * Real.pi) * (√A)⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ne_of_gt hA_pos]
    rw [hsq]
    have h2pi : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hAne : A ≠ 0 := ne_of_gt hA_pos
    dsimp only [K, m]
    have hsimp : x - c * (2 * t * x * c / A) = x / A := by
      dsimp only [A] at hAne ⊢; field_simp [hAne]; ring
    calc
      (√(2 * Real.pi))⁻¹ * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) * x * g ^ 2 *
          (√(2 * Real.pi) * (√A)⁻¹) +
        (√(2 * Real.pi))⁻¹ * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) * c * g *
          (-(2 * t * x * c / A * g) * (√(2 * Real.pi) * (√A)⁻¹))
        = (x - c * (2 * t * x * c / A)) * (√A)⁻¹ * g ^ 2 *
            Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) := by field_simp [h2pi]; ring
      _ = (x / A) * (√A)⁻¹ * g ^ 2 * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) := by rw [hsimp]
  simp_rw [hinner]
  have hfact : (fun g : ℝ ↦ (x / A) * (√A)⁻¹ * g ^ 2 * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2)) =
      fun g : ℝ ↦ ((x / A) * (√A)⁻¹) * (g ^ 2 * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2)) := by
    funext g; ring
  rw [hfact, integral_const_mul, integral_gaussianReal_eq_integral_smul (one_ne_zero)]
  have houter : ∀ g : ℝ,
      gaussianPDFReal 0 1 g • (g ^ 2 * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2)) =
        (√(2 * Real.pi))⁻¹ * (g ^ 2 * Real.exp (-(D / (2 * A)) * g ^ 2)) := fun g ↦ by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    have hexp : Real.exp (-g ^ 2 / 2) * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2) =
        Real.exp (-(D / (2 * A)) * g ^ 2) := by
      rw [← Real.exp_add]; congr 1
      have hAne : A ≠ 0 := ne_of_gt hA_pos
      field_simp [hAne]; linear_combination -g ^ 2 * hDA
    calc
      (√(2 * Real.pi))⁻¹ * Real.exp (-g ^ 2 / 2) * (g ^ 2 * Real.exp (-(s + t * x ^ 2 / A) * g ^ 2))
        = (√(2 * Real.pi))⁻¹ * (g ^ 2 * (Real.exp (-g ^ 2 / 2) *
            Real.exp (-(s + t * x ^ 2 / A) * g ^ 2))) := by ring
      _ = (√(2 * Real.pi))⁻¹ * (g ^ 2 * Real.exp (-(D / (2 * A)) * g ^ 2)) := by rw [hexp]
  simp_rw [houter, integral_const_mul,
    integral_sq_mul_exp_neg_mul_sq (by positivity : 0 < D / (2 * A))]
  have hsq2 : √(Real.pi / (D / (2 * A))) = √(2 * Real.pi) * √A * (√D)⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [ne_of_gt hA_pos, ne_of_gt hD_pos]
  rw [hsq2]
  have hpow32 : D ^ (-(3 / 2 : ℝ)) = (D * √D)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hD_pos)]
    congr 1
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add hD_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow32]
  have h2pi : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hsqA : √A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
  have hsqD : √D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
  have hAne : A ≠ 0 := ne_of_gt hA_pos
  have hDne : D ≠ 0 := ne_of_gt hD_pos
  have hAeq : √A * √A = A := Real.mul_self_sqrt (le_of_lt hA_pos)
  field_simp [h2pi, hsqA, hsqD, hAne, hDne]

/-- 1D Beta-like integral `∫_{u ∈ (0, 1)} u^(k - 1/2) (1 - u) du = 1 / ((k + 1/2)(k + 3/2))`. -/
private theorem integral_Ioo_rpow_mul_one_sub (k : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ ((k : ℝ) - 1 / 2) * (1 - u) =
      1 / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_congr_ae (g := fun u : ℝ ↦
      u ^ ((k : ℝ) - 1 / 2) - u ^ ((k : ℝ) + 1 / 2)) (Filter.Eventually.of_forall fun u hu ↦ by
    have hu0 : 0 < u := ((Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hu).1
    rw [mul_sub, mul_one, show (k : ℝ) + 1 / 2 = ((k : ℝ) - 1 / 2) + 1 by ring,
      Real.rpow_add hu0, Real.rpow_one])]
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ u ^ ((k : ℝ) - 1 / 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ ((k : ℝ) + 1 / 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [intervalIntegral.integral_sub hi1 hi2,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k])),
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k])),
    Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]),
    Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]), sub_zero,
    show (k : ℝ) - 1 / 2 + 1 = (k : ℝ) + 1 / 2 by ring,
    show (k : ℝ) + 1 / 2 + 1 = (k : ℝ) + 3 / 2 by ring]
  have hd1 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hd2 : (k : ℝ) + 3 / 2 ≠ 0 := by positivity
  field_simp [hd1, hd2]; ring

private theorem lintegral_Ioo_rpow_mul_one_sub (k : ℕ) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ ((k : ℝ) - 1 / 2) * (1 - u)) =
      ENNReal.ofReal (1 / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ ((k : ℝ) - 1 / 2) * (1 - u)) (Ioo 0 1) := by
    unfold IntegrableOn
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change IntegrableOn (fun u : ℝ ↦ u ^ ((k : ℝ) - 1 / 2) * (1 - u)) (Ioc 0 1) volume
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ ((k : ℝ) - 1 / 2)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2 : IntervalIntegrable (fun u : ℝ ↦ u ^ ((k : ℝ) + 1 / 2)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine (h1.sub h2).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := ((Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hu).1
    rw [mul_sub, mul_one, show (k : ℝ) + 1 / 2 = ((k : ℝ) - 1 / 2) + 1 by ring,
      Real.rpow_add hu0, Real.rpow_one]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun u : ℝ ↦ u ^ ((k : ℝ) - 1 / 2) * (1 - u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (by linarith [hu.2])
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioo_rpow_mul_one_sub k]

private theorem choose_five_halves_succ (k : ℕ) :
    Ring.choose ((5 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
      Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (((k : ℝ) + 5 / 2) / ((k : ℝ) + 1)) := by
  have harg : (5 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = ((5 / 2 : ℝ) + (k : ℝ) - 1) + 1 := by
    push_cast; ring
  rw [harg]
  have hmul := Ring.choose_add_smul_choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k 1
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at hmul
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsum : (5 / 2 : ℝ) + (k : ℝ) - 1 + 1 = (k : ℝ) + 5 / 2 := by ring
  push_cast at hmul
  rw [hsum] at hmul ⊢
  rw [← mul_div_assoc, eq_div_iff hk1]
  linarith

/-- Exact algebraic match between the binomial coefficient from `(1 - z)^(-5/2)` divided by
`((k + 1/2)(k + 3/2))²` and `f3Coeff k`. -/
private theorem binomial_coeff_mul_beta_sq_eq_f3Coeff (k : ℕ) :
    (3 / (2 * Real.pi)) * Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k *
        (1 / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) ^ 2 = f3Coeff k := by
  induction k with
  | zero =>
    rw [f3Coeff_zero]
    simp only [Nat.cast_zero, Ring.choose_zero_right, mul_one, zero_add]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring
  | succ k ih =>
    rw [f3Coeff_succ, ← ih, choose_five_halves_succ]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h1 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 3 / 2 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 5 / 2 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hpi, h1, h2, h3, h4]
    ring

/-- Change of variables from `Ioi 0` to `Ioo 0 1` via `s = u / (2 (1 - u))` for the double
Schwinger integral. -/
private theorem lintegral_Ioi_schwinger_eq_Ioo (x : ℝ) (hx : |x| ≤ 1) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(5 / 2 : ℝ))) =
      ENNReal.ofReal (1 / 2) *
        ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
            (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))) := by
  let ψ : ℝ → ℝ := fun u ↦ u / (2 * (1 - u))
  have hψ_img : ψ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, ψ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (by linarith)
    · intro hs
      refine ⟨2 * s / (1 + 2 * s), ⟨div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have h1 : 1 + 2 * s ≠ 0 := by linarith
        field_simp [h1]; ring
  have hψ_inj : Set.InjOn ψ (Ioo (0 : ℝ) 1) := by
    intro u hu v hv hEq
    have h1 : 1 - u ≠ 0 := by linarith [hu.2]
    have h2 : 1 - v ≠ 0 := by linarith [hv.2]
    dsimp only [ψ] at hEq
    rw [div_eq_div_iff (by positivity) (by positivity)] at hEq
    nlinarith
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (1 / (2 * (1 - u) ^ 2)) (Ioo 0 1) u := fun u hu ↦ by
    have h1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd : HasDerivAt ψ ((1 * (2 * (1 - u)) - u * (-2)) / (2 * (1 - u)) ^ 2) u := by
      have hnum : HasDerivAt (fun y : ℝ ↦ y) 1 u := hasDerivAt_id u
      have hden : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y)) (-2) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 2
      exact hnum.div hden (by positivity)
    exact hd.hasDerivWithinAt.congr_deriv (by field_simp [h1]; ring)
  have hchg : ∀ f : ℝ → ℝ, (∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s) →
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s)) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / (2 * (1 - u) ^ 2)) * f (ψ u)) := fun f _ ↦ by
    rw [← hψ_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hψ_deriv hψ_inj]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpos : 0 < 1 / (2 * (1 - u) ^ 2) := by
      have : 0 < 1 - u := by linarith [hu.2]
      positivity
    rw [abs_of_pos hpos, ← ENNReal.ofReal_mul (le_of_lt hpos)]
  have halg : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      (1 / (2 * (1 - u) ^ 2)) * ((1 / (2 * (1 - v) ^ 2)) *
        (ψ u ^ (-(1 / 2 : ℝ)) * ψ v ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * ψ u) * (1 + 2 * ψ v) - 4 * ψ u * ψ v * x ^ 2) ^ (-(5 / 2 : ℝ)))) =
      (1 / 2) * (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
        (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))) := fun u hu v hv ↦ by
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hv0 : 0 < v := hv.1
    have hv1 : 0 < 1 - v := by linarith [hv.2]
    have h1u : 1 + 2 * ψ u = (1 - u)⁻¹ := by
      dsimp only [ψ]; field_simp [ne_of_gt hu1]; ring
    have h1v : 1 + 2 * ψ v = (1 - v)⁻¹ := by
      dsimp only [ψ]; field_simp [ne_of_gt hv1]; ring
    have hD : (1 + 2 * ψ u) * (1 + 2 * ψ v) - 4 * ψ u * ψ v * x ^ 2 =
        (1 - u * v * x ^ 2) / ((1 - u) * (1 - v)) := by
      rw [h1u, h1v]; dsimp only [ψ]; field_simp [ne_of_gt hu1, ne_of_gt hv1]; ring
    have hz : 0 < 1 - u * v * x ^ 2 := by
      have hx2 : x ^ 2 ≤ 1 := sq_le_one_of_abs_le_one hx
      have huv : u * v < 1 := by nlinarith [hu.2, hv.2]
      nlinarith [mul_nonneg (le_of_lt hu0) (le_of_lt hv0)]
    have hDpow : ((1 + 2 * ψ u) * (1 + 2 * ψ v) - 4 * ψ u * ψ v * x ^ 2) ^ (-(5 / 2 : ℝ)) =
        ((1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))⁻¹ *
          ((1 - u) ^ (5 / 2 : ℝ) * (1 - v) ^ (5 / 2 : ℝ)) := by
      rw [hD, Real.div_rpow (le_of_lt hz) (by positivity),
        Real.rpow_neg (le_of_lt hz), Real.rpow_neg (by positivity),
        div_eq_mul_inv, inv_inv, Real.mul_rpow (le_of_lt hu1) (le_of_lt hv1)]
    have hψ_pow : ∀ w : ℝ, 0 < w → w < 1 →
        ψ w ^ (-(1 / 2 : ℝ)) = w ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          (1 - w) ^ (1 / 2 : ℝ) := fun w hw0 hw1 ↦ by
      have hw1' : 0 < 1 - w := by linarith
      dsimp only [ψ]
      rw [Real.div_rpow (le_of_lt hw0) (by positivity), Real.mul_rpow (by norm_num) (le_of_lt hw1'),
        div_eq_mul_inv, mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (le_of_lt hw1'), inv_inv, inv_inv]
      ring
    rw [hDpow, hψ_pow u hu0 hu.2, hψ_pow v hv0 hv.2]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hu_pow : (1 - u) ^ (1 / 2 : ℝ) * (1 - u) ^ (5 / 2 : ℝ) = (1 - u) ^ 3 := by
      rw [← Real.rpow_add hu1]; norm_num
    have hv_pow : (1 - v) ^ (1 / 2 : ℝ) * (1 - v) ^ (5 / 2 : ℝ) = (1 - v) ^ 3 := by
      rw [← Real.rpow_add hv1]; norm_num
    have h1u_ne : 1 - u ≠ 0 := ne_of_gt hu1
    have h1v_ne : 1 - v ≠ 0 := ne_of_gt hv1
    have h4 : (1 / (2 * (1 - u) ^ 2)) * (1 / (2 * (1 - v) ^ 2)) =
        1 / (4 * (1 - u) ^ 2 * (1 - v) ^ 2) := by field_simp [h1u_ne, h1v_ne]; ring
    calc
      1 / (2 * (1 - u) ^ 2) * (1 / (2 * (1 - v) ^ 2) *
          (u ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ) *
            (v ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - v) ^ (1 / 2 : ℝ)) *
            (((1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))⁻¹ *
              ((1 - u) ^ (5 / 2 : ℝ) * (1 - v) ^ (5 / 2 : ℝ)))))
        = (1 / (2 * (1 - u) ^ 2) * (1 / (2 * (1 - v) ^ 2))) *
            ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) *
            ((1 - u) ^ (1 / 2 : ℝ) * (1 - u) ^ (5 / 2 : ℝ)) *
            ((1 - v) ^ (1 / 2 : ℝ) * (1 - v) ^ (5 / 2 : ℝ)) *
            (u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) *
              ((1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))⁻¹) := by ring
      _ = 1 / (4 * (1 - u) ^ 2 * (1 - v) ^ 2) * 2 * (1 - u) ^ 3 * (1 - v) ^ 3 *
            (u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) *
              ((1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))⁻¹) := by rw [h4, h2, hu_pow, hv_pow]
      _ = 1 / 2 * (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
            (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))) := by
          field_simp [h1u_ne, h1v_ne]; ring
  have hinner_chg : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(5 / 2 : ℝ))) =
        ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / (2 * (1 - v) ^ 2)) *
          (s ^ (-(1 / 2 : ℝ)) * ψ v ^ (-(1 / 2 : ℝ)) *
            ((1 + 2 * s) * (1 + 2 * ψ v) - 4 * s * ψ v * x ^ 2) ^ (-(5 / 2 : ℝ)))) := fun s hs ↦
    hchg _ fun t ht ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _)
        (Real.rpow_nonneg (le_of_lt ht) _))
        (Real.rpow_nonneg (le_of_lt (schwinger_denom_pos hx hs ht)) _)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_chg]
  have hmeas_sv : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((1 / (2 * (1 - p.2) ^ 2)) *
      (p.1 ^ (-(1 / 2 : ℝ)) * ψ p.2 ^ (-(1 / 2 : ℝ)) *
        ((1 + 2 * p.1) * (1 + 2 * ψ p.2) - 4 * p.1 * ψ p.2 * x ^ 2) ^ (-(5 / 2 : ℝ)))) := by
    dsimp only [ψ]; fun_prop
  rw [lintegral_lintegral_swap hmeas_sv.aemeasurable]
  have houter_chg : ∀ v ∈ Ioo (0 : ℝ) 1,
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((1 / (2 * (1 - v) ^ 2)) *
          (s ^ (-(1 / 2 : ℝ)) * ψ v ^ (-(1 / 2 : ℝ)) *
            ((1 + 2 * s) * (1 + 2 * ψ v) - 4 * s * ψ v * x ^ 2) ^ (-(5 / 2 : ℝ)))) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / 2) *
          (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
            (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ)))) := fun v hv ↦ by
    rw [hchg _ fun s hs ↦ by
      have hv1 : 0 < 1 - v := by linarith [hv.2]
      have hψv : 0 < ψ v := div_pos hv.1 (by linarith)
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _)
          (Real.rpow_nonneg (le_of_lt hψv) _))
          (Real.rpow_nonneg (le_of_lt (schwinger_denom_pos hx hs hψv)) _))]
    exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [halg u hu v hv]
  rw [setLIntegral_congr_fun measurableSet_Ioo houter_chg]
  have hmeas_uv : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((1 / 2) *
      (p.2 ^ (-(1 / 2 : ℝ)) * (1 - p.2) * p.1 ^ (-(1 / 2 : ℝ)) * (1 - p.1) *
        (1 / (1 - p.2 * p.1 * x ^ 2) ^ (5 / 2 : ℝ)))) := by fun_prop
  rw [lintegral_lintegral_swap hmeas_uv.aemeasurable]
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
  rw [ENNReal.ofReal_mul (by norm_num)]

/-- Evaluation of the double `(0, 1)²` Schwinger integral as a power series via
`Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (5 / 2)` and Tonelli's theorem. -/
private theorem lintegral_Ioo_schwinger_eq_tsum (x : ℝ) (hx : |x| ≤ 1) :
    ENNReal.ofReal (3 / (2 * Real.pi)) *
        ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
            (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))) =
      ENNReal.ofReal (∑' k : ℕ, f3Coeff k * (x ^ 2) ^ k) := by
  have heball : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      u * v * x ^ 2 ∈ Metric.eball (0 : ℝ) 1 := fun u hu v hv ↦ by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    have hx2 : x ^ 2 ≤ 1 := sq_le_one_of_abs_le_one hx
    have huv0 : 0 ≤ u * v * x ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hu.1) (le_of_lt hv.1))
      (sq_nonneg x)
    have huv1 : u * v < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have hlt : u * v * x ^ 2 < 1 := by nlinarith [mul_nonneg (le_of_lt hu.1) (le_of_lt hv.1)]
    rw [abs_of_nonneg huv0]
    exact ENNReal.ofReal_lt_one.mpr hlt
  have hchoose_nn : ∀ k : ℕ, 0 ≤ Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [choose_five_halves_succ]; exact mul_nonneg ih (by positivity)
  have hterm_eq : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
          (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))) =
        ∑' k : ℕ, ENNReal.ofReal (Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k *
          (u ^ ((k : ℝ) - 1 / 2) * (1 - u)) * (v ^ ((k : ℝ) - 1 / 2) * (1 - v))) := by
    intro u hu v hv
    have hfp := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (5 / 2 : ℝ)).hasSum
      (heball u hu v hv)
    have hseries : 1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ) =
        ∑' k : ℕ, Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (u * v * x ^ 2) ^ k := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
        using hfp.tsum_eq.symm
    have hsum : Summable fun k : ℕ ↦
        Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (u * v * x ^ 2) ^ k := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hfp.summable
    rw [hseries, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      have h1 : 0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _)
          (by linarith [hu.2])) (Real.rpow_nonneg (le_of_lt hv.1) _)) (by linarith [hv.2])
      have h2 : 0 ≤ Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (u * v * x ^ 2) ^ k :=
        mul_nonneg (hchoose_nn k) (pow_nonneg (mul_nonneg (mul_nonneg (le_of_lt hu.1)
          (le_of_lt hv.1)) (sq_nonneg x)) k)
      exact mul_nonneg h1 h2) (hsum.mul_left _)]
    congr 1; funext k; congr 1
    rw [mul_pow, mul_pow]
    have huk : u ^ (-(1 / 2 : ℝ)) * u ^ k = u ^ ((k : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast u k, ← Real.rpow_add hu.1]; congr 1; ring
    have hvk : v ^ (-(1 / 2 : ℝ)) * v ^ k = v ^ ((k : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast v k, ← Real.rpow_add hv.1]; congr 1; ring
    calc
      u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
          (Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (u ^ k * v ^ k * (x ^ 2) ^ k))
        = Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k *
            ((u ^ (-(1 / 2 : ℝ)) * u ^ k) * (1 - u)) *
            ((v ^ (-(1 / 2 : ℝ)) * v ^ k) * (1 - v)) := by ring
      _ = Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k *
            (u ^ ((k : ℝ) - 1 / 2) * (1 - u)) * (v ^ ((k : ℝ) - 1 / 2) * (1 - v)) := by
          rw [huk, hvk]
  have hinner_tsum : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∫⁻ v in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
            (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ))) =
        ∑' k : ℕ, ENNReal.ofReal (Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k *
          (u ^ ((k : ℝ) - 1 / 2) * (1 - u))) *
          ENNReal.ofReal (1 / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) := fun u hu ↦ by
    rw [setLIntegral_congr_fun measurableSet_Ioo (hterm_eq u hu),
      lintegral_tsum fun k ↦ (by fun_prop : Measurable _).aemeasurable]
    congr 1; funext k
    have hnn_pref : 0 ≤ Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k *
        (u ^ ((k : ℝ) - 1 / 2) * (1 - u)) :=
      mul_nonneg (mul_nonneg (hchoose_nn k) (pow_nonneg (sq_nonneg x) k))
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (by linarith [hu.2]))
    simp_rw [ENNReal.ofReal_mul hnn_pref]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow_mul_one_sub k]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_tsum,
    lintegral_tsum fun k ↦ (by fun_prop : Measurable _).aemeasurable, ← ENNReal.tsum_mul_left]
  have hsum_f3 : Summable fun k : ℕ ↦ f3Coeff k * (x ^ 2) ^ k := by
    have h1 := summable_f3Coeff_mul_pow (x := 1) (by norm_num)
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (le_of_lt (f3Coeff_pos k))
      (pow_nonneg (sq_nonneg x) k)) (fun k ↦ ?_) (by simpa using h1)
    have hx2 : (x ^ 2) ^ k ≤ 1 := pow_le_one₀ (sq_nonneg x) (sq_le_one_of_abs_le_one hx)
    calc
      f3Coeff k * (x ^ 2) ^ k ≤ f3Coeff k * 1 :=
        mul_le_mul_of_nonneg_left hx2 (le_of_lt (f3Coeff_pos k))
      _ = f3Coeff k := mul_one _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (le_of_lt (f3Coeff_pos k))
    (pow_nonneg (sq_nonneg x) k)) hsum_f3]
  congr 1; funext k
  have hnn_u : 0 ≤ Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k :=
    mul_nonneg (hchoose_nn k) (pow_nonneg (sq_nonneg x) k)
  have hsplit_u : ∀ u : ℝ,
      ENNReal.ofReal (Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k *
          (u ^ ((k : ℝ) - 1 / 2) * (1 - u))) *
        ENNReal.ofReal (1 / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) =
      (ENNReal.ofReal (Ring.choose ((5 / 2 : ℝ) + (k : ℝ) - 1) k * (x ^ 2) ^ k) *
        ENNReal.ofReal (1 / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2)))) *
        ENNReal.ofReal (u ^ ((k : ℝ) - 1 / 2) * (1 - u)) := fun u ↦ by
    rw [ENNReal.ofReal_mul hnn_u]; ring
  simp_rw [hsplit_u]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow_mul_one_sub k]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← binomial_coeff_mul_beta_sq_eq_f3Coeff k]
  ring

/-- **BOV14 Lemma 2.1 for `m = 3`** (`\cite{BOV14}`, `main.tex:383-387`):
If `v₁, v₂` are unit vectors in `EuclideanSpace ℝ ι` and `R` has 3 i.i.d. standard Gaussian rows,
then `𝔼_R [roundedUnitVec R v₁ · roundedUnitVec R v₂] = f_3(⟪v₁, v₂⟫)`. -/
theorem bov14_expected_dot_eq_f3 {ι : Type*} [Fintype ι]
    {v₁ v₂ : EuclideanSpace ℝ ι} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ∫ R, (∑ r : Fin 3, roundedUnitVec R v₁ r * roundedUnitVec R v₂ r)
        ∂gaussianMatrixMeasure ι = f3 ⟪v₁, v₂⟫ := by
  let x : ℝ := ⟪v₁, v₂⟫
  have hx : |x| ≤ 1 := by
    have hcs := abs_real_inner_le_norm v₁ v₂
    rw [hv₁, hv₂, mul_one] at hcs
    exact hcs
  let μ₃ : Measure (Fin 3 → ℝ × ℝ) := Measure.pi fun _ : Fin 3 ↦ correlatedGaussian x
  have : IsProbabilityMeasure μ₃ := by dsimp only [μ₃]; infer_instance
  -- Step 1: Push forward gaussianMatrixMeasure to μ₃ via R ↦ fun r ↦ (⟪v₁, R r⟫, ⟪v₂, R r⟫)
  let pairDot : (Fin 3 → ℝ × ℝ) → ℝ := fun p ↦
    let n₁ := √(∑ r : Fin 3, (p r).1 ^ 2)
    let n₂ := √(∑ r : Fin 3, (p r).2 ^ 2)
    ∑ r : Fin 3, (if n₁ = 0 then (![1, 0, 0] : Fin 3 → ℝ) r else (p r).1 / n₁) *
      (if n₂ = 0 then (![1, 0, 0] : Fin 3 → ℝ) r else (p r).2 / n₂)
  have hmap_law :
      (gaussianMatrixMeasure ι).map (fun R (r : Fin 3) ↦ (⟪v₁, R r⟫, ⟪v₂, R r⟫)) = μ₃ := by
    unfold gaussianMatrixMeasure
    have hmeas : ∀ _ : Fin 3, AEMeasurable
        (fun y : EuclideanSpace ℝ ι ↦ (⟪v₁, y⟫, ⟪v₂, y⟫)) (stdGaussian (EuclideanSpace ℝ ι)) :=
      fun _ ↦ ((continuous_const.inner continuous_id).prodMk
        (continuous_const.inner continuous_id)).measurable.aemeasurable
    have : ∀ _ : Fin 3, SigmaFinite
        ((stdGaussian (EuclideanSpace ℝ ι)).map fun y ↦ (⟪v₁, y⟫, ⟪v₂, y⟫)) := fun _ ↦ by
      rw [stdGaussian_map_inner_prod_eq_correlatedGaussian hv₁ hv₂]; infer_instance
    rw [Measure.pi_map_pi hmeas]
    simp_rw [stdGaussian_map_inner_prod_eq_correlatedGaussian hv₁ hv₂]
    rfl
  have hmeas_pairDot : Measurable pairDot := by
    unfold pairDot
    have hn1 : Measurable fun p : Fin 3 → ℝ × ℝ ↦ √(∑ r : Fin 3, (p r).1 ^ 2) :=
      (Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_fst.comp (measurable_pi_apply r)).pow_const 2).sqrt
    have hn2 : Measurable fun p : Fin 3 → ℝ × ℝ ↦ √(∑ r : Fin 3, (p r).2 ^ 2) :=
      (Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_snd.comp (measurable_pi_apply r)).pow_const 2).sqrt
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    refine (Measurable.ite (measurableSet_eq_fun hn1 measurable_const) measurable_const
      ((measurable_fst.comp (measurable_pi_apply r)).div hn1)).mul ?_
    exact Measurable.ite (measurableSet_eq_fun hn2 measurable_const) measurable_const
      ((measurable_snd.comp (measurable_pi_apply r)).div hn2)
  have hpush : ∫ R, (∑ r : Fin 3, roundedUnitVec R v₁ r * roundedUnitVec R v₂ r)
      ∂gaussianMatrixMeasure ι = ∫ p, pairDot p ∂μ₃ := by
    rw [← hmap_law, integral_map (by fun_prop) hmeas_pairDot.aestronglyMeasurable]
    congr 1; funext R
    unfold roundedUnitVec pairDot
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only; split_ifs <;> rfl
  rw [hpush]
  -- Step 2: Almost everywhere under μ₃, both ∑ (p r).1² > 0 and ∑ (p r).2² > 0
  have hae_pos_coord : ∀ (proj : ℝ × ℝ → ℝ), Measurable proj →
      (correlatedGaussian x).map proj = gaussianReal 0 1 →
      ∀ᵐ p ∂μ₃, 0 < ∑ r : Fin 3, proj (p r) ^ 2 := fun proj hmp hproj_law ↦ by
    have hzero : μ₃ { p | proj (p 0) = 0 } = 0 := by
      have hproj : μ₃.map (fun p : Fin 3 → ℝ × ℝ ↦ proj (p 0)) = gaussianReal 0 1 := by
        have h1 : μ₃.map (fun p : Fin 3 → ℝ × ℝ ↦ p 0) = correlatedGaussian x :=
          MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ correlatedGaussian x) 0 |>.map_eq
        change μ₃.map (proj ∘ fun p : Fin 3 → ℝ × ℝ ↦ p 0) = gaussianReal 0 1
        rw [← Measure.map_map hmp (measurable_pi_apply 0), h1, hproj_law]
      have hEq : { p : Fin 3 → ℝ × ℝ | proj (p 0) = 0 } =
          (fun p : Fin 3 → ℝ × ℝ ↦ proj (p 0)) ⁻¹' {0} := rfl
      have hm : Measurable fun p : Fin 3 → ℝ × ℝ ↦ proj (p 0) := hmp.comp (measurable_pi_apply 0)
      rw [hEq, ← Measure.map_apply hm (measurableSet_singleton 0), hproj]
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hzero
    simp only [Set.mem_ofPred_eq, not_lt] at hp ⊢
    have hle : proj (p 0) ^ 2 ≤ 0 :=
      le_trans (Finset.single_le_sum (fun r _ ↦ sq_nonneg (proj (p r)))
        (Finset.mem_univ (0 : Fin 3))) hp
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hae_pos1 : ∀ᵐ p ∂μ₃, 0 < ∑ r : Fin 3, (p r).1 ^ 2 :=
    hae_pos_coord Prod.fst measurable_fst (correlatedGaussian_map_fst x)
  have hae_pos2 : ∀ᵐ p ∂μ₃, 0 < ∑ r : Fin 3, (p r).2 ^ 2 :=
    hae_pos_coord Prod.snd measurable_snd (correlatedGaussian_map_snd hx)
  -- Step 3: Schwinger kernel on μ₃ × ν where ν = (volume.restrict (Ioi 0))²
  let ν1 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure (ℝ × ℝ) := ν1.prod ν1
  have hst_ae : ∀ᵐ st ∂ν, 0 < st.1 ∧ 0 < st.2 := by
    have hset : MeasurableSet { st : ℝ × ℝ | 0 < st.1 ∧ 0 < st.2 } :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    dsimp only [ν]
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ⟨hs, ht⟩
  let K : (Fin 3 → ℝ × ℝ) → ℝ × ℝ → ℝ := fun p st ↦
    (∑ r : Fin 3, (p r).1 * (p r).2) * (st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ))) *
      Real.exp (-(∑ r : Fin 3, (p r).1 ^ 2) * st.1 - (∑ r : Fin 3, (p r).2 ^ 2) * st.2)
  have hpairDot_eq : ∀ᵐ p ∂μ₃, pairDot p = (1 / Real.pi) * ∫ st, K p st ∂ν := by
    filter_upwards [hae_pos1, hae_pos2] with p hp1 hp2
    have hn1 : √(∑ r : Fin 3, (p r).1 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp1)
    have hn2 : √(∑ r : Fin 3, (p r).2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp2)
    have hK_split : ∀ st : ℝ × ℝ, K p st =
        (∑ r : Fin 3, (p r).1 * (p r).2) *
          ((st.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-(∑ r : Fin 3, (p r).1 ^ 2) * st.1)) *
           (st.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(∑ r : Fin 3, (p r).2 ^ 2) * st.2))) := fun st ↦ by
      dsimp only [K]
      rw [show -(∑ r : Fin 3, (p r).1 ^ 2) * st.1 - (∑ r : Fin 3, (p r).2 ^ 2) * st.2 =
          -(∑ r : Fin 3, (p r).1 ^ 2) * st.1 + -(∑ r : Fin 3, (p r).2 ^ 2) * st.2 by ring,
        Real.exp_add]
      ring
    simp_rw [hK_split]
    dsimp only [ν]
    rw [integral_const_mul,
      integral_prod_mul (f := fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-(∑ r, (p r).1 ^ 2) * s))
        (g := fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(∑ r, (p r).2 ^ 2) * t)),
      integral_Ioi_rpow_neg_half_exp, integral_Ioi_rpow_neg_half_exp]
    unfold pairDot
    simp only [hn1, hn2, ↓reduceIte]
    rw [Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_div (le_of_lt Real.pi_pos)]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsum_div :
        ∑ r : Fin 3, (p r).1 / √(∑ r : Fin 3, (p r).1 ^ 2) *
          ((p r).2 / √(∑ r : Fin 3, (p r).2 ^ 2)) =
        (∑ r : Fin 3, (p r).1 * (p r).2) /
          (√(∑ r : Fin 3, (p r).1 ^ 2) * √(∑ r : Fin 3, (p r).2 ^ 2)) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_div]
    field_simp [hpi, hn1, hn2]
    rw [Real.sq_sqrt (le_of_lt Real.pi_pos)]
  -- Step 4: Joint integrability of uncurry K on μ₃ × ν via Tonelli + Cauchy-Schwarz
  have hK_int : Integrable (Function.uncurry K) (μ₃.prod ν) := by
    have hmeas_K : Measurable (Function.uncurry K) := by
      unfold Function.uncurry K; fun_prop
    refine ⟨hmeas_K.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hmeas_K.eNorm.aemeasurable]
    have hle : ∫⁻ p, ∫⁻ st, ‖Function.uncurry K (p, st)‖ₑ ∂ν ∂μ₃ ≤
        ∫⁻ _p, ENNReal.ofReal Real.pi ∂μ₃ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_pos1, hae_pos2] with p hp1 hp2
      let a : ℝ := ∑ r : Fin 3, (p r).1 ^ 2
      let b : ℝ := ∑ r : Fin 3, (p r).2 ^ 2
      have hcongr : (fun st : ℝ × ℝ ↦ ‖Function.uncurry K (p, st)‖ₑ) =ᵐ[ν]
          fun st : ℝ × ℝ ↦
            ENNReal.ofReal |∑ r : Fin 3, (p r).1 * (p r).2| *
              (ENNReal.ofReal (st.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-a * st.1)) *
               ENNReal.ofReal (st.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-b * st.2))) := by
        filter_upwards [hst_ae] with ⟨s, t⟩ ⟨hs, ht⟩
        dsimp only [Function.uncurry, K, a, b] at hs ht ⊢
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_pos (Real.rpow_pos_of_pos ht _),
          abs_of_pos (Real.exp_pos _),
          show -(∑ r : Fin 3, (p r).1 ^ 2) * s - (∑ r : Fin 3, (p r).2 ^ 2) * t =
            -(∑ r : Fin 3, (p r).1 ^ 2) * s + -(∑ r : Fin 3, (p r).2 ^ 2) * t by ring,
          Real.exp_add]
        have hre : |∑ r : Fin 3, (p r).1 * (p r).2| * (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
            (Real.exp (-(∑ r : Fin 3, (p r).1 ^ 2) * s) *
              Real.exp (-(∑ r : Fin 3, (p r).2 ^ 2) * t)) =
            |∑ r : Fin 3, (p r).1 * (p r).2| *
              ((s ^ (-(1 / 2 : ℝ)) * Real.exp (-(∑ r : Fin 3, (p r).1 ^ 2) * s)) *
               (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(∑ r : Fin 3, (p r).2 ^ 2) * t))) := by ring
        rw [hre, ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _)
            (le_of_lt (Real.exp_pos _)))]
      rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop)]
      dsimp only [ν]
      have hmf : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * Real.exp (-a * s)))
          ν1 := (by fun_prop : Measurable _).aemeasurable
      have hmg : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t)))
          ν1 := (by fun_prop : Measurable _).aemeasurable
      rw [lintegral_prod_mul hmf hmg,
        lintegral_Ioi_rpow_neg_half_exp hp1, lintegral_Ioi_rpow_neg_half_exp hp2,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcs : |∑ r : Fin 3, (p r).1 * (p r).2| ≤ √a * √b := by
        have hsq : (∑ r : Fin 3, (p r).1 * (p r).2) ^ 2 ≤ a * b :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (le_of_lt hp1)]
        exact Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_div (le_of_lt Real.pi_pos)]
      have hsqpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
      have hsqa : √a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp1)
      have hsqb : √b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp2)
      calc
        |∑ r : Fin 3, (p r).1 * (p r).2| * (√Real.pi / √a * (√Real.pi / √b))
          ≤ (√a * √b) * (√Real.pi / √a * (√Real.pi / √b)) :=
            mul_le_mul_of_nonneg_right hcs (by positivity)
        _ = √Real.pi * √Real.pi := by field_simp [hsqa, hsqb]
        _ = Real.pi := hsqpi
    calc
      ∫⁻ p, ∫⁻ st, ‖Function.uncurry K (p, st)‖ₑ ∂ν ∂μ₃
        ≤ ∫⁻ _p, ENNReal.ofReal Real.pi ∂μ₃ := hle
      _ = ENNReal.ofReal Real.pi := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  rw [integral_congr_ae hpairDot_eq, integral_const_mul, integral_integral_swap hK_int]
  -- Step 5: Compute inner μ₃-integral of K p (s, t) for s > 0, t > 0
  have hinner_μ : ∀ᵐ st ∂ν,
      ∫ p, K p st ∂μ₃ =
        3 * x * (st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * st.1) * (1 + 2 * st.2) - 4 * st.1 * st.2 * x ^ 2) ^ (-(5 / 2 : ℝ))) := by
    filter_upwards [hst_ae] with ⟨s, t⟩ ⟨hs, ht⟩
    dsimp only [K]
    have hsplit_sum : ∀ p : Fin 3 → ℝ × ℝ,
        (∑ r : Fin 3, (p r).1 * (p r).2) * (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(∑ r : Fin 3, (p r).1 ^ 2) * s - (∑ r : Fin 3, (p r).2 ^ 2) * t) =
        (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
          ∑ r₀ : Fin 3, ∏ r : Fin 3,
            (if r = r₀ then (p r).1 * (p r).2 else 1) *
              Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2) := fun p ↦ by
      have hexp : Real.exp (-(∑ r : Fin 3, (p r).1 ^ 2) * s - (∑ r : Fin 3, (p r).2 ^ 2) * t) =
          ∏ r : Fin 3, Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2) := by
        rw [← Real.exp_sum]; congr 1
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      rw [hexp, Finset.mul_sum]
      calc
        (∑ r : Fin 3, (p r).1 * (p r).2) * (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
            ∏ r : Fin 3, Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2)
          = ∑ r₀ : Fin 3, (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
              (((p r₀).1 * (p r₀).2) *
                ∏ r : Fin 3, Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r₀ _ ↦ by ring
        _ = ∑ r₀ : Fin 3, (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
              ∏ r : Fin 3, (if r = r₀ then (p r).1 * (p r).2 else 1) *
                Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2) := by
            refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
            congr 1; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ r₀]; simp
    simp_rw [hsplit_sum]
    rw [integral_const_mul]
    have hint_r : ∀ r₀ : Fin 3, Integrable (fun p : Fin 3 → ℝ × ℝ ↦
        ∏ r : Fin 3, (if r = r₀ then (p r).1 * (p r).2 else 1) *
          Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2)) μ₃ := fun r₀ ↦ by
      have hbd0 : ∀ q : ℝ × ℝ, |Real.exp (-s * q.1 ^ 2 - t * q.2 ^ 2)| ≤ 1 := fun q ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      refine Integrable.of_bound (by fun_prop) (2 * √(s * t))⁻¹
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      have hprod_le : ∏ r : Fin 3,
          |(if r = r₀ then (p r).1 * (p r).2 else 1) *
            Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2)| ≤
          ∏ r : Fin 3, if r = r₀ then (2 * √(s * t))⁻¹ else 1 := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
        split_ifs
        · exact abs_mul_exp_neg_le hs ht (p r).1 (p r).2
        · simpa using hbd0 (p r)
      simpa [Finset.prod_ite_eq'] using hprod_le
    rw [MeasureTheory.integral_finsetSum _ fun r₀ _ ↦ hint_r r₀]
    have heval : ∀ r₀ : Fin 3,
        ∫ p, (∏ r : Fin 3, (if r = r₀ then (p r).1 * (p r).2 else 1) *
            Real.exp (-s * (p r).1 ^ 2 - t * (p r).2 ^ 2)) ∂μ₃ =
          x * ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(5 / 2 : ℝ)) := fun r₀ ↦ by
      dsimp only [μ₃]
      rw [integral_fintype_prod_eq_prod (f := fun (r : Fin 3) (q : ℝ × ℝ) ↦
        (if r = r₀ then q.1 * q.2 else 1) * Real.exp (-s * q.1 ^ 2 - t * q.2 ^ 2))]
      have hterm : ∀ r : Fin 3,
          ∫ q : ℝ × ℝ, (if r = r₀ then q.1 * q.2 else 1) *
              Real.exp (-s * q.1 ^ 2 - t * q.2 ^ 2) ∂correlatedGaussian x =
            if r = r₀ then x * ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(3 / 2 : ℝ))
            else ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(1 / 2 : ℝ)) := fun r ↦ by
        split_ifs
        · exact integral_correlatedGaussian_mul_exp hx hs ht
        · simpa using integral_correlatedGaussian_exp hx hs ht
      simp_rw [hterm]
      have hD : 0 < (1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2 := schwinger_denom_pos hx hs ht
      have hp : ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(3 / 2 : ℝ)) *
          ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(1 / 2 : ℝ)) =
          ((1 + 2 * s) * (1 + 2 * t) - 4 * s * t * x ^ 2) ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add hD, ← Real.rpow_add hD]; congr 1; norm_num
      fin_cases r₀ <;>
        (simp only [Fin.prod_univ_three, Fin.isValue]; norm_num; linear_combination x * hp)
    simp_rw [heval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Step 6: Finish using the change of variables + binomial Tonelli theorem!
  rw [integral_congr_ae hinner_μ, integral_const_mul]
  have hnonneg_st : 0 ≤ᵐ[ν] fun st : ℝ × ℝ ↦
      st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
        ((1 + 2 * st.1) * (1 + 2 * st.2) - 4 * st.1 * st.2 * x ^ 2) ^ (-(5 / 2 : ℝ)) := by
    filter_upwards [hst_ae] with ⟨s, t⟩ ⟨hs, ht⟩
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _)
      (Real.rpow_nonneg (le_of_lt ht) _))
      (Real.rpow_nonneg (le_of_lt (schwinger_denom_pos hx hs ht)) _)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_st (by fun_prop)]
  dsimp only [ν]
  rw [lintegral_prod _ (by fun_prop : Measurable _).aemeasurable,
    lintegral_Ioi_schwinger_eq_Ioo x hx]
  let I : ℝ≥0∞ := ENNReal.ofReal (1 / 2) *
    ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) * v ^ (-(1 / 2 : ℝ)) * (1 - v) *
        (1 / (1 - u * v * x ^ 2) ^ (5 / 2 : ℝ)))
  have hmul : ENNReal.ofReal (3 / Real.pi) * I =
      ENNReal.ofReal (∑' k : ℕ, f3Coeff k * (x ^ 2) ^ k) := by
    dsimp only [I]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (3 / Real.pi) * (1 / 2) = 3 / (2 * Real.pi) by ring,
      lintegral_Ioo_schwinger_eq_tsum x hx]
  have hIoo_val : I.toReal = (Real.pi / 3) * (∑' k : ℕ, f3Coeff k * (x ^ 2) ^ k) := by
    have htoReal := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (tsum_nonneg fun k ↦
        mul_nonneg (le_of_lt (f3Coeff_pos k)) (pow_nonneg (sq_nonneg x) k))] at htoReal
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi] at htoReal ⊢
    linarith
  change (1 / Real.pi) * ((3 * x) * I.toReal) = f3 x
  rw [hIoo_val, f3_eq_tsum]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hmul_x : x * ∑' k : ℕ, f3Coeff k * (x ^ 2) ^ k =
      ∑' k : ℕ, f3Coeff k * x ^ (2 * k + 1) := by
    rw [← tsum_mul_left]; congr 1; funext k; rw [pow_add, pow_mul, pow_one]; ring
  rw [← hmul_x]
  field_simp [hpi]

end BOV14Proof

/-! ### Analytic cubic bounds on `f_3` and the `0.595` / `0.606` approximation inequalities -/

section AnalyticBounds

/-- Upper bound on `f_3(x)` for `x ∈ [-1, 0]` by truncating the all-nonpositive tail at `k ≥ 2`. -/
theorem f3_le_cubic_nonpos {x : ℝ} (hx1 : -1 ≤ x) (hx0 : x ≤ 0) :
    f3 x ≤ (8 / 3 * x + 4 / 15 * x ^ 3) / (31416 / 10000) := by
  have hx : |x| ≤ 1 := abs_le.mpr ⟨hx1, by linarith⟩
  rw [f3_eq_tsum]
  have hsum := summable_f3Coeff_mul_pow hx
  have hterm_nonpos : ∀ k : ℕ, f3Coeff k * x ^ (2 * k + 1) ≤ 0 := fun k ↦ by
    have hpow : x ^ (2 * k + 1) ≤ 0 := by
      rw [pow_add, pow_mul, pow_one]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg x) k) hx0
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (f3Coeff_pos k)) hpow
  have hle_partial : ∑' k : ℕ, f3Coeff k * x ^ (2 * k + 1) ≤
      ∑ k ∈ Finset.range 2, f3Coeff k * x ^ (2 * k + 1) := by
    have hneg := hsum.neg.sum_le_tsum (Finset.range 2) fun k _ ↦ by linarith [hterm_nonpos k]
    rw [tsum_neg, Finset.sum_neg_distrib] at hneg
    linarith
  have hpart : ∑ k ∈ Finset.range 2, f3Coeff k * x ^ (2 * k + 1) =
      (8 / 3 * x + 4 / 15 * x ^ 3) / Real.pi := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      f3Coeff_zero, f3Coeff_one]
    ring
  have hnum_nonpos : 8 / 3 * x + 4 / 15 * x ^ 3 ≤ 0 := by
    have hx3 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
    linarith
  have hpi_lt : Real.pi < 31416 / 10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have hdiv : (8 / 3 * x + 4 / 15 * x ^ 3) / Real.pi ≤
      (8 / 3 * x + 4 / 15 * x ^ 3) / (31416 / 10000) := by
    have hinv : (31416 / 10000 : ℝ)⁻¹ ≤ Real.pi⁻¹ := inv_anti₀ Real.pi_pos (le_of_lt hpi_lt)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left hinv hnum_nonpos
  linarith

/-- Upper bound on `f_3(x)` for `x ∈ [0, 1/3]` by bounding the `k ≥ 1` tail with a geometric series
of ratio `1/9`. -/
theorem f3_le_cubic_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    f3 x ≤ (8 / 3 * x + 3 / 10 * x ^ 3) / (31415 / 10000) := by
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [f3_eq_tsum]
  have hsum := summable_f3Coeff_mul_pow hx
  rw [hsum.tsum_eq_zero_add]
  have htail_le : ∑' k : ℕ, f3Coeff (k + 1) * x ^ (2 * (k + 1) + 1) ≤
      f3Coeff 1 * x ^ 3 * (9 / 8) := by
    have hgeom : Summable fun k : ℕ ↦ (f3Coeff 1 * x ^ 3) * (1 / 9 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm : ∀ k : ℕ, f3Coeff (k + 1) * x ^ (2 * (k + 1) + 1) ≤
        (f3Coeff 1 * x ^ 3) * (1 / 9 : ℝ) ^ k := fun k ↦ by
      have hc : f3Coeff (k + 1) ≤ f3Coeff 1 := f3Coeff_le_one (by omega)
      have hx2 : x ^ 2 ≤ 1 / 9 := by nlinarith
      have hpow : x ^ (2 * (k + 1) + 1) = x ^ 3 * (x ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow]
      calc
        f3Coeff (k + 1) * (x ^ 3 * (x ^ 2) ^ k)
          ≤ f3Coeff 1 * (x ^ 3 * (1 / 9 : ℝ) ^ k) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hx2 k)
              (pow_nonneg hx0 3)) (by positivity) (le_of_lt (f3Coeff_pos 1))
        _ = (f3Coeff 1 * x ^ 3) * (1 / 9 : ℝ) ^ k := by ring
    have hle := Summable.tsum_le_tsum hterm ((summable_nat_add_iff 1).mpr hsum) hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    have : (1 - (1 / 9 : ℝ))⁻¹ = 9 / 8 := by norm_num
    rwa [this] at hle
  have hpi_gt : 31415 / 10000 < Real.pi := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d4
  have hsimp : f3Coeff 0 * x ^ (2 * 0 + 1) + f3Coeff 1 * x ^ 3 * (9 / 8) =
      (8 / 3 * x + 3 / 10 * x ^ 3) / Real.pi := by
    rw [f3Coeff_zero, f3Coeff_one]; ring
  have hdiv : (8 / 3 * x + 3 / 10 * x ^ 3) / Real.pi ≤
      (8 / 3 * x + 3 / 10 * x ^ 3) / (31415 / 10000) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hpi_gt)
  linarith

private theorem cube_le_tangent {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ 0) :
    x ^ 3 ≤ 3 * a ^ 2 * x + 2 * a ^ 3 := by
  have h1 : 0 ≤ (x + a) ^ 2 * (-x + 2 * a) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith [show (x + a) ^ 2 * (-x + 2 * a) = -x ^ 3 + 3 * a ^ 2 * x + 2 * a ^ 3 by ring]

/-- **Pointwise `0.595` approximation bound** (`main.tex:413-428`):
With convex combination weight `p = 0.674` and matching LP factor `c_m = (3/2) * (4/5) = 6/5`,
every `x ∈ [-1, 1/3]` satisfies
`p * (1 - f_3(x))/4 + (1 - p) * (1/4 + (6/5) max(0, -(1 + 3x)/4)) ≥ 0.595 * (1 - 3x)/4`. -/
theorem approx_ratio_pointwise_595 {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1 / 3) :
    (595 / 1000 : ℝ) * ((1 - 3 * x) / 4) ≤
      (674 / 1000 : ℝ) * ((1 - f3 x) / 4) +
        (326 / 1000 : ℝ) * (1 / 4 + (6 / 5 : ℝ) * max 0 (-(1 + 3 * x) / 4)) := by
  by_cases hx0 : x ≤ 0
  · have hf := f3_le_cubic_nonpos hx1 hx0
    by_cases hthird : x ≤ -1 / 3
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ -(1 + 3 * x) / 4)]
      have hcub := cube_le_tangent (a := (12 / 25 : ℝ)) (by norm_num) hx0
      linarith
    · push Not at hthird
      rw [max_eq_left (by linarith : -(1 + 3 * x) / 4 ≤ 0)]
      have hcub := cube_le_tangent (a := (1 / 3 : ℝ)) (by norm_num) hx0
      linarith
  · push Not at hx0
    have hf := f3_le_cubic_nonneg (le_of_lt hx0) hx2
    rw [max_eq_left (by linarith : -(1 + 3 * x) / 4 ≤ 0)]
    have hx3 : x ^ 3 ≤ x / 9 := by nlinarith [sq_nonneg x]
    linarith

/-- **Pointwise `0.606` approximation bound for bipartite graphs** (`main.tex:430-432`):
With convex combination weight `p = 0.744` and bipartite matching factor `c_m = 3/2`,
every `x ∈ [-1, 1/3]` satisfies
`p * (1 - f_3(x))/4 + (1 - p) * (1/4 + (3/2) max(0, -(1 + 3x)/4)) ≥ 0.606 * (1 - 3x)/4`. -/
theorem approx_ratio_pointwise_606 {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1 / 3) :
    (606 / 1000 : ℝ) * ((1 - 3 * x) / 4) ≤
      (744 / 1000 : ℝ) * ((1 - f3 x) / 4) +
        (256 / 1000 : ℝ) * (1 / 4 + (3 / 2 : ℝ) * max 0 (-(1 + 3 * x) / 4)) := by
  by_cases hx0 : x ≤ 0
  · have hf := f3_le_cubic_nonpos hx1 hx0
    by_cases hthird : x ≤ -1 / 3
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ -(1 + 3 * x) / 4)]
      have hcub := cube_le_tangent (a := (43 / 100 : ℝ)) (by norm_num) hx0
      linarith
    · push Not at hthird
      rw [max_eq_left (by linarith : -(1 + 3 * x) / 4 ≤ 0)]
      have hcub := cube_le_tangent (a := (1 / 3 : ℝ)) (by norm_num) hx0
      linarith
  · push Not at hx0
    have hf := f3_le_cubic_nonneg (le_of_lt hx0) hx2
    rw [max_eq_left (by linarith : -(1 + 3 * x) / 4 ≤ 0)]
    have hx3 : x ^ 3 ≤ x / 9 := by nlinarith [sq_nonneg x]
    linarith

end AnalyticBounds

end Papers.arxiv_2401_03616
