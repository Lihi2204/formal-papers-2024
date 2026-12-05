module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2408_16108.LagariasOdlyzko
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Ball Counting, Ball Volume Decay, and Rejection Sampling Transfer

This module formalizes the geometric counting and probabilistic transfer ingredients from
Sections 2 and 4 of Joux and Węgrzycki (`arXiv:2408.16108`):

* Disjoint unit-cube packing bounding the number of integer vectors in `Ball_d(R)` by
  `Vol(Ball_d(R + √d))` (`main.tex:1100-1103, 1139-1140`).
* Explicit factorial-based decay of the `d`-dimensional Euclidean unit ball volume
  `π^{d/2} / Γ(d/2 + 1) = 2^{-Ω(d log d)}` (`main.tex:477-480`).
* Exact rejection-sampling transfer from uniform samples in `{1, …, R}ⁿ` to exact uniform
  residues in `(ZMod p)ⁿ` up to additive tail error `n p / R` (`main.tex:825-843`).

## Main definitions

* `Papers.arxiv_2408_16108.intBallFinset`: the finite set `{y : Fin d → ℤ | ‖y‖₂ < R}`.
* `Papers.arxiv_2408_16108.unitBallVol`: the `d`-dimensional unit Euclidean ball volume
  `√π ^ d / Γ(d / 2 + 1)`.
* `Papers.arxiv_2408_16108.modProb`: exact uniform probability on `Fin n → ZMod p`.

## Main results

* `Papers.arxiv_2408_16108.card_intBallFinset_le_volume_ball`:
  `#{y ∈ ℤ^d | ‖y‖ < R} ≤ (R + √d)^d · unitBallVol d`.
* `Papers.arxiv_2408_16108.unitBallVol_le_factorial_bound` and
  `Papers.arxiv_2408_16108.two_pow_mul_unitBallVol_decay`: explicit `2^{-Ω(d log d)}` decay.
* `Papers.arxiv_2408_16108.unifProb_le_modProb_add_tail`: rejection-sampling transfer
  `unifProb n R (Q ∘ mod p) ≤ modProb n p Q + n p / R`.
-/

public section

namespace Papers.arxiv_2408_16108

open Cslib.Algorithms.LatticeReduction MeasureTheory

/-! ### Integer lattice points in a Euclidean ball -/

/-- The finite set of integer vectors `y : Fin d → ℤ` with Euclidean norm `< R`. -/
noncomputable def intBallFinset (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) := by
  classical
  let M : ℤ := ⌈max R 0⌉
  exact (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-M) M).filter
    fun y ↦ ‖intToEuclidean y‖ < R

/-- Membership characterization for `intBallFinset`. -/
theorem mem_intBallFinset_iff {d : ℕ} {R : ℝ} {y : Fin d → ℤ} :
    y ∈ intBallFinset d R ↔ ‖intToEuclidean y‖ < R := by
  classical
  unfold intBallFinset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hnorm i
  have hi : |(y i : ℝ)| ≤ ‖intToEuclidean y‖ := by
    have hsq : (y i : ℝ) ^ 2 ≤ ‖intToEuclidean y‖ ^ 2 := by
      rw [norm_sq_intToEuclidean, dotProduct]
      have hterm : ∀ k : Fin d, 0 ≤ y k * y k := fun k ↦ mul_self_nonneg (y k)
      have hle := Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ i)
      have hcast : ((y i * y i : ℤ) : ℝ) ≤ ((∑ k : Fin d, y k * y k : ℤ) : ℝ) := by
        exact_mod_cast hle
      simpa [sq] using hcast
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
  have hlt : |(y i : ℝ)| < max R 0 := (hi.trans_lt hnorm).trans_le (le_max_left R 0)
  have hle_ceil : |(y i : ℝ)| ≤ (⌈max R 0⌉ : ℝ) := hlt.le.trans (Int.le_ceil _)
  have habs : |y i| ≤ ⌈max R 0⌉ := by
    have hcast : ((|y i| : ℤ) : ℝ) ≤ (⌈max R 0⌉ : ℝ) := by simpa using hle_ceil
    exact Int.cast_le (R := ℝ).mp hcast
  exact abs_le.mp habs

/-- The volume of the `d`-dimensional Euclidean unit ball, `√π^d / Γ(d / 2 + 1)`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- `unitBallVol d` is nonnegative. -/
theorem unitBallVol_nonneg (d : ℕ) : 0 ≤ unitBallVol d := by
  unfold unitBallVol
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- The half-open unit cube `∏ᵢ [yᵢ - 1/2, yᵢ + 1/2)` centered at `y ∈ ℤ^d` in `ℝ^d`. -/
private noncomputable def unitCube {d : ℕ} (y : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (WithLp.ofLp (p := 2)) ⁻¹'
    (Set.univ.pi fun i : Fin d ↦ Set.Ico ((y i : ℝ) - 1 / 2) ((y i : ℝ) + 1 / 2))

private theorem unitCube_measurableSet {d : ℕ} (y : Fin d → ℤ) :
    MeasurableSet (unitCube y) := by
  have heq : unitCube y =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) ⁻¹'
        Set.Ico ((y i : ℝ) - 1 / 2) ((y i : ℝ) + 1 / 2) := by
    ext x
    simp [unitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    ((EuclideanSpace.proj i).continuous.measurable) measurableSet_Ico

private theorem volume_unitCube {d : ℕ} (y : Fin d → ℤ) :
    volume (unitCube y) = 1 := by
  have hpres := PiLp.volume_preserving_toLp (Fin d)
  rw [← hpres.measure_preimage (unitCube_measurableSet y).nullMeasurableSet]
  have hpre : (WithLp.toLp 2) ⁻¹' unitCube y =
      Set.univ.pi fun i : Fin d ↦ Set.Ico ((y i : ℝ) - 1 / 2) ((y i : ℝ) + 1 / 2) := rfl
  rw [hpre, MeasureTheory.volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Real.volume_Ico]
  ring_nf
  simp

private theorem pairwiseDisjoint_unitCube {d : ℕ} (s : Set (Fin d → ℤ)) :
    s.PairwiseDisjoint unitCube := by
  intro y₁ _ y₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have ⟨i, hi⟩ : ∃ i : Fin d, y₁ i ≠ y₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have h1 := hx₁ i trivial
  have h2 := hx₂ i trivial
  have hdiff : |(y₁ i : ℝ) - (y₂ i : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdiffZ : |y₁ i - y₂ i| < 1 := by
    have : ((|y₁ i - y₂ i| : ℤ) : ℝ) < (1 : ℤ) := by simpa using hdiff
    exact Int.cast_lt (R := ℝ).mp this
  have hbounds := abs_lt.mp hdiffZ
  exact hi (by omega)

private theorem unitCube_subset_ball {d : ℕ} {R : ℝ} {y : Fin d → ℤ}
    (hy : y ∈ intBallFinset d R) :
    unitCube y ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + Real.sqrt (d : ℝ)) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hy_norm : ‖intToEuclidean y‖ < R := mem_intBallFinset_iff.mp hy
  have hdiff_sq : ‖x - intToEuclidean y‖ ^ 2 ≤ (d : ℝ) / 4 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hterm : ∀ i : Fin d, ‖(x - intToEuclidean y) i‖ ^ 2 ≤ 1 / 4 := by
      intro i
      have hi := hx i trivial
      have habs : |x.ofLp i - (y i : ℝ)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
      have hcoord : (x - intToEuclidean y) i = x.ofLp i - (y i : ℝ) := by
        simp [intToEuclidean_eq_ratToEuclidean]
      rw [hcoord, Real.norm_eq_abs]
      nlinarith [abs_nonneg (x.ofLp i - (y i : ℝ))]
    calc
      ∑ i : Fin d, ‖(x - intToEuclidean y) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hdiff : ‖x - intToEuclidean y‖ ≤ Real.sqrt (d : ℝ) := by
    have hle : ‖x - intToEuclidean y‖ ^ 2 ≤ (d : ℝ) := by linarith
    exact Real.le_sqrt_of_sq_le hle
  have htri := norm_add_le (x - intToEuclidean y) (intToEuclidean y)
  rw [sub_add_cancel] at htri
  linarith

/-- Disjoint unit-cube packing bound (`main.tex:1100-1103, 1139-1140`): the number of integer
vectors `y ∈ ℤ^d` with `‖y‖₂ < R` (`R ≥ 0`) is at most
`Vol(Ball_d(R + √d)) = (R + √d)^d · unitBallVol d`. -/
theorem card_intBallFinset_le_volume_ball (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((intBallFinset d R).card : ℝ) ≤ (R + Real.sqrt (d : ℝ)) ^ d * unitBallVol d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hcard : (intBallFinset 0 R).card ≤ 1 := by
      have hsub : intBallFinset 0 R ⊆ Finset.univ := Finset.subset_univ _
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcast : ((intBallFinset 0 R).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hvol0 : unitBallVol 0 = 1 := by simp [unitBallVol]
    simpa [hvol0] using hcast
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hr_nonneg : 0 ≤ R + Real.sqrt (d : ℝ) := by positivity
  have hsub : (⋃ y ∈ intBallFinset d R, unitCube y) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + Real.sqrt (d : ℝ)) := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    rcases hx with ⟨y, hy, hx⟩
    exact unitCube_subset_ball hy hx
  have hmeas_union :
      volume (⋃ y ∈ intBallFinset d R, unitCube y) = ((intBallFinset d R).card : ENNReal) := by
    rw [measure_biUnion_finset (pairwiseDisjoint_unitCube _) (fun y _ ↦ unitCube_measurableSet y)]
    simp [volume_unitCube]
  have hle_enn :
      ((intBallFinset d R).card : ENNReal) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + Real.sqrt (d : ℝ))) :=
    hmeas_union ▸ measure_mono hsub
  rw [EuclideanSpace.volume_ball, Fintype.card_fin] at hle_enn
  have hrhs_eq :
      ENNReal.ofReal (R + Real.sqrt (d : ℝ)) ^ d * ENNReal.ofReal (unitBallVol d) =
        ENNReal.ofReal ((R + Real.sqrt (d : ℝ)) ^ d * unitBallVol d) := by
    rw [← ENNReal.ofReal_pow hr_nonneg, ← ENNReal.ofReal_mul (pow_nonneg hr_nonneg d)]
  change ((intBallFinset d R).card : ENNReal) ≤
    ENNReal.ofReal (R + Real.sqrt (d : ℝ)) ^ d * ENNReal.ofReal (unitBallVol d) at hle_enn
  rw [hrhs_eq] at hle_enn
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr_nonneg d) (unitBallVol_nonneg d))] at htoReal
  exact htoReal

/-! ### Elementary decay bound on `unitBallVol d` (`main.tex:477-480`) -/

private theorem two_pow_mul_factorial_le_doubleFactorial (k : ℕ) :
    2 ^ k * k.factorial ≤ (2 * k + 1).doubleFactorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (2 * (k + 1) + 1).doubleFactorial =
        (2 * k + 3) * (2 * k + 1).doubleFactorial := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [this, Nat.doubleFactorial_add_two]
    rw [hstep, pow_succ, Nat.factorial_succ]
    calc
      2 ^ k * 2 * ((k + 1) * k.factorial) = (2 * k + 2) * (2 ^ k * k.factorial) := by ring
      _ ≤ (2 * k + 3) * (2 * k + 1).doubleFactorial :=
        Nat.mul_le_mul (by omega) ih

/-- Factorial upper bound on the `d`-dimensional unit ball volume:
`unitBallVol d ≤ 2 · π^{⌊d/2⌋} / ⌊d/2⌋!` for every `d : ℕ`. -/
theorem unitBallVol_le_factorial_bound (d : ℕ) :
    unitBallVol d ≤ 2 * Real.pi ^ (d / 2) / ((d / 2).factorial : ℝ) := by
  unfold unitBallVol
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hdiv : (k + k) / 2 = k := by omega
    have harg : ((k + k : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 := by push_cast; ring
    have hpow : Real.sqrt Real.pi ^ (k + k) = Real.pi ^ k := by
      rw [← two_mul, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    rw [hdiv, harg, hpow, Real.Gamma_nat_eq_factorial, mul_div_assoc]
    have hnn : 0 ≤ Real.pi ^ k / (k.factorial : ℝ) := by positivity
    linarith
  · subst hk
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have harg : ((2 * k + 1 : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 + 1 / 2 := by push_cast; ring
    have hpow : Real.sqrt Real.pi ^ (2 * k + 1) = Real.pi ^ k * Real.sqrt Real.pi := by
      rw [pow_succ, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    rw [hdiv, harg, hpow, Real.Gamma_nat_add_one_add_half]
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hdf : ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ (((2 * k + 1).doubleFactorial : ℕ) : ℝ) := by
      exact_mod_cast two_pow_mul_factorial_le_doubleFactorial k
    have hgam_ge : Real.sqrt Real.pi / 2 * (k.factorial : ℝ) ≤
        (((2 * k + 1).doubleFactorial : ℕ) : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (k + 1) := by
      have h1 : (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi ≤
          (((2 * k + 1).doubleFactorial : ℕ) : ℝ) * Real.sqrt Real.pi := by
        have hdf' : (2 : ℝ) ^ k * (k.factorial : ℝ) ≤ (((2 * k + 1).doubleFactorial : ℕ) : ℝ) := by
          simpa using hdf
        exact mul_le_mul_of_nonneg_right hdf' hsqrt_pos.le
      rw [pow_succ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hgam_pos : 0 < Real.sqrt Real.pi / 2 * (k.factorial : ℝ) := by positivity
    calc
      Real.pi ^ k * Real.sqrt Real.pi /
          ((((2 * k + 1).doubleFactorial : ℕ) : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (k + 1))
        ≤ Real.pi ^ k * Real.sqrt Real.pi / (Real.sqrt Real.pi / 2 * (k.factorial : ℝ)) := by
          gcongr
      _ = 2 * Real.pi ^ k / (k.factorial : ℝ) := by
          field_simp [hsqrt_pos.ne']

/-- Exponential-over-power upper bound on `unitBallVol d` for `d ≥ 2`:
`unitBallVol d ≤ 2 · (e · π / ⌊d / 2⌋)^{⌊d / 2⌋}`. -/
theorem unitBallVol_le_exp_div_pow {d : ℕ} (hd : 2 ≤ d) :
    unitBallVol d ≤ 2 * (Real.exp 1 * Real.pi / ((d / 2 : ℕ) : ℝ)) ^ (d / 2) := by
  let k : ℕ := d / 2
  have hk : 1 ≤ k := by omega
  have hfac : ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hinv : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    have hexp_pow : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_pow] at hfac
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac' := (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).mp hfac
    linarith
  calc
    unitBallVol d ≤ 2 * Real.pi ^ k / (k.factorial : ℝ) := unitBallVol_le_factorial_bound d
    _ = 2 * Real.pi ^ k * (1 / (k.factorial : ℝ)) := by ring
    _ ≤ 2 * Real.pi ^ k * (Real.exp 1 / (k : ℝ)) ^ k := by gcongr
    _ = 2 * (Real.exp 1 * Real.pi / (k : ℝ)) ^ k := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- Explicit `2^{-Ω(d log d)}` decay bound: for every `d ≥ 100000`,
`4 · 2^d · unitBallVol d ≤ 2 ^ (-(d : ℝ) * Real.logb 2 (d : ℝ) / 6)`. -/
theorem four_mul_two_pow_mul_unitBallVol_decay {d : ℕ} (hd : 100000 ≤ d) :
    4 * (2 : ℝ) ^ d * unitBallVol d ≤
      (2 : ℝ) ^ (-((d : ℝ) * Real.logb 2 (d : ℝ) / 6)) := by
  let k : ℕ := d / 2
  have hk_ge : 50000 ≤ k := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hd_le : d ≤ 2 * k + 1 := by omega
  have h2d : (2 : ℝ) ^ d ≤ 2 * (4 : ℝ) ^ k := by
    calc
      (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) hd_le
      _ = 2 * ((2 : ℝ) ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
      _ = 2 * (4 : ℝ) ^ k := by norm_num
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hbase : 4 * Real.exp 1 * Real.pi / (k : ℝ) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) / 2 := by
    have hk_third : (d : ℝ) / 3 ≤ (k : ℝ) := by
      have h3 : d ≤ 3 * k := by omega
      have h3' : (d : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h3
      linarith
    have hnum : 4 * Real.exp 1 * Real.pi ≤ 48 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
    have h1 : 4 * Real.exp 1 * Real.pi / (k : ℝ) ≤ 144 / (d : ℝ) := by
      calc
        4 * Real.exp 1 * Real.pi / (k : ℝ) ≤ 48 / ((d : ℝ) / 3) := by gcongr
        _ = 144 / (d : ℝ) := by ring
    have hsqrt_le : 288 ≤ Real.sqrt (d : ℝ) := by
      have hsq : (288 : ℝ) ^ 2 ≤ (d : ℝ) := by
        have hd' : (100000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact Real.le_sqrt_of_sq_le hsq
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have h2 : 144 / (d : ℝ) ≤ (1 / Real.sqrt (d : ℝ)) / 2 := by
      have hd_eq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
        (Real.mul_self_sqrt hd_pos.le).symm
      rw [div_div, le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
      nlinarith [hd_eq]
    have h3 : 1 / Real.sqrt (d : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hd_pos.le, one_div]
    linarith
  have hpow_le : (4 * Real.exp 1 * Real.pi / (k : ℝ)) ^ k ≤
      ((d : ℝ) ^ (-(1 / 2 : ℝ)) / 2) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase k
  have h16_le : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h4k : 4 ≤ k := by omega
    calc
      (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h4k
  have hrpow_step : ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ k ≤ (d : ℝ) ^ (-((d : ℝ) / 6)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le hd_one
    have h3 : (d : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : d ≤ 3 * k)
    linarith
  have hlog_eq : (d : ℝ) ^ (-((d : ℝ) / 6)) =
      (2 : ℝ) ^ (-((d : ℝ) * Real.logb 2 (d : ℝ) / 6)) := by
    have hd_eq : (d : ℝ) = (2 : ℝ) ^ Real.logb 2 (d : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hd_pos).symm
    conv_lhs => arg 1; rw [hd_eq]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc
    4 * (2 : ℝ) ^ d * unitBallVol d
      ≤ 4 * (2 * (4 : ℝ) ^ k) * (2 * (Real.exp 1 * Real.pi / (k : ℝ)) ^ k) := by
        gcongr
        · exact unitBallVol_nonneg d
        · exact unitBallVol_le_exp_div_pow (d := d) (by omega)
    _ = 16 * (4 * Real.exp 1 * Real.pi / (k : ℝ)) ^ k := by
        have : (4 : ℝ) ^ k * (Real.exp 1 * Real.pi / (k : ℝ)) ^ k =
            (4 * Real.exp 1 * Real.pi / (k : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring
        linarith
    _ ≤ 16 * ((d : ℝ) ^ (-(1 / 2 : ℝ)) / 2) ^ k := by gcongr
    _ = (16 / (2 : ℝ) ^ k) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by rw [div_pow]; ring
    _ ≤ 1 * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
        have hle1 : (16 : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h16_le
        gcongr
    _ = ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := one_mul _
    _ ≤ (d : ℝ) ^ (-((d : ℝ) / 6)) := hrpow_step
    _ = (2 : ℝ) ^ (-((d : ℝ) * Real.logb 2 (d : ℝ) / 6)) := hlog_eq

/-! ### Rejection sampling and modular probability transfer (`main.tex:825-843`) -/

/-- Exact uniform probability of an event `Q` on `Fin n → ZMod p`. -/
noncomputable def modProb (n p : ℕ) (Q : (Fin n → ZMod p) → Prop) : ℝ := by
  classical
  exact if hp : 0 < p then
    let _ : NeZero p := ⟨hp.ne'⟩
    ((Finset.univ.filter Q).card : ℝ) / (p : ℝ) ^ n
  else 0

/-- Rewrite `modProb` with any decidability instance on `Q` for `p > 0`. -/
theorem modProb_eq_card_div {n p : ℕ} (hp : 0 < p) [NeZero p] (Q : (Fin n → ZMod p) → Prop)
    [DecidablePred Q] :
    modProb n p Q = ((Finset.univ.filter Q).card : ℝ) / (p : ℝ) ^ n := by
  unfold modProb
  simp only [hp, ↓reduceDIte]
  congr 2
  congr 1
  ext r
  simp

/-- Monotonicity of `modProb`. -/
theorem modProb_mono {n p : ℕ} {P Q : (Fin n → ZMod p) → Prop} (h : ∀ r, P r → Q r) :
    modProb n p P ≤ modProb n p Q := by
  classical
  by_cases hp : 0 < p
  · have _ : NeZero p := ⟨hp.ne'⟩
    rw [modProb_eq_card_div hp, modProb_eq_card_div hp]
    gcongr with r
    exact h r
  · unfold modProb; simp only [hp, ↓reduceDIte, le_refl]

/-- Pairwise union bound for `modProb`. -/
theorem modProb_or_le {n p : ℕ} (P Q : (Fin n → ZMod p) → Prop) :
    modProb n p (fun r ↦ P r ∨ Q r) ≤ modProb n p P + modProb n p Q := by
  classical
  by_cases hp : 0 < p
  · have _ : NeZero p := ⟨hp.ne'⟩
    rw [modProb_eq_card_div hp, modProb_eq_card_div hp, modProb_eq_card_div hp, ← add_div]
    gcongr
    have hsub :
        (Finset.univ.filter fun r : Fin n → ZMod p ↦ P r ∨ Q r) ⊆
          (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
      exact hr
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  · unfold modProb; simp [hp]

/-- Finite union bound for `modProb`. -/
theorem modProb_exists_le {ι : Type*} (s : Finset ι) {n p : ℕ}
    (Q : ι → (Fin n → ZMod p) → Prop) :
    modProb n p (fun r ↦ ∃ i ∈ s, Q i r) ≤ ∑ i ∈ s, modProb n p (Q i) := by
  classical
  by_cases hp : 0 < p
  · have _ : NeZero p := ⟨hp.ne'⟩
    rw [modProb_eq_card_div hp]
    simp_rw [modProb_eq_card_div hp]
    rw [← Finset.sum_div]
    gcongr
    have hsub :
        (Finset.univ.filter fun r : Fin n → ZMod p ↦ ∃ i ∈ s, Q i r) ⊆
          s.biUnion fun i ↦ Finset.univ.filter (Q i) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hr ⊢
      exact hr
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  · unfold modProb; simp [hp]

/-- The probability that coordinate `0` vanishes in `(ZMod p)ⁿ` is `1 / p` (`main.tex:840-842`). -/
theorem modProb_zero_coord {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    modProb n p (fun r ↦ r ⟨0, hn⟩ = 0) = 1 / (p : ℝ) := by
  classical
  have _ : NeZero p := ⟨hp.ne'⟩
  rw [modProb_eq_card_div hp]
  have hcard : (Finset.univ.filter fun r : Fin n → ZMod p ↦ r ⟨0, hn⟩ = 0).card = p ^ (n - 1) := by
    let e : {r : Fin n → ZMod p // r ⟨0, hn⟩ = 0} ≃
        ({i : Fin n // i ≠ ⟨0, hn⟩} → ZMod p) :=
      { toFun := fun r i ↦ r.1 i.1
        invFun := fun f ↦ ⟨fun i ↦ if hi : i = ⟨0, hn⟩ then 0 else f ⟨i, hi⟩, by simp⟩
        left_inv := fun ⟨r, hr⟩ ↦ by
          apply Subtype.ext
          ext i
          by_cases hi : i = ⟨0, hn⟩
          · subst hi; simp [hr]
          · simp [hi]
        right_inv := fun f ↦ by
          ext ⟨i, hi⟩; simp [hi] }
    have h1 : (Finset.univ.filter fun r : Fin n → ZMod p ↦ r ⟨0, hn⟩ = 0).card =
        Fintype.card {r : Fin n → ZMod p // r ⟨0, hn⟩ = 0} :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, ZMod.card,
      Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard, Nat.cast_pow]
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow]
  field_simp [hppos.ne']

/-- Rejection-sampling block predicate (`main.tex:831-832`): every `aᵢ ≤ σ_p = ⌊R / p⌋ · p`. -/
def IsInModBlock (R p : ℕ) {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, a i ≤ (((R / p) * p : ℕ) : ℤ)

/-- Rejection-sampling discard bound (`main.tex:836-840`):
`Pr[∃ i, aᵢ > σ_p] ≤ n · p / R`. -/
theorem unifProb_not_isInModBlock_le {n R p : ℕ} (hR : 0 < R) (hp : 0 < p) :
    unifProb n R (fun a ↦ ¬ IsInModBlock R p a) ≤ (n : ℝ) * (p : ℝ) / (R : ℝ) := by
  classical
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have himp : ∀ a : Fin n → ℤ, ¬ IsInModBlock R p a →
      ∃ i ∈ (Finset.univ : Finset (Fin n)), (((R / p) * p : ℕ) : ℤ) < a i := by
    intro a h
    unfold IsInModBlock at h
    push Not at h
    rcases h with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, hi⟩
  calc
    unifProb n R (fun a ↦ ¬ IsInModBlock R p a)
      ≤ unifProb n R (fun a ↦ ∃ i ∈ (Finset.univ : Finset (Fin n)),
          (((R / p) * p : ℕ) : ℤ) < a i) := unifProb_mono himp
    _ ≤ ∑ i : Fin n, unifProb n R (fun a ↦ (((R / p) * p : ℕ) : ℤ) < a i) :=
        unifProb_exists_le Finset.univ _
    _ ≤ ∑ _i : Fin n, (p : ℝ) / (R : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [unifProb_eq_card_div]
        have hn : 1 ≤ n :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i)
        have hcard_coord :
            (Finset.univ.filter fun u : Fin R ↦ (R / p) * p < u.val + 1).card ≤ p := by
          have hsub : (Finset.univ.filter fun u : Fin R ↦ (R / p) * p < u.val + 1) ⊆
              (Finset.Ico ((R / p) * p) R).attach.image
                fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨u.val, Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩, rfl⟩
          calc
            (Finset.univ.filter fun u : Fin R ↦ (R / p) * p < u.val + 1).card
              ≤ ((Finset.Ico ((R / p) * p) R).attach.image
                  fun k ↦ (⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ : Fin R)).card :=
                Finset.card_le_card hsub
            _ ≤ (Finset.Ico ((R / p) * p) R).card := by
                have h := Finset.card_image_le
                  (s := (Finset.Ico ((R / p) * p) R).attach)
                  (f := fun k ↦ (⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ : Fin R))
                simpa using h
            _ = R - (R / p) * p := Nat.card_Ico _ _
            _ = R % p := by
                have hdm := Nat.div_add_mod R p
                have hmc := Nat.mul_comm (R / p) p
                omega
            _ ≤ p := (Nat.mod_lt R hp).le
        have hcard_total :
            (Finset.univ.filter fun x : Fin n → Fin R ↦
              (((R / p) * p : ℕ) : ℤ) < sampleToVec x i).card ≤ p * R ^ (n - 1) := by
          let f : (Fin n → Fin R) → Fin R × ({j : Fin n // j ≠ i} → Fin R) :=
            fun x ↦ (x i, fun j ↦ x j.1)
          have hinj : Function.Injective f := by
            intro x₁ x₂ h
            ext j
            by_cases hj : j = i
            · subst hj; exact congrArg (fun p ↦ p.1.val) h
            · exact congrArg (fun p ↦ (p.2 ⟨j, hj⟩).val) h
          have hmaps : ∀ x ∈ (Finset.univ.filter fun x : Fin n → Fin R ↦
                (((R / p) * p : ℕ) : ℤ) < sampleToVec x i),
              f x ∈ (Finset.univ.filter fun u : Fin R ↦ (R / p) * p < u.val + 1) ×ˢ
                (Finset.univ : Finset ({j : Fin n // j ≠ i} → Fin R)) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sampleToVec_apply] at hx
            simp only [f, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
              and_true]
            exact_mod_cast hx
          have hle := Finset.card_le_card_of_injOn f hmaps (fun _ _ _ _ h ↦ hinj h)
          rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Fintype.card_fin, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_unique] at hle
          exact hle.trans (Nat.mul_le_mul_right _ hcard_coord)
        have hcast :
            ((Finset.univ.filter fun x : Fin n → Fin R ↦
              (((R / p) * p : ℕ) : ℤ) < sampleToVec x i).card : ℝ) ≤
              (p : ℝ) * (R : ℝ) ^ (n - 1) := by exact_mod_cast hcard_total
        have hpow : (R : ℝ) ^ n = (R : ℝ) * (R : ℝ) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        calc
          ((Finset.univ.filter fun x : Fin n → Fin R ↦
              (((R / p) * p : ℕ) : ℤ) < sampleToVec x i).card : ℝ) / (R : ℝ) ^ n
            ≤ ((p : ℝ) * (R : ℝ) ^ (n - 1)) / (R : ℝ) ^ n := by gcongr
          _ = (p : ℝ) / (R : ℝ) := by rw [hpow]; field_simp [hRpos.ne']
    _ = (n : ℝ) * (p : ℝ) / (R : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- Master rejection-sampling transfer lemma (`main.tex:826-843`): for any event `Q` on
`(ZMod p)ⁿ`, the uniform probability over `a ∈ {1, …, R}ⁿ` that `(aᵢ mod p)ᵢ` satisfies `Q` is
at most `modProb n p Q + n · p / R`. -/
theorem unifProb_le_modProb_add_tail {n R p : ℕ} (hR : 0 < R) (hp : 0 < p)
    (Q : (Fin n → ZMod p) → Prop) :
    unifProb n R (fun a ↦ Q (fun i ↦ (a i : ZMod p))) ≤
      modProb n p Q + (n : ℝ) * (p : ℝ) / (R : ℝ) := by
  classical
  have _ : NeZero p := ⟨hp.ne'⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [unifProb_eq_card_div, modProb_eq_card_div hp]
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, zero_div, add_zero]
    have hcard :
        (Finset.univ.filter fun x : Fin 0 → Fin R ↦ Q (fun i ↦ (sampleToVec x i : ZMod p))).card =
          (Finset.univ.filter Q).card := by
      refine Finset.card_bij (fun _ _ ↦ Fin.elim0) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        convert hx using 1
      · intro _ _ _ _ _; ext i; exact Fin.elim0 i
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨Fin.elim0, ?_, by ext i; exact Fin.elim0 i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        convert hr using 1
    rw [hcard]
  have hsplit :
      unifProb n R (fun a ↦ Q (fun i ↦ (a i : ZMod p))) ≤
        unifProb n R (fun a ↦ IsInModBlock R p a ∧ Q (fun i ↦ (a i : ZMod p))) +
          unifProb n R (fun a ↦ ¬ IsInModBlock R p a) := by
    refine (unifProb_mono fun a ha ↦ ?_).trans (unifProb_or_le _ _)
    by_cases hb : IsInModBlock R p a
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr hb
  have hblock :
      unifProb n R (fun a ↦ IsInModBlock R p a ∧ Q (fun i ↦ (a i : ZMod p))) ≤
        modProb n p Q := by
    let q : ℕ := R / p
    by_cases hq : q = 0
    · rw [unifProb_eq_card_div, modProb_eq_card_div hp]
      have hempty :
          (Finset.univ.filter fun x : Fin n → Fin R ↦
            IsInModBlock R p (sampleToVec x) ∧ Q (fun i ↦ (sampleToVec x i : ZMod p))).card =
            0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ h
        have h0 := h.1 ⟨0, hn⟩
        simp only [sampleToVec_apply, show R / p = 0 from hq, zero_mul, Nat.cast_zero] at h0
        omega
      rw [hempty, Nat.cast_zero, zero_div]
      positivity
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      let goodSet := Finset.univ.filter fun x : Fin n → Fin R ↦
        IsInModBlock R p (sampleToVec x) ∧ Q (fun i ↦ (sampleToVec x i : ZMod p))
      let prodSet := (Finset.univ : Finset (Fin n → Fin q)) ×ˢ (Finset.univ.filter Q)
      have hcard_eq : goodSet.card = prodSet.card := by
        refine Finset.card_bij
          (fun x hx ↦
            (fun i ↦ ⟨(x i).val / p, Nat.div_lt_of_lt_mul (by
              have hmem := (Finset.mem_filter.mp hx).2.1 i
              simp only [sampleToVec_apply] at hmem
              have hle : (x i).val + 1 ≤ q * p := by exact_mod_cast hmem
              have hmc := Nat.mul_comm q p
              omega)⟩,
            fun i ↦ (sampleToVec x i : ZMod p))) ?_ ?_ ?_
        · intro x hx
          simp only [prodSet, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
          exact (Finset.mem_filter.mp hx).2.2
        · intro x₁ _ x₂ _ heq
          have hqeq : ∀ i, (x₁ i).val / p = (x₂ i).val / p := fun i ↦
            congrArg (fun p ↦ (p.1 i).val) heq
          have hreq : ∀ i, (sampleToVec x₁ i : ZMod p) = (sampleToVec x₂ i : ZMod p) := fun i ↦
            congrArg (fun p ↦ p.2 i) heq
          ext i
          have hmod : (x₁ i).val % p = (x₂ i).val % p := by
            have h1 := hreq i
            simp only [sampleToVec_apply, Int.cast_add, Int.cast_natCast, Int.cast_one] at h1
            have h2 : ((x₁ i).val : ZMod p) = ((x₂ i).val : ZMod p) := add_right_cancel h1
            have h3 := congrArg ZMod.val h2
            simpa [ZMod.val_natCast] using h3
          have hd1 := Nat.div_add_mod (x₁ i).val p
          have hd2 := Nat.div_add_mod (x₂ i).val p
          rw [hqeq i, hmod] at hd1
          omega
        · rintro ⟨u, r⟩ hur
          simp only [prodSet, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_filter] at hur
          have hqp_le_R : q * p ≤ R := Nat.div_mul_le_self R p
          let x : Fin n → Fin R := fun i ↦
            ⟨(u i).val * p + (r i - 1).val, by
              have hu : (u i).val + 1 ≤ q := (u i).isLt
              have hr : (r i - 1).val < p := ZMod.val_lt (r i - 1)
              have h1 : (u i).val * p + p ≤ q * p := by
                have := Nat.mul_le_mul_right p hu; simpa [Nat.add_mul] using this
              omega⟩
          have hx_mod : ∀ i, (sampleToVec x i : ZMod p) = r i := by
            intro i
            simp only [sampleToVec_apply, x]
            push_cast
            simp
          refine ⟨x, ?_, ?_⟩
          · simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i ↦ ?_, ?_⟩
            · simp only [sampleToVec_apply, x]
              have hu : (u i).val + 1 ≤ q := (u i).isLt
              have hr : (r i - 1).val < p := ZMod.val_lt (r i - 1)
              have h1 : (u i).val * p + p ≤ q * p := by
                have := Nat.mul_le_mul_right p hu; simpa [Nat.add_mul] using this
              have hle : (u i).val * p + (r i - 1).val + 1 ≤ q * p := by omega
              exact_mod_cast hle
            · convert hur using 1; ext i; exact hx_mod i
          · refine Prod.ext ?_ (funext hx_mod)
            ext i
            simp only [x]
            rw [mul_comm (u i).val p, Nat.mul_add_div hp, Nat.div_eq_of_lt (ZMod.val_lt _),
              add_zero]
      have hqp_le : (q : ℝ) * (p : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self R p
      rw [unifProb_eq_card_div, modProb_eq_card_div hp]
      change (goodSet.card : ℝ) / (R : ℝ) ^ n ≤ ((Finset.univ.filter Q).card : ℝ) / (p : ℝ) ^ n
      rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      have hqp_pos : (0 : ℝ) < (q : ℝ) ^ n * (p : ℝ) ^ n := by positivity
      calc
        ((q : ℝ) ^ n * ((Finset.univ.filter Q).card : ℝ)) / (R : ℝ) ^ n
          ≤ ((q : ℝ) ^ n * ((Finset.univ.filter Q).card : ℝ)) / ((q : ℝ) * (p : ℝ)) ^ n := by
            gcongr
        _ = ((Finset.univ.filter Q).card : ℝ) / (p : ℝ) ^ n := by
            rw [mul_pow]
            have hqn : (q : ℝ) ^ n ≠ 0 := by positivity
            field_simp [hqn]
  linarith [unifProb_not_isInModBlock_le (n := n) hR hp]

end Papers.arxiv_2408_16108
