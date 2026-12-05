module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samson Worku, Pratik Mullick, "Detecting
   self-organising patterns in crowd motion: Effect of optimisation algorithms",
   arXiv:2404.16410, https://arxiv.org/abs/2404.16410. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2404_16410.WavePatterns

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Two-Group Pattern-Matching Objective Functions

This module formalizes the two-group pattern-matching objective functions `C` and `C'`, their
global maximum `C_max = 2`, normalized scores `C / C_max` and `C' / C'_max`, ideal fit
characterizations, geometric invariances, continuity versus discontinuity, pointwise and global
supremum comparisons between sinusoidal and square waveforms, and concrete 2D crossing-flow crowd
witnesses modeling the University of Rennes experiments, under standard Lean axioms.

## Main declarations

- `sineObjective`, `squareObjective`: Two-group pattern-matching objective functions `C` and `C'`
  averaging the sinusoidal wave `f` and square wave `f'` over group 1 and `-f`, `-f'` over
  group 2.
- `maxPatternObjective`, `normalizedSineObjective`, `normalizedSquareObjective`: Global maximum
  `C_max = 2` and normalized pattern-matching scores `C / C_max` and `C' / C'_max`.
- `neg_two_le_sineObjective`, `sineObjective_le_two`, `abs_sineObjective_le_two`,
  `normalizedSineObjective_mem_Icc`, `neg_two_le_squareObjective`, `squareObjective_le_two`,
  `abs_squareObjective_le_two`, `normalizedSquareObjective_mem_Icc`: Global range bounds `[-2, 2]`
  for `C`, `C'` and `[-1, 1]` for normalized scores when both groups are nonempty.
- `sineObjective_eq_two_iff`, `sineObjective_eq_neg_two_iff`, `squareObjective_eq_two_iff`,
  `squareObjective_eq_two_iff_exists_int_Ioo`: Exact ideal fit characterizations showing `C = 2`
  requires every group-1 pedestrian on a sinusoid crest and every group-2 pedestrian on a trough,
  whereas `C' = 2` holds whenever all pedestrians lie strictly inside their respective open
  half-period stripes.
- `sineObjective_lt_two_of_stripe_spread`: Strict suboptimality `C < 2` whenever two pedestrians
  in the same group have distinct normal coordinates separated by less than `|λ|`.
- `sineObjective_rotate2D`, `squareObjective_rotate2D`, `sineObjective_translate_stripeTangent`,
  `squareObjective_translate_stripeTangent`, `sineObjective_periodic_stripeNormal`,
  `squareObjective_periodic_stripeNormal`, `sineObjective_swap_groups`,
  `squareObjective_swap_groups`: Euclidean rotation, tangent translation, normal periodicity, and
  group-exchange symmetries.
- `continuousOn_sineObjective`, `continuous_sineObjective`,
  `not_continuousAt_squareObjective_phase`, `not_continuous_squareObjective_phase`: Joint continuity
  of `C` on `{λ ≠ 0}` contrasted with jump discontinuity of `C'` in the phase `ψ`.
- `sineObjective_le_squareObjective_of_aligned`,
  `sineObjective_lt_squareObjective_of_strict_interior`,
  `exists_pointwise_sine_gt_square_of_misclassified`,
  `exists_strict_supremum_gap_square_vs_sine`: Waveform segregation comparisons and an explicit
  3-pedestrian crowd configuration whose global sinusoidal supremum is at most `9√2 / 8 < 2` while
  its square-wave objective attains `2`.
- `rennesDay1Group1`, `rennesDay1Group2`, `rennesDay2Group1`, `rennesDay2Group2`: Explicit
  non-degenerate 2D crossing-flow configurations for Day 1 (`18 + 18 = 36` pedestrians) and Day 2
  (`19 + 19 = 38` pedestrians) across 3 alternating stripes per group with finite transverse spread,
  achieving `C' = 2` and `C < C'` at bisector-normal orientation `γ = 90°`.

## Source correspondence

Formalizes the pattern-matching objective functions, normalization, ideal fit properties, and
waveform comparisons from Sections 2.1, 2.2 (Equation (3)), 2.3 (Equation (5)), and 3 of Samson
Worku and Pratik Mullick, "Detecting self-organising patterns in crowd motion: Effect of
optimisation algorithms" (`arXiv:2404.16410`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_16410

open Real InnerProductSpace

/-! ## Section 1: Two-Group Objective Functions and Normalized Scores -/

/-- Two-group sinusoidal pattern-matching objective function `C` averaging `sinusoidWave` over
group 1 and `-sinusoidWave` over group 2. -/
noncomputable def sineObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) : ℝ :=
  (∑ i, sinusoidWave γ lam ψ (g₁ i)) / (N₁ : ℝ) +
    (∑ j, -sinusoidWave γ lam ψ (g₂ j)) / (N₂ : ℝ)

/-- Definitional unfolding of `sineObjective`. -/
theorem sineObjective_def {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    sineObjective g₁ g₂ γ lam ψ =
      (∑ i, sinusoidWave γ lam ψ (g₁ i)) / (N₁ : ℝ) +
        (∑ j, -sinusoidWave γ lam ψ (g₂ j)) / (N₂ : ℝ) := rfl

/-- Pointwise evaluation formula for `sineObjective`. -/
@[simp, grind =]
theorem sineObjective_apply {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    sineObjective g₁ g₂ γ lam ψ =
      (∑ i, sinusoidWave γ lam ψ (g₁ i)) / (N₁ : ℝ) +
        (∑ j, -sinusoidWave γ lam ψ (g₂ j)) / (N₂ : ℝ) := rfl

/-- Two-group square-wave pattern-matching objective function `C'` averaging `squareWave` over
group 1 and `-squareWave` over group 2. -/
noncomputable def squareObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) : ℝ :=
  (∑ i, squareWave γ lam ψ (g₁ i)) / (N₁ : ℝ) +
    (∑ j, -squareWave γ lam ψ (g₂ j)) / (N₂ : ℝ)

/-- Definitional unfolding of `squareObjective`. -/
theorem squareObjective_def {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    squareObjective g₁ g₂ γ lam ψ =
      (∑ i, squareWave γ lam ψ (g₁ i)) / (N₁ : ℝ) +
        (∑ j, -squareWave γ lam ψ (g₂ j)) / (N₂ : ℝ) := rfl

/-- Pointwise evaluation formula for `squareObjective`. -/
@[simp, grind =]
theorem squareObjective_apply {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    squareObjective g₁ g₂ γ lam ψ =
      (∑ i, squareWave γ lam ψ (g₁ i)) / (N₁ : ℝ) +
        (∑ j, -squareWave γ lam ψ (g₂ j)) / (N₂ : ℝ) := rfl

/-- Maximum possible value `C_max = 2` of the two-group pattern-matching objective functions. -/
def maxPatternObjective : ℝ := 2

/-- Definitional unfolding of `maxPatternObjective`. -/
theorem maxPatternObjective_def : maxPatternObjective = 2 := rfl

/-- Evaluation of `maxPatternObjective` to `2`. -/
@[simp, grind =]
theorem maxPatternObjective_eq : maxPatternObjective = 2 := rfl

/-- Normalized sinusoidal pattern-matching score `C / C_max`. -/
noncomputable def normalizedSineObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) : ℝ :=
  sineObjective g₁ g₂ γ lam ψ / maxPatternObjective

/-- Definitional unfolding of `normalizedSineObjective`. -/
theorem normalizedSineObjective_def {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    normalizedSineObjective g₁ g₂ γ lam ψ =
      sineObjective g₁ g₂ γ lam ψ / maxPatternObjective := rfl

/-- Pointwise evaluation formula for `normalizedSineObjective`. -/
@[simp, grind =]
theorem normalizedSineObjective_apply {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    normalizedSineObjective g₁ g₂ γ lam ψ = sineObjective g₁ g₂ γ lam ψ / 2 := rfl

/-- Normalized square-wave pattern-matching score `C' / C'_max`. -/
noncomputable def normalizedSquareObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) : ℝ :=
  squareObjective g₁ g₂ γ lam ψ / maxPatternObjective

/-- Definitional unfolding of `normalizedSquareObjective`. -/
theorem normalizedSquareObjective_def {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    normalizedSquareObjective g₁ g₂ γ lam ψ =
      squareObjective g₁ g₂ γ lam ψ / maxPatternObjective := rfl

/-- Pointwise evaluation formula for `normalizedSquareObjective`. -/
@[simp, grind =]
theorem normalizedSquareObjective_apply {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    normalizedSquareObjective g₁ g₂ γ lam ψ = squareObjective g₁ g₂ γ lam ψ / 2 := rfl

/-- Evaluation of `sineObjective` on a one-versus-one pedestrian pair. -/
theorem sineObjective_singleton (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (γ lam ψ : ℝ) :
    sineObjective ![p₁] ![p₂] γ lam ψ =
      sinusoidWave γ lam ψ p₁ - sinusoidWave γ lam ψ p₂ := by
  simp only [sineObjective_apply, Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, div_one]
  ring

/-- Evaluation of `squareObjective` on a one-versus-one pedestrian pair. -/
theorem squareObjective_singleton (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (γ lam ψ : ℝ) :
    squareObjective ![p₁] ![p₂] γ lam ψ =
      squareWave γ lam ψ p₁ - squareWave γ lam ψ p₂ := by
  simp only [squareObjective_apply, Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, div_one]
  ring

/-! ## Section 2: Global Bounds and Ideal Fit Characterizations -/

private theorem avg_mem_Icc_of_mem_Icc {N : ℕ} (f : Fin N → ℝ) (hN : 0 < N)
    (hf : ∀ i, f i ∈ Set.Icc (-1) 1) :
    (∑ i, f i) / (N : ℝ) ∈ Set.Icc (-1) 1 := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_one hpos]
  refine ⟨?_, ?_⟩
  · calc
      -1 * (N : ℝ) = ∑ _i : Fin N, (-1 : ℝ) := by simp
      _ ≤ ∑ i : Fin N, f i := Finset.sum_le_sum fun i _ ↦ (hf i).1
  · calc
      ∑ i : Fin N, f i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hf i).2
      _ = (N : ℝ) := by simp

private theorem avg_eq_one_iff_of_le_one {N : ℕ} (f : Fin N → ℝ) (hN : 0 < N)
    (hf : ∀ i, f i ≤ 1) :
    (∑ i, f i) / (N : ℝ) = 1 ↔ ∀ i, f i = 1 := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_eq_one_iff_eq hpos.ne']
  have hsum : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
  rw [hsum, Finset.sum_eq_sum_iff_of_le fun i _ ↦ hf i]
  simp

private theorem twoGroupAvg_mem_Icc {N₁ N₂ : ℕ} (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hK : ∀ p, K p ∈ Set.Icc (-1) 1) :
    (∑ i, K (g₁ i)) / (N₁ : ℝ) + (∑ j, -K (g₂ j)) / (N₂ : ℝ) ∈ Set.Icc (-2) 2 := by
  have h1 := avg_mem_Icc_of_mem_Icc (fun i ↦ K (g₁ i)) hN₁ fun i ↦ hK (g₁ i)
  have h2 := avg_mem_Icc_of_mem_Icc (fun j ↦ -K (g₂ j)) hN₂ fun j ↦
    ⟨by linarith [(hK (g₂ j)).2], by linarith [(hK (g₂ j)).1]⟩
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

private theorem twoGroupAvg_eq_two_iff {N₁ N₂ : ℕ} (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hK : ∀ p, K p ∈ Set.Icc (-1) 1) :
    (∑ i, K (g₁ i)) / (N₁ : ℝ) + (∑ j, -K (g₂ j)) / (N₂ : ℝ) = 2 ↔
      (∀ i, K (g₁ i) = 1) ∧ (∀ j, K (g₂ j) = -1) := by
  have h1 := (avg_mem_Icc_of_mem_Icc (fun i ↦ K (g₁ i)) hN₁ fun i ↦ hK (g₁ i)).2
  have h2 := (avg_mem_Icc_of_mem_Icc (fun j ↦ -K (g₂ j)) hN₂ fun j ↦
    ⟨by linarith [(hK (g₂ j)).2], by linarith [(hK (g₂ j)).1]⟩).2
  have heq1 := avg_eq_one_iff_of_le_one (fun i ↦ K (g₁ i)) hN₁ fun i ↦ (hK (g₁ i)).2
  have heq2 := avg_eq_one_iff_of_le_one (fun j ↦ -K (g₂ j)) hN₂ fun j ↦
    by linarith [(hK (g₂ j)).1]
  have heq2' : (∑ j, -K (g₂ j)) / (N₂ : ℝ) = 1 ↔ ∀ j, K (g₂ j) = -1 := by
    rw [heq2]
    exact forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← heq1, ← heq2']
  exact ⟨fun hsum ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ by linarith⟩

/-- Range membership `sineObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-2) 2` for nonempty groups. -/
theorem sineObjective_mem_Icc {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    sineObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-2) 2 :=
  twoGroupAvg_mem_Icc (sinusoidWave γ lam ψ) g₁ g₂ hN₁ hN₂ (sinusoidWave_mem_Icc γ lam ψ)

/-- Global lower bound `-2 ≤ sineObjective g₁ g₂ γ lam ψ` for nonempty groups. -/
theorem neg_two_le_sineObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    -2 ≤ sineObjective g₁ g₂ γ lam ψ :=
  (sineObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂).1

/-- Global upper bound `sineObjective g₁ g₂ γ lam ψ ≤ 2` for nonempty groups. -/
theorem sineObjective_le_two {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    sineObjective g₁ g₂ γ lam ψ ≤ 2 :=
  (sineObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂).2

/-- Global absolute-value bound `|sineObjective g₁ g₂ γ lam ψ| ≤ 2` for nonempty groups. -/
theorem abs_sineObjective_le_two {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    |sineObjective g₁ g₂ γ lam ψ| ≤ 2 :=
  abs_le.mpr (sineObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂)

/-- Range membership `normalizedSineObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-1) 1` for nonempty
groups. -/
theorem normalizedSineObjective_mem_Icc {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    normalizedSineObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-1) 1 := by
  have hmem := sineObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂
  rw [normalizedSineObjective_apply, Set.mem_Icc]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Range membership `squareObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-2) 2` for nonempty groups. -/
theorem squareObjective_mem_Icc {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    squareObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-2) 2 :=
  twoGroupAvg_mem_Icc (squareWave γ lam ψ) g₁ g₂ hN₁ hN₂ (squareWave_mem_Icc γ lam ψ)

/-- Global lower bound `-2 ≤ squareObjective g₁ g₂ γ lam ψ` for nonempty groups. -/
theorem neg_two_le_squareObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    -2 ≤ squareObjective g₁ g₂ γ lam ψ :=
  (squareObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂).1

/-- Global upper bound `squareObjective g₁ g₂ γ lam ψ ≤ 2` for nonempty groups. -/
theorem squareObjective_le_two {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    squareObjective g₁ g₂ γ lam ψ ≤ 2 :=
  (squareObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂).2

/-- Global absolute-value bound `|squareObjective g₁ g₂ γ lam ψ| ≤ 2` for nonempty groups. -/
theorem abs_squareObjective_le_two {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    |squareObjective g₁ g₂ γ lam ψ| ≤ 2 :=
  abs_le.mpr (squareObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂)

/-- Range membership `normalizedSquareObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-1) 1` for nonempty
groups. -/
theorem normalizedSquareObjective_mem_Icc {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    normalizedSquareObjective g₁ g₂ γ lam ψ ∈ Set.Icc (-1) 1 := by
  have hmem := squareObjective_mem_Icc g₁ g₂ γ lam ψ hN₁ hN₂
  rw [normalizedSquareObjective_apply, Set.mem_Icc]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Ideal fit characterization for `sineObjective`: `C = 2` if and only if every pedestrian in
group 1 lies on a sinusoid crest (`f = 1`) and every pedestrian in group 2 lies on a sinusoid
trough (`f = -1`). -/
theorem sineObjective_eq_two_iff {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    sineObjective g₁ g₂ γ lam ψ = 2 ↔
      (∀ i, sinusoidWave γ lam ψ (g₁ i) = 1) ∧
        (∀ j, sinusoidWave γ lam ψ (g₂ j) = -1) :=
  twoGroupAvg_eq_two_iff (sinusoidWave γ lam ψ) g₁ g₂ hN₁ hN₂ (sinusoidWave_mem_Icc γ lam ψ)

/-- Anti-ideal characterization for `sineObjective`: `C = -2` if and only if every pedestrian in
group 1 lies on a sinusoid trough (`f = -1`) and every pedestrian in group 2 lies on a sinusoid
crest (`f = 1`). -/
theorem sineObjective_eq_neg_two_iff {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    sineObjective g₁ g₂ γ lam ψ = -2 ↔
      (∀ i, sinusoidWave γ lam ψ (g₁ i) = -1) ∧
        (∀ j, sinusoidWave γ lam ψ (g₂ j) = 1) := by
  have hneg : sineObjective g₁ g₂ γ lam ψ = -2 ↔
      (∑ i, -sinusoidWave γ lam ψ (g₁ i)) / (N₁ : ℝ) +
        (∑ j, -(-sinusoidWave γ lam ψ (g₂ j))) / (N₂ : ℝ) = 2 := by
    simp only [sineObjective_apply, Finset.sum_neg_distrib, neg_div, neg_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hneg, twoGroupAvg_eq_two_iff (fun p ↦ -sinusoidWave γ lam ψ p) g₁ g₂ hN₁ hN₂
    fun p ↦ ⟨by linarith [sinusoidWave_le_one γ lam ψ p],
      by linarith [neg_one_le_sinusoidWave γ lam ψ p]⟩]
  simp only [neg_eq_iff_eq_neg, neg_neg]

/-- Ideal fit characterization for `squareObjective`: `C' = 2` if and only if every pedestrian in
group 1 lies on a positive stripe (`0 < f`) and every pedestrian in group 2 lies on a negative
stripe (`f < 0`). -/
theorem squareObjective_eq_two_iff {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    squareObjective g₁ g₂ γ lam ψ = 2 ↔
      (∀ i, 0 < sinusoidWave γ lam ψ (g₁ i)) ∧
        (∀ j, sinusoidWave γ lam ψ (g₂ j) < 0) := by
  rw [squareObjective_apply,
    twoGroupAvg_eq_two_iff (squareWave γ lam ψ) g₁ g₂ hN₁ hN₂ (squareWave_mem_Icc γ lam ψ)]
  simp only [squareWave_eq_one_iff, squareWave_eq_neg_one_iff]

/-- Spatial open-stripe characterization of `squareObjective = 2` for `0 < lam`: `C' = 2` if and
only if every group-1 pedestrian lies in an open positive stripe and every group-2 pedestrian lies
in an open negative stripe. -/
theorem squareObjective_eq_two_iff_exists_int_Ioo {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hlam : 0 < lam) :
    squareObjective g₁ g₂ γ lam ψ = 2 ↔
      (∀ i, ∃ k : ℤ, rotatedStripeCoord γ (g₁ i) ∈
        Set.Ioo (lam * ((k : ℝ) - ψ / (2 * π)))
          (lam * ((k : ℝ) + 1 / 2 - ψ / (2 * π)))) ∧
      (∀ j, ∃ k : ℤ, rotatedStripeCoord γ (g₂ j) ∈
        Set.Ioo (lam * ((k : ℝ) + 1 / 2 - ψ / (2 * π)))
          (lam * ((k : ℝ) + 1 - ψ / (2 * π)))) := by
  rw [squareObjective_eq_two_iff g₁ g₂ γ lam ψ hN₁ hN₂]
  simp only [← squareWave_eq_one_iff, ← squareWave_eq_neg_one_iff,
    squareWave_eq_one_iff_exists_int_Ioo γ lam ψ hlam,
    squareWave_eq_neg_one_iff_exists_int_Ioo γ lam ψ hlam]

/-- Finite-width stripe spread inside group 1 strictly prevents `sineObjective` from attaining
`2`: if two pedestrians in group 1 have normal coordinates separated by a positive distance
strictly less than `|lam|`, then `sineObjective g₁ g₂ γ lam ψ < 2`. -/
theorem sineObjective_lt_two_of_stripe_spread {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hlam : lam ≠ 0)
    (hspread : ∃ i₁ i₂ : Fin N₁,
      0 < |rotatedStripeCoord γ (g₁ i₁) - rotatedStripeCoord γ (g₁ i₂)| ∧
        |rotatedStripeCoord γ (g₁ i₁) - rotatedStripeCoord γ (g₁ i₂)| < |lam|) :
    sineObjective g₁ g₂ γ lam ψ < 2 := by
  refine lt_of_le_of_ne (sineObjective_le_two g₁ g₂ γ lam ψ hN₁ hN₂) ?_
  intro h2
  obtain ⟨hcrest, _⟩ := (sineObjective_eq_two_iff g₁ g₂ γ lam ψ hN₁ hN₂).mp h2
  obtain ⟨i₁, i₂, hpos, hlt⟩ := hspread
  exact sinusoidWave_ne_one_of_close γ lam ψ hlam hpos hlt ⟨hcrest i₁, hcrest i₂⟩

/-! ## Section 3: Geometric Symmetries, Periodicity, and Continuity vs. Discontinuity -/

/-- Rotational invariance of `sineObjective` under simultaneous rotation of all pedestrian
positions by `θ` and stripe orientation by `θ`. -/
theorem sineObjective_rotate2D {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ θ lam ψ : ℝ) :
    sineObjective (rotate2D θ ∘ g₁) (rotate2D θ ∘ g₂) (γ + θ) lam ψ =
      sineObjective g₁ g₂ γ lam ψ := by
  simp only [sineObjective_apply, Function.comp_apply, sinusoidWave_rotate2D]

/-- Rotational invariance of `squareObjective` under simultaneous rotation of all pedestrian
positions by `θ` and stripe orientation by `θ`. -/
theorem squareObjective_rotate2D {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ θ lam ψ : ℝ) :
    squareObjective (rotate2D θ ∘ g₁) (rotate2D θ ∘ g₂) (γ + θ) lam ψ =
      squareObjective g₁ g₂ γ lam ψ := by
  simp only [squareObjective_apply, Function.comp_apply, squareWave_rotate2D]

/-- Translation invariance of `sineObjective` along the stripe tangent `stripeTangent γ`. -/
theorem sineObjective_translate_stripeTangent {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ t : ℝ) :
    sineObjective (fun i ↦ g₁ i + t • stripeTangent γ)
      (fun j ↦ g₂ j + t • stripeTangent γ) γ lam ψ =
      sineObjective g₁ g₂ γ lam ψ := by
  simp only [sineObjective_apply, sinusoidWave_add_smul_stripeTangent]

/-- Translation invariance of `squareObjective` along the stripe tangent `stripeTangent γ`. -/
theorem squareObjective_translate_stripeTangent {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ t : ℝ) :
    squareObjective (fun i ↦ g₁ i + t • stripeTangent γ)
      (fun j ↦ g₂ j + t • stripeTangent γ) γ lam ψ =
      squareObjective g₁ g₂ γ lam ψ := by
  simp only [squareObjective_apply, squareWave_add_smul_stripeTangent]

/-- Spatial periodicity of `sineObjective` by wavelength `lam` along `stripeNormal γ`. -/
theorem sineObjective_periodic_stripeNormal {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hlam : lam ≠ 0) :
    sineObjective (fun i ↦ g₁ i + lam • stripeNormal γ)
      (fun j ↦ g₂ j + lam • stripeNormal γ) γ lam ψ =
      sineObjective g₁ g₂ γ lam ψ := by
  simp only [sineObjective_apply, sinusoidWave_periodic_stripeNormal γ lam ψ hlam]

/-- Spatial periodicity of `squareObjective` by wavelength `lam` along `stripeNormal γ`. -/
theorem squareObjective_periodic_stripeNormal {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hlam : lam ≠ 0) :
    squareObjective (fun i ↦ g₁ i + lam • stripeNormal γ)
      (fun j ↦ g₂ j + lam • stripeNormal γ) γ lam ψ =
      squareObjective g₁ g₂ γ lam ψ := by
  simp only [squareObjective_apply, squareWave_periodic_stripeNormal γ lam ψ hlam]

/-- Shifting the phase `ψ` by `π` negates `sineObjective`. -/
theorem sineObjective_add_pi_phase {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    sineObjective g₁ g₂ γ lam (ψ + π) = -sineObjective g₁ g₂ γ lam ψ := by
  simp only [sineObjective_apply, sinusoidWave_add_pi_phase, Finset.sum_neg_distrib, neg_div]
  ring

/-- Shifting the phase `ψ` by `π` negates `squareObjective`. -/
theorem squareObjective_add_pi_phase {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    squareObjective g₁ g₂ γ lam (ψ + π) = -squareObjective g₁ g₂ γ lam ψ := by
  simp only [squareObjective_apply, squareWave_add_pi_phase, Finset.sum_neg_distrib, neg_div]
  ring

/-- Swapping the two pedestrian groups in `sineObjective` is equivalent to shifting the phase `ψ`
by `π`. -/
theorem sineObjective_swap_groups {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    sineObjective g₂ g₁ γ lam ψ = sineObjective g₁ g₂ γ lam (ψ + π) := by
  simp only [sineObjective_apply, sinusoidWave_add_pi_phase, neg_neg]
  ring

/-- Swapping the two pedestrian groups negates `sineObjective`. -/
theorem sineObjective_swap_groups_neg {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    sineObjective g₂ g₁ γ lam ψ = -sineObjective g₁ g₂ γ lam ψ := by
  rw [sineObjective_swap_groups, sineObjective_add_pi_phase]

/-- Swapping the two pedestrian groups in `squareObjective` is equivalent to shifting the phase
`ψ` by `π`. -/
theorem squareObjective_swap_groups {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    squareObjective g₂ g₁ γ lam ψ = squareObjective g₁ g₂ γ lam (ψ + π) := by
  simp only [squareObjective_apply, squareWave_add_pi_phase, neg_neg]
  ring

/-- Swapping the two pedestrian groups negates `squareObjective`. -/
theorem squareObjective_swap_groups_neg {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    squareObjective g₂ g₁ γ lam ψ = -squareObjective g₁ g₂ γ lam ψ := by
  rw [squareObjective_swap_groups, squareObjective_add_pi_phase]

private theorem pi_add_eq_fun {α β : Type*} [Add β] (f g : α → β) :
    f + g = fun x ↦ f x + g x := rfl

private theorem continuousOn_fintype_sum {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (t : Set α) (hf : ∀ i, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i, f i x) t := by
  classical
  have h : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      have hadd := (hf a).add ih
      rw [pi_add_eq_fun] at hadd
      simpa only [Finset.sum_insert ha] using hadd
  exact h Finset.univ

private theorem continuous_fintype_sum {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      have hadd := (hf a).add ih
      rw [pi_add_eq_fun] at hadd
      simpa only [Finset.sum_insert ha] using hadd
  exact h Finset.univ

private theorem continuousOn_sinusoidWave_params (x : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ sinusoidWave p.1 p.2.1 p.2.2 x)
      {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} := by
  simp only [sinusoidWave_apply, rotatedStripeCoord_apply]
  refine continuous_sin.comp_continuousOn ?_
  have hnum : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ 2 * π * (x 0 * sin p.1 - x 1 * cos p.1))
      {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
    (continuous_const.mul ((continuous_const.mul (continuous_sin.comp continuous_fst)).sub
      (continuous_const.mul (continuous_cos.comp continuous_fst)))).continuousOn
  have hden : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1) {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
    (continuous_fst.comp continuous_snd).continuousOn
  exact (hnum.div hden fun _ hp ↦ hp).add (continuous_snd.comp continuous_snd).continuousOn

private theorem continuous_sinusoidWave_params (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun p : ℝ × ℝ ↦ sinusoidWave p.1 lam p.2 x) := by
  simp only [sinusoidWave_apply, rotatedStripeCoord_apply]
  exact continuous_sin.comp (((continuous_const.mul
    ((continuous_const.mul (continuous_sin.comp continuous_fst)).sub
      (continuous_const.mul (continuous_cos.comp continuous_fst)))).div_const lam).add
    continuous_snd)

/-- Joint continuity of `sineObjective` in `(γ, lam, ψ)` on the nonzero-wavelength locus
`{p : ℝ × ℝ × ℝ | p.2.1 ≠ 0}`. -/
theorem continuousOn_sineObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ sineObjective g₁ g₂ p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} := by
  rw [show (fun p : ℝ × ℝ × ℝ ↦ sineObjective g₁ g₂ p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ (∑ i, sinusoidWave p.1 p.2.1 p.2.2 (g₁ i)) / (N₁ : ℝ) +
        (∑ j, -sinusoidWave p.1 p.2.1 p.2.2 (g₂ j)) / (N₂ : ℝ) from
    funext fun p ↦ sineObjective_apply g₁ g₂ p.1 p.2.1 p.2.2]
  have h1 : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ (∑ i, sinusoidWave p.1 p.2.1 p.2.2 (g₁ i)) / (N₁ : ℝ))
      {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
    (continuousOn_fintype_sum
      (fun (i : Fin N₁) (p : ℝ × ℝ × ℝ) ↦ sinusoidWave p.1 p.2.1 p.2.2 (g₁ i)) _
      fun i ↦ continuousOn_sinusoidWave_params (g₁ i)).div_const (N₁ : ℝ)
  have h2 : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ (∑ j, -sinusoidWave p.1 p.2.1 p.2.2 (g₂ j)) / (N₂ : ℝ))
      {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
    (continuousOn_fintype_sum
      (fun (j : Fin N₂) (p : ℝ × ℝ × ℝ) ↦ -sinusoidWave p.1 p.2.1 p.2.2 (g₂ j)) _
      fun j ↦ (continuousOn_sinusoidWave_params (g₂ j)).neg).div_const (N₂ : ℝ)
  have hsum := h1.add h2
  rw [pi_add_eq_fun] at hsum
  exact hsum

/-- Joint continuity of `sineObjective` at any `(γ, lam, ψ)` with `lam ≠ 0`. -/
theorem continuousAt_sineObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hlam : lam ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ sineObjective g₁ g₂ p.1 p.2.1 p.2.2) (γ, lam, ψ) := by
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  exact (continuousOn_sineObjective g₁ g₂).continuousAt (hopen.mem_nhds hlam)

/-- Joint continuity of `sineObjective` in orientation and phase `(γ, ψ)` for fixed wavelength
`lam`. -/
theorem continuous_sineObjective {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ sineObjective g₁ g₂ p.1 lam p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ sineObjective g₁ g₂ p.1 lam p.2) =
      fun p : ℝ × ℝ ↦ (∑ i, sinusoidWave p.1 lam p.2 (g₁ i)) / (N₁ : ℝ) +
        (∑ j, -sinusoidWave p.1 lam p.2 (g₂ j)) / (N₂ : ℝ) from
    funext fun p ↦ sineObjective_apply g₁ g₂ p.1 lam p.2]
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (∑ i, sinusoidWave p.1 lam p.2 (g₁ i)) / (N₁ : ℝ)) :=
    (continuous_fintype_sum (fun (i : Fin N₁) (p : ℝ × ℝ) ↦ sinusoidWave p.1 lam p.2 (g₁ i))
      fun i ↦ continuous_sinusoidWave_params lam (g₁ i)).div_const (N₁ : ℝ)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (∑ j, -sinusoidWave p.1 lam p.2 (g₂ j)) / (N₂ : ℝ)) :=
    (continuous_fintype_sum (fun (j : Fin N₂) (p : ℝ × ℝ) ↦ -sinusoidWave p.1 lam p.2 (g₂ j))
      fun j ↦ (continuous_sinusoidWave_params lam (g₂ j)).neg).div_const (N₂ : ℝ)
  have hsum := h1.add h2
  rw [pi_add_eq_fun] at hsum
  exact hsum

private theorem squareObjective_jump_witness_eval (ψ : ℝ) :
    squareObjective ![!₂[0, 0]] ![!₂[1, 0]] (degToRad 90) 2 ψ = 2 * Real.sign (sin ψ) := by
  rw [squareObjective_singleton, squareWave_apply, squareWave_apply, sinusoidWave_apply,
    sinusoidWave_apply, rotatedStripeCoord_bisectorNormal_deg,
    rotatedStripeCoord_bisectorNormal_deg]
  have hcoord : ∀ a b : ℝ, (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := fun _ _ ↦ rfl
  rw [hcoord, hcoord]
  have hp1 : 2 * π * (0 : ℝ) / 2 + ψ = ψ := by ring
  have hp2 : 2 * π * (1 : ℝ) / 2 + ψ = ψ + π := by ring
  rw [hp1, hp2, sin_add_pi, Real.sign_neg]
  ring

/-- The square-wave objective on the one-versus-one configuration `(!₂[0, 0], !₂[1, 0])` at
`γ = 90°` and `λ = 2` equals `0` at `ψ = 0` and jumps to `2` for all `ψ ∈ (0, π)`. -/
theorem squareObjective_phase_jump_at_zero :
    squareObjective ![!₂[0, 0]] ![!₂[1, 0]] (degToRad 90) 2 0 = 0 ∧
      ∀ ψ ∈ Set.Ioo 0 π,
        squareObjective ![!₂[0, 0]] ![!₂[1, 0]] (degToRad 90) 2 ψ = 2 := by
  refine ⟨by rw [squareObjective_jump_witness_eval, sin_zero, Real.sign_zero, mul_zero], ?_⟩
  intro ψ hψ
  rw [squareObjective_jump_witness_eval, Real.sign_of_pos (sin_pos_of_pos_of_lt_pi hψ.1 hψ.2),
    mul_one]

/-- Discontinuity of `squareObjective` with respect to phase `ψ` at `ψ = 0` for the
one-versus-one configuration `(!₂[0, 0], !₂[1, 0])` at `γ = 90°` and `λ = 2`. -/
theorem not_continuousAt_squareObjective_phase :
    ¬ ContinuousAt (fun ψ ↦ squareObjective ![!₂[0, 0]] ![!₂[1, 0]] (degToRad 90) 2 ψ) 0 := by
  intro hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  set ψ := min (δ / 2) (π / 2)
  have hψ_pos : 0 < ψ := lt_min (by positivity) (by positivity)
  have hψ_lt_δ : ψ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hψ_lt_pi : ψ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
  have hdist : dist ψ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hψ_pos]
    exact hψ_lt_δ
  have hval := hball hdist
  rw [squareObjective_phase_jump_at_zero.1,
    squareObjective_phase_jump_at_zero.2 ψ ⟨hψ_pos, hψ_lt_pi⟩,
    Real.dist_eq, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hval
  linarith

/-- Global discontinuity of `fun ψ ↦ squareObjective ![!₂[0, 0]] ![!₂[1, 0]] (degToRad 90) 2 ψ`. -/
theorem not_continuous_squareObjective_phase :
    ¬ Continuous (fun ψ ↦ squareObjective ![!₂[0, 0]] ![!₂[1, 0]] (degToRad 90) 2 ψ) :=
  fun hc ↦ not_continuousAt_squareObjective_phase hc.continuousAt

/-! ## Section 4: Waveform Segregation Comparison and Global Supremum Gap -/

/-- Pointwise dominance `C ≤ C'` whenever all group-1 pedestrians lie on non-negative stripes
(`0 ≤ f`) and all group-2 pedestrians lie on non-positive stripes (`f ≤ 0`). -/
theorem sineObjective_le_squareObjective_of_aligned {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ)
    (h₁ : ∀ i, 0 ≤ sinusoidWave γ lam ψ (g₁ i))
    (h₂ : ∀ j, sinusoidWave γ lam ψ (g₂ j) ≤ 0) :
    sineObjective g₁ g₂ γ lam ψ ≤ squareObjective g₁ g₂ γ lam ψ := by
  rw [sineObjective_apply, squareObjective_apply]
  exact add_le_add
    (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ sinusoidWave_le_squareWave_of_nonneg (h₁ i))
      (Nat.cast_nonneg N₁))
    (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ ↦ neg_sinusoidWave_le_neg_squareWave_of_nonpos (h₂ j))
      (Nat.cast_nonneg N₂))

/-- Strict dominance `C < C'` for nonempty aligned groups whenever at least one pedestrian lies
strictly inside a half-period stripe (`f ∈ (0, 1)` for group 1 or `f ∈ (-1, 0)` for group 2). -/
theorem sineObjective_lt_squareObjective_of_strict_interior {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : ∀ i, 0 ≤ sinusoidWave γ lam ψ (g₁ i))
    (h₂ : ∀ j, sinusoidWave γ lam ψ (g₂ j) ≤ 0)
    (hint : (∃ i, sinusoidWave γ lam ψ (g₁ i) ∈ Set.Ioo 0 1) ∨
      (∃ j, sinusoidWave γ lam ψ (g₂ j) ∈ Set.Ioo (-1) 0)) :
    sineObjective g₁ g₂ γ lam ψ < squareObjective g₁ g₂ γ lam ψ := by
  have hpos₁ : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hpos₂ : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂
  rw [sineObjective_apply, squareObjective_apply]
  rcases hint with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · exact add_lt_add_of_lt_of_le
      (div_lt_div_of_pos_right
        (Finset.sum_lt_sum (fun i _ ↦ sinusoidWave_le_squareWave_of_nonneg (h₁ i))
          ⟨i₀, Finset.mem_univ i₀, sinusoidWave_lt_squareWave_of_Ioo hi₀⟩) hpos₁)
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ ↦ neg_sinusoidWave_le_neg_squareWave_of_nonpos (h₂ j))
        hpos₂.le)
  · exact add_lt_add_of_le_of_lt
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ ↦ sinusoidWave_le_squareWave_of_nonneg (h₁ i)) hpos₁.le)
      (div_lt_div_of_pos_right
        (Finset.sum_lt_sum (fun j _ ↦ neg_sinusoidWave_le_neg_squareWave_of_nonpos (h₂ j))
          ⟨j₀, Finset.mem_univ j₀, neg_sinusoidWave_lt_neg_squareWave_of_Ioo hj₀⟩) hpos₂)

/-- Pointwise reversal witness: when a group-1 pedestrian lies slightly inside the negative
half-period (`sinusoidWave < 0`), `squareObjective` can be strictly smaller than `sineObjective`. -/
theorem exists_pointwise_sine_gt_square_of_misclassified :
    ∃ (N₁ N₂ : ℕ) (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
      (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (γ lam ψ : ℝ),
      0 < N₁ ∧ 0 < N₂ ∧
      (∃ i, sinusoidWave γ lam ψ (g₁ i) < 0) ∧
      squareObjective g₁ g₂ γ lam ψ < sineObjective g₁ g₂ γ lam ψ := by
  refine ⟨1, 1, ![!₂[-1 / 6, 0]], ![!₂[-1 / 2, 0]], degToRad 90, 2, 0,
    one_pos, one_pos, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [sinusoidWave_apply, rotatedStripeCoord_bisectorNormal_deg]
    simp only [Matrix.cons_val_zero]
    have harg : 2 * π * (-1 / 6 : ℝ) / 2 + 0 = -(π / 6) := by ring
    rw [harg, sin_neg, sin_pi_div_six]
    norm_num
  · rw [squareObjective_singleton, sineObjective_singleton, squareWave_apply, squareWave_apply,
      sinusoidWave_apply, sinusoidWave_apply, rotatedStripeCoord_bisectorNormal_deg,
      rotatedStripeCoord_bisectorNormal_deg]
    simp only [Matrix.cons_val_zero]
    have harg1 : 2 * π * (-1 / 6 : ℝ) / 2 + 0 = -(π / 6) := by ring
    have harg2 : 2 * π * (-1 / 2 : ℝ) / 2 + 0 = -(π / 2) := by ring
    rw [harg1, harg2, sin_neg, sin_pi_div_six, sin_neg, sin_pi_div_two]
    rw [Real.sign_of_neg (by norm_num), Real.sign_of_neg (by norm_num)]
    norm_num

/-- Two-pedestrian first group `{(0, 0), (1, 0)}` for the global supremum gap witness. -/
noncomputable def gapWitnessGroup1 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0]]

/-- Definitional unfolding of `gapWitnessGroup1`. -/
theorem gapWitnessGroup1_def : gapWitnessGroup1 = ![!₂[0, 0], !₂[1, 0]] := rfl

/-- Pointwise evaluation of `gapWitnessGroup1`. -/
@[simp, grind =]
theorem gapWitnessGroup1_apply (i : Fin 2) :
    gapWitnessGroup1 i = (![!₂[0, 0], !₂[1, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i := rfl

/-- One-pedestrian second group `{(2, 0)}` for the global supremum gap witness. -/
noncomputable def gapWitnessGroup2 : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[2, 0]]

/-- Definitional unfolding of `gapWitnessGroup2`. -/
theorem gapWitnessGroup2_def : gapWitnessGroup2 = ![!₂[2, 0]] := rfl

/-- Pointwise evaluation of `gapWitnessGroup2`. -/
@[simp, grind =]
theorem gapWitnessGroup2_apply (j : Fin 1) :
    gapWitnessGroup2 j = (![!₂[2, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 2)) j := rfl

private theorem sineObjective_gapWitness_trig_sq_le (u v : ℝ) :
    (sin u * cos v - sin (u + 3 * v)) ^ 2 ≤ 81 / 32 := by
  have h3 : sin (u + 3 * v) = sin u * cos (3 * v) + cos u * sin (3 * v) := sin_add u (3 * v)
  set S := sin u * cos v - sin (u + 3 * v)
  set T := cos u * (cos v - cos (3 * v)) + sin u * sin (3 * v)
  have hS : S = sin u * (cos v - cos (3 * v)) - cos u * sin (3 * v) := by
    dsimp [S]; rw [h3]; ring
  have hpyth : S ^ 2 + T ^ 2 = (cos v - cos (3 * v)) ^ 2 + sin (3 * v) ^ 2 := by
    rw [hS]; dsimp [T]
    linear_combination ((cos v - cos (3 * v)) ^ 2 + sin (3 * v) ^ 2) * sin_sq_add_cos_sq u
  have hexpand : (cos v - cos (3 * v)) ^ 2 + sin (3 * v) ^ 2 =
      81 / 32 - 8 * (cos v ^ 2 - 7 / 16) ^ 2 := by
    have hcos3 : cos (3 * v) = 4 * cos v ^ 3 - 3 * cos v := cos_three_mul v
    have hunit3 : cos (3 * v) ^ 2 + sin (3 * v) ^ 2 = 1 := cos_sq_add_sin_sq (3 * v)
    calc
      (cos v - cos (3 * v)) ^ 2 + sin (3 * v) ^ 2
          = cos v ^ 2 - 2 * cos v * cos (3 * v) + (cos (3 * v) ^ 2 + sin (3 * v) ^ 2) := by ring
      _ = cos v ^ 2 - 2 * cos v * (4 * cos v ^ 3 - 3 * cos v) + 1 := by rw [hunit3, hcos3]
      _ = 81 / 32 - 8 * (cos v ^ 2 - 7 / 16) ^ 2 := by ring
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hrem : 0 ≤ 8 * (cos v ^ 2 - 7 / 16) ^ 2 := by positivity
  linarith

/-- Uniform upper bound `sineObjective ≤ 9√2 / 8` across all parameter tuples `(γ, λ, ψ)` for
the three-pedestrian witness configuration `(gapWitnessGroup1, gapWitnessGroup2)`. -/
theorem sineObjective_gapWitness_le (γ lam ψ : ℝ) :
    sineObjective gapWitnessGroup1 gapWitnessGroup2 γ lam ψ ≤ 9 * Real.sqrt 2 / 8 := by
  rw [sineObjective_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [gapWitnessGroup1_apply, gapWitnessGroup2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat, Nat.cast_one, div_one,
    sinusoidWave_apply, rotatedStripeCoord_apply]
  set v := (2 * π * sin γ / lam) / 2
  set u := ψ + v
  have ha0 : 2 * π * (0 * sin γ - 0 * cos γ) / lam + ψ = u - v := by dsimp [u, v]; ring
  have ha1 : 2 * π * (1 * sin γ - 0 * cos γ) / lam + ψ = u + v := by dsimp [u, v]; ring
  have ha2 : 2 * π * (2 * sin γ - 0 * cos γ) / lam + ψ = u + 3 * v := by dsimp [u, v]; ring
  have htrig : (sin (2 * π * (0 * sin γ - 0 * cos γ) / lam + ψ) +
      sin (2 * π * (1 * sin γ - 0 * cos γ) / lam + ψ)) / 2 +
      -sin (2 * π * (2 * sin γ - 0 * cos γ) / lam + ψ) =
      sin u * cos v - sin (u + 3 * v) := by
    rw [ha0, ha1, ha2, sin_sub u v, sin_add u v]
    ring
  rw [htrig]
  have hsq_bound : (sin u * cos v - sin (u + 3 * v)) ^ 2 ≤ (9 * Real.sqrt 2 / 8) ^ 2 := by
    have h9 : (9 * Real.sqrt 2 / 8) ^ 2 = 81 / 32 := by
      calc
        (9 * Real.sqrt 2 / 8) ^ 2 = 81 * (Real.sqrt 2 ^ 2) / 64 := by ring
        _ = 81 * 2 / 64 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 81 / 32 := by norm_num
    rw [h9]
    exact sineObjective_gapWitness_trig_sq_le u v
  exact le_of_sq_le_sq hsq_bound (by positivity)

/-- Strict inequality `9√2 / 8 < 2`. -/
theorem nine_mul_sqrt_two_div_eight_lt_two : 9 * Real.sqrt 2 / 8 < 2 := by
  have hsqrt : Real.sqrt 2 < 16 / 9 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 16 / 9)]
    norm_num
  linarith

/-- At `(γ, λ, ψ) = (90°, 4, π / 4)`, the square-wave objective on
`(gapWitnessGroup1, gapWitnessGroup2)` attains the ideal maximum `2`. -/
theorem squareObjective_gapWitness_eq_two :
    squareObjective gapWitnessGroup1 gapWitnessGroup2 (degToRad 90) 4 (π / 4) = 2 := by
  rw [squareObjective_eq_two_iff_exists_int_Ioo _ _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 4)]
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨0, ?_⟩
    rw [rotatedStripeCoord_bisectorNormal_deg]
    simp only [gapWitnessGroup1_apply, Int.cast_zero, zero_sub, zero_add]
    fin_cases i
    · change (0 : ℝ) ∈ Set.Ioo _ _
      rw [Set.mem_Ioo]; constructor <;> · field_simp [pi_ne_zero]; norm_num
    · change (1 : ℝ) ∈ Set.Ioo _ _
      rw [Set.mem_Ioo]; constructor <;> · field_simp [pi_ne_zero]; norm_num
  · intro j
    refine ⟨0, ?_⟩
    rw [rotatedStripeCoord_bisectorNormal_deg]
    simp only [gapWitnessGroup2_apply, Int.cast_zero, zero_add]
    fin_cases j
    change (2 : ℝ) ∈ Set.Ioo _ _
    rw [Set.mem_Ioo]; constructor <;> · field_simp [pi_ne_zero]; norm_num

/-- Strict supremum gap between the square-wave and sinusoidal objectives: there exists a finite
planar crowd configuration whose sinusoidal objective is bounded strictly below `2` (by `9√2 / 8`)
for all `(γ, λ, ψ) ∈ ℝ³`, whereas its square-wave objective attains the global maximum `2`. -/
theorem exists_strict_supremum_gap_square_vs_sine :
    ∃ (N₁ N₂ : ℕ) (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
      (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)),
      0 < N₁ ∧ 0 < N₂ ∧
      (∀ γ lam ψ : ℝ, sineObjective g₁ g₂ γ lam ψ ≤ 9 * Real.sqrt 2 / 8) ∧
      9 * Real.sqrt 2 / 8 < 2 ∧
      (∃ γ lam ψ : ℝ, squareObjective g₁ g₂ γ lam ψ = 2) :=
  ⟨2, 1, gapWitnessGroup1, gapWitnessGroup2, by decide, by decide,
    sineObjective_gapWitness_le, nine_mul_sqrt_two_div_eight_lt_two,
    ⟨degToRad 90, 4, π / 4, squareObjective_gapWitness_eq_two⟩⟩

/-! ## Section 5: Rennes Crossing-Flow Experimental Crowd Witnesses -/

/-- Day 1 Rennes crossing-flow configuration for group 1 (`18` pedestrians arranged across `3`
stripes of `6` pedestrians each, with finite transverse spread inside each stripe). -/
noncomputable def rennesDay1Group1 (i : Fin 18) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * (((i : ℕ) / 6 : ℕ) : ℝ) + ((((i : ℕ) % 6 : ℕ) : ℝ) + 1) / 7,
    ((((i : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)]

/-- Definitional unfolding of `rennesDay1Group1`. -/
theorem rennesDay1Group1_def (i : Fin 18) :
    rennesDay1Group1 i =
      !₂[2 * (((i : ℕ) / 6 : ℕ) : ℝ) + ((((i : ℕ) % 6 : ℕ) : ℝ) + 1) / 7,
        ((((i : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

/-- Pointwise evaluation of `rennesDay1Group1`. -/
@[simp, grind =]
theorem rennesDay1Group1_apply (i : Fin 18) :
    rennesDay1Group1 i =
      !₂[2 * (((i : ℕ) / 6 : ℕ) : ℝ) + ((((i : ℕ) % 6 : ℕ) : ℝ) + 1) / 7,
        ((((i : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

/-- Day 1 Rennes crossing-flow configuration for group 2 (`18` pedestrians arranged across `3`
alternating stripes of `6` pedestrians each, with finite transverse spread inside each stripe). -/
noncomputable def rennesDay1Group2 (j : Fin 18) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * (((j : ℕ) / 6 : ℕ) : ℝ) + 1 + ((((j : ℕ) % 6 : ℕ) : ℝ) + 1) / 7,
    ((((j : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)]

/-- Definitional unfolding of `rennesDay1Group2`. -/
theorem rennesDay1Group2_def (j : Fin 18) :
    rennesDay1Group2 j =
      !₂[2 * (((j : ℕ) / 6 : ℕ) : ℝ) + 1 + ((((j : ℕ) % 6 : ℕ) : ℝ) + 1) / 7,
        ((((j : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

/-- Pointwise evaluation of `rennesDay1Group2`. -/
@[simp, grind =]
theorem rennesDay1Group2_apply (j : Fin 18) :
    rennesDay1Group2 j =
      !₂[2 * (((j : ℕ) / 6 : ℕ) : ℝ) + 1 + ((((j : ℕ) % 6 : ℕ) : ℝ) + 1) / 7,
        ((((j : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

private theorem rennesDay1Group1_mem_stripe (i : Fin 18) :
    ∃ k : ℤ, rotatedStripeCoord (degToRad 90) (rennesDay1Group1 i) ∈
      Set.Ioo (2 * ((k : ℝ) - 0 / (2 * π)))
        (2 * ((k : ℝ) + 1 / 2 - 0 / (2 * π))) := by
  refine ⟨((i : ℕ) / 6 : ℕ), ?_⟩
  rw [rotatedStripeCoord_bisectorNormal_deg, rennesDay1Group1_apply]
  change 2 * (((i : ℕ) / 6 : ℕ) : ℝ) + ((((i : ℕ) % 6 : ℕ) : ℝ) + 1) / 7 ∈ _
  have hmod : (((i : ℕ) % 6 : ℕ) : ℝ) < ((6 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (Nat.mod_lt (i : ℕ) (by decide))
  have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  have hnn : (0 : ℝ) ≤ ((i : ℕ) % 6 : ℕ) := Nat.cast_nonneg _
  simp only [Set.mem_Ioo, Int.cast_natCast, zero_div, sub_zero]
  constructor <;> linarith

private theorem rennesDay1Group2_mem_stripe (j : Fin 18) :
    ∃ k : ℤ, rotatedStripeCoord (degToRad 90) (rennesDay1Group2 j) ∈
      Set.Ioo (2 * ((k : ℝ) + 1 / 2 - 0 / (2 * π)))
        (2 * ((k : ℝ) + 1 - 0 / (2 * π))) := by
  refine ⟨((j : ℕ) / 6 : ℕ), ?_⟩
  rw [rotatedStripeCoord_bisectorNormal_deg, rennesDay1Group2_apply]
  change 2 * (((j : ℕ) / 6 : ℕ) : ℝ) + 1 + ((((j : ℕ) % 6 : ℕ) : ℝ) + 1) / 7 ∈ _
  have hmod : (((j : ℕ) % 6 : ℕ) : ℝ) < ((6 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (Nat.mod_lt (j : ℕ) (by decide))
  have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  have hnn : (0 : ℝ) ≤ ((j : ℕ) % 6 : ℕ) := Nat.cast_nonneg _
  simp only [Set.mem_Ioo, Int.cast_natCast, zero_div, sub_zero]
  constructor <;> linarith

/-- All `18` pedestrians in `rennesDay1Group1` and all `18` pedestrians in `rennesDay1Group2` are
pairwise distinct and mutually disjoint (`36` distinct 2D positions). -/
theorem rennesDay1_pairwise_distinct :
    Function.Injective rennesDay1Group1 ∧ Function.Injective rennesDay1Group2 ∧
      ∀ i j : Fin 18, rennesDay1Group1 i ≠ rennesDay1Group2 j := by
  have hcoord : ∀ a b : ℝ, (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have hx := congr_arg (rotatedStripeCoord (degToRad 90)) hab
    rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
      rennesDay1Group1_apply, rennesDay1Group1_apply, hcoord, hcoord] at hx
    have hscale : (14 * ((a : ℕ) / 6) + ((a : ℕ) % 6) + 1 : ℤ) =
        14 * ((b : ℕ) / 6) + ((b : ℕ) % 6) + 1 := by
      exact_mod_cast (by linarith :
        (14 * (((a : ℕ) / 6 : ℕ) : ℝ) + (((a : ℕ) % 6 : ℕ) : ℝ) + 1) =
          14 * (((b : ℕ) / 6 : ℕ) : ℝ) + (((b : ℕ) % 6 : ℕ) : ℝ) + 1)
    ext; omega
  · intro a b hab
    have hx := congr_arg (rotatedStripeCoord (degToRad 90)) hab
    rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
      rennesDay1Group2_apply, rennesDay1Group2_apply, hcoord, hcoord] at hx
    have hscale : (14 * ((a : ℕ) / 6) + ((a : ℕ) % 6) + 1 : ℤ) =
        14 * ((b : ℕ) / 6) + ((b : ℕ) % 6) + 1 := by
      exact_mod_cast (by linarith :
        (14 * (((a : ℕ) / 6 : ℕ) : ℝ) + (((a : ℕ) % 6 : ℕ) : ℝ) + 1) =
          14 * (((b : ℕ) / 6 : ℕ) : ℝ) + (((b : ℕ) % 6 : ℕ) : ℝ) + 1)
    ext; omega
  · intro i j hij
    have hx := congr_arg (rotatedStripeCoord (degToRad 90)) hij
    rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
      rennesDay1Group1_apply, rennesDay1Group2_apply, hcoord, hcoord] at hx
    have hscale : (14 * ((i : ℕ) / 6) + ((i : ℕ) % 6) + 1 : ℤ) =
        14 * ((j : ℕ) / 6) + 7 + ((j : ℕ) % 6) + 1 := by
      exact_mod_cast (by linarith :
        (14 * (((i : ℕ) / 6 : ℕ) : ℝ) + (((i : ℕ) % 6 : ℕ) : ℝ) + 1) =
          14 * (((j : ℕ) / 6 : ℕ) : ℝ) + 7 + (((j : ℕ) % 6 : ℕ) : ℝ) + 1)
    omega

/-- At bisector-normal orientation `γ = 90°`, wavelength `λ = 2`, and phase `ψ = 0`, the Day 1
Rennes crossing-flow configuration attains the ideal square-wave score `C' = 2`. -/
theorem squareObjective_rennesDay1 :
    squareObjective rennesDay1Group1 rennesDay1Group2 (degToRad 90) 2 0 = 2 :=
  (squareObjective_eq_two_iff_exists_int_Ioo rennesDay1Group1 rennesDay1Group2
    (degToRad 90) 2 0 (by decide) (by decide) (by norm_num)).mpr
    ⟨rennesDay1Group1_mem_stripe, rennesDay1Group2_mem_stripe⟩

/-- At bisector-normal orientation `γ = 90°`, wavelength `λ = 2`, and phase `ψ = 0`, the Day 1
Rennes crossing-flow configuration has sinusoidal objective strictly below `2` due to transverse
spread within each stripe. -/
theorem sineObjective_rennesDay1_lt_two :
    sineObjective rennesDay1Group1 rennesDay1Group2 (degToRad 90) 2 0 < 2 := by
  refine sineObjective_lt_two_of_stripe_spread rennesDay1Group1 rennesDay1Group2
    (degToRad 90) 2 0 (by decide) (by decide) (by norm_num) ?_
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
  rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
    rennesDay1Group1_apply, rennesDay1Group1_apply]
  have hcoord : ∀ a b : ℝ, (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := fun _ _ ↦ rfl
  rw [hcoord, hcoord]
  norm_num

/-- Strict superiority `C < C'` of the square-wave objective over the sinusoidal objective on
the Day 1 Rennes crossing-flow configuration at `γ = 90°`, `λ = 2`, `ψ = 0`. -/
theorem sineObjective_rennesDay1_lt_squareObjective :
    sineObjective rennesDay1Group1 rennesDay1Group2 (degToRad 90) 2 0 <
      squareObjective rennesDay1Group1 rennesDay1Group2 (degToRad 90) 2 0 := by
  rw [squareObjective_rennesDay1]
  exact sineObjective_rennesDay1_lt_two

/-- Day 2 Rennes crossing-flow configuration for group 1 (`19` pedestrians arranged across `3`
stripes of `7`, `6`, and `6` pedestrians, with finite transverse spread inside each stripe). -/
noncomputable def rennesDay2Group1 (i : Fin 19) : EuclideanSpace ℝ (Fin 2) :=
  if (i : ℕ) < 7 then
    !₂[(((i : ℕ) : ℝ) + 1) / 8, ((i : ℕ) : ℝ) - 3]
  else
    !₂[2 * (((((i : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) +
        (((((i : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7,
      (((((i : ℕ) - 7) % 6 : ℕ) : ℝ) - 5 / 2)]

/-- Definitional unfolding of `rennesDay2Group1`. -/
theorem rennesDay2Group1_def (i : Fin 19) :
    rennesDay2Group1 i =
      if (i : ℕ) < 7 then
        !₂[(((i : ℕ) : ℝ) + 1) / 8, ((i : ℕ) : ℝ) - 3]
      else
        !₂[2 * (((((i : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) +
            (((((i : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7,
          (((((i : ℕ) - 7) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

/-- Pointwise evaluation of `rennesDay2Group1`. -/
@[simp, grind =]
theorem rennesDay2Group1_apply (i : Fin 19) :
    rennesDay2Group1 i =
      if (i : ℕ) < 7 then
        !₂[(((i : ℕ) : ℝ) + 1) / 8, ((i : ℕ) : ℝ) - 3]
      else
        !₂[2 * (((((i : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) +
            (((((i : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7,
          (((((i : ℕ) - 7) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

/-- Day 2 Rennes crossing-flow configuration for group 2 (`19` pedestrians arranged across `3`
alternating stripes of `7`, `6`, and `6` pedestrians, with finite transverse spread inside each
stripe). -/
noncomputable def rennesDay2Group2 (j : Fin 19) : EuclideanSpace ℝ (Fin 2) :=
  if (j : ℕ) < 7 then
    !₂[1 + (((j : ℕ) : ℝ) + 1) / 8, ((j : ℕ) : ℝ) - 3]
  else
    !₂[2 * (((((j : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) + 1 +
        (((((j : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7,
      (((((j : ℕ) - 7) % 6 : ℕ) : ℝ) - 5 / 2)]

/-- Definitional unfolding of `rennesDay2Group2`. -/
theorem rennesDay2Group2_def (j : Fin 19) :
    rennesDay2Group2 j =
      if (j : ℕ) < 7 then
        !₂[1 + (((j : ℕ) : ℝ) + 1) / 8, ((j : ℕ) : ℝ) - 3]
      else
        !₂[2 * (((((j : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) + 1 +
            (((((j : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7,
          (((((j : ℕ) - 7) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

/-- Pointwise evaluation of `rennesDay2Group2`. -/
@[simp, grind =]
theorem rennesDay2Group2_apply (j : Fin 19) :
    rennesDay2Group2 j =
      if (j : ℕ) < 7 then
        !₂[1 + (((j : ℕ) : ℝ) + 1) / 8, ((j : ℕ) : ℝ) - 3]
      else
        !₂[2 * (((((j : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) + 1 +
            (((((j : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7,
          (((((j : ℕ) - 7) % 6 : ℕ) : ℝ) - 5 / 2)] := rfl

private theorem rennesDay2Group1_mem_stripe (i : Fin 19) :
    ∃ k : ℤ, rotatedStripeCoord (degToRad 90) (rennesDay2Group1 i) ∈
      Set.Ioo (2 * ((k : ℝ) - 0 / (2 * π)))
        (2 * ((k : ℝ) + 1 / 2 - 0 / (2 * π))) := by
  rw [rotatedStripeCoord_bisectorNormal_deg, rennesDay2Group1_apply]
  split_ifs with hi
  · refine ⟨0, ?_⟩
    change ((((i : ℕ) : ℝ) + 1) / 8) ∈ _
    have hlt : ((i : ℕ) : ℝ) < ((7 : ℕ) : ℝ) := Nat.cast_lt.mpr hi
    have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
    have hnn : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp only [Set.mem_Ioo, Int.cast_zero, zero_sub, zero_add, zero_div]
    constructor <;> linarith
  · refine ⟨((((i : ℕ) - 7) / 6 + 1 : ℕ) : ℤ), ?_⟩
    change 2 * (((((i : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) +
      (((((i : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7 ∈ _
    have hmod : ((((i : ℕ) - 7) % 6 : ℕ) : ℝ) < ((6 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (Nat.mod_lt ((i : ℕ) - 7) (by decide))
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    have hnn : (0 : ℝ) ≤ (((i : ℕ) - 7) % 6 : ℕ) := Nat.cast_nonneg _
    simp only [Set.mem_Ioo, Int.cast_natCast, zero_div, sub_zero]
    constructor <;> linarith

private theorem rennesDay2Group2_mem_stripe (j : Fin 19) :
    ∃ k : ℤ, rotatedStripeCoord (degToRad 90) (rennesDay2Group2 j) ∈
      Set.Ioo (2 * ((k : ℝ) + 1 / 2 - 0 / (2 * π)))
        (2 * ((k : ℝ) + 1 - 0 / (2 * π))) := by
  rw [rotatedStripeCoord_bisectorNormal_deg, rennesDay2Group2_apply]
  split_ifs with hj
  · refine ⟨0, ?_⟩
    change (1 + (((j : ℕ) : ℝ) + 1) / 8) ∈ _
    have hlt : ((j : ℕ) : ℝ) < ((7 : ℕ) : ℝ) := Nat.cast_lt.mpr hj
    have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
    have hnn : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    simp only [Set.mem_Ioo, Int.cast_zero, zero_add, zero_div, sub_zero]
    constructor <;> linarith
  · refine ⟨((((j : ℕ) - 7) / 6 + 1 : ℕ) : ℤ), ?_⟩
    change 2 * (((((j : ℕ) - 7) / 6 + 1 : ℕ)) : ℝ) + 1 +
      (((((j : ℕ) - 7) % 6 : ℕ) : ℝ) + 1) / 7 ∈ _
    have hmod : ((((j : ℕ) - 7) % 6 : ℕ) : ℝ) < ((6 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (Nat.mod_lt ((j : ℕ) - 7) (by decide))
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    have hnn : (0 : ℝ) ≤ (((j : ℕ) - 7) % 6 : ℕ) := Nat.cast_nonneg _
    simp only [Set.mem_Ioo, Int.cast_natCast, zero_div, sub_zero]
    constructor <;> linarith

/-- All `19` pedestrians in `rennesDay2Group1` and all `19` pedestrians in `rennesDay2Group2` are
pairwise distinct and mutually disjoint (`38` distinct 2D positions). -/
theorem rennesDay2_pairwise_distinct :
    Function.Injective rennesDay2Group1 ∧ Function.Injective rennesDay2Group2 ∧
      ∀ i j : Fin 19, rennesDay2Group1 i ≠ rennesDay2Group2 j := by
  have hcoord : ∀ a b : ℝ, (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := fun _ _ ↦ rfl
  have hmono1 : StrictMono fun i : Fin 19 ↦
      rotatedStripeCoord (degToRad 90) (rennesDay2Group1 i) := by
    intro a b hab
    dsimp only
    rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
      rennesDay2Group1_apply, rennesDay2Group1_apply]
    split_ifs with ha hb hb
    · rw [hcoord, hcoord]
      have hab' : ((a : ℕ) : ℝ) < (b : ℕ) := Nat.cast_lt.mpr hab
      linarith
    · rw [hcoord, hcoord]
      have ha' : ((a : ℕ) : ℝ) < ((7 : ℕ) : ℝ) := Nat.cast_lt.mpr ha
      have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
      have hq : ((1 : ℕ) : ℝ) ≤ (((b : ℕ) - 7) / 6 + 1 : ℕ) :=
        Nat.cast_le.mpr (Nat.succ_pos _)
      have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
      have hr : (0 : ℝ) ≤ (((b : ℕ) - 7) % 6 : ℕ) := Nat.cast_nonneg _
      linarith
    · omega
    · rw [hcoord, hcoord]
      have hdiv : ((a : ℕ) - 7) / 6 ≤ ((b : ℕ) - 7) / 6 := Nat.div_le_div_right (by omega)
      rcases eq_or_lt_of_le hdiv with hdeq | hdlt
      · have hmod : ((a : ℕ) - 7) % 6 < ((b : ℕ) - 7) % 6 := by omega
        have hdeq' : ((((a : ℕ) - 7) / 6 + 1 : ℕ) : ℝ) = (((b : ℕ) - 7) / 6 + 1 : ℕ) := by
          exact_mod_cast congrArg (· + 1) hdeq
        have hmod' : ((((a : ℕ) - 7) % 6 : ℕ) : ℝ) < (((b : ℕ) - 7) % 6 : ℕ) :=
          Nat.cast_lt.mpr hmod
        linarith
      · have hd1' : ((a : ℕ) - 7) / 6 + 1 + 1 ≤ ((b : ℕ) - 7) / 6 + 1 := by omega
        have hd1 : ((((a : ℕ) - 7) / 6 + 1 : ℕ) : ℝ) + 1 ≤ (((b : ℕ) - 7) / 6 + 1 : ℕ) := by
          exact_mod_cast hd1'
        have hma : ((((a : ℕ) - 7) % 6 : ℕ) : ℝ) < ((6 : ℕ) : ℝ) :=
          Nat.cast_lt.mpr (Nat.mod_lt ((a : ℕ) - 7) (by decide))
        have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
        have hmb : (0 : ℝ) ≤ (((b : ℕ) - 7) % 6 : ℕ) := Nat.cast_nonneg _
        linarith
  have hmono2 : StrictMono fun j : Fin 19 ↦
      rotatedStripeCoord (degToRad 90) (rennesDay2Group2 j) := by
    intro a b hab
    have h1 := hmono1 hab
    dsimp only at h1 ⊢
    rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
      rennesDay2Group1_apply, rennesDay2Group1_apply] at h1
    rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
      rennesDay2Group2_apply, rennesDay2Group2_apply]
    split_ifs at h1 ⊢ <;> · rw [hcoord, hcoord] at h1 ⊢; linarith
  refine ⟨fun a b hab ↦ hmono1.injective (congr_arg (rotatedStripeCoord (degToRad 90)) hab),
    fun a b hab ↦ hmono2.injective (congr_arg (rotatedStripeCoord (degToRad 90)) hab), ?_⟩
  intro i j hij
  have hx := congr_arg (rotatedStripeCoord (degToRad 90)) hij
  obtain ⟨k₁, hk₁⟩ := rennesDay2Group1_mem_stripe i
  obtain ⟨k₂, hk₂⟩ := rennesDay2Group2_mem_stripe j
  rw [hx] at hk₁
  simp only [Set.mem_Ioo, zero_div, sub_zero] at hk₁ hk₂
  have hk : k₁ < k₂ + 1 ∧ k₂ < k₁ := by exact_mod_cast (⟨by linarith, by linarith⟩ :
    (k₁ : ℝ) < (k₂ : ℝ) + 1 ∧ (k₂ : ℝ) < (k₁ : ℝ))
  omega

/-- At bisector-normal orientation `γ = 90°`, wavelength `λ = 2`, and phase `ψ = 0`, the Day 2
Rennes crossing-flow configuration attains the ideal square-wave score `C' = 2`. -/
theorem squareObjective_rennesDay2 :
    squareObjective rennesDay2Group1 rennesDay2Group2 (degToRad 90) 2 0 = 2 :=
  (squareObjective_eq_two_iff_exists_int_Ioo rennesDay2Group1 rennesDay2Group2
    (degToRad 90) 2 0 (by decide) (by decide) (by norm_num)).mpr
    ⟨rennesDay2Group1_mem_stripe, rennesDay2Group2_mem_stripe⟩

/-- At bisector-normal orientation `γ = 90°`, wavelength `λ = 2`, and phase `ψ = 0`, the Day 2
Rennes crossing-flow configuration has sinusoidal objective strictly below `2` due to transverse
spread within each stripe. -/
theorem sineObjective_rennesDay2_lt_two :
    sineObjective rennesDay2Group1 rennesDay2Group2 (degToRad 90) 2 0 < 2 := by
  refine sineObjective_lt_two_of_stripe_spread rennesDay2Group1 rennesDay2Group2
    (degToRad 90) 2 0 (by decide) (by decide) (by norm_num) ?_
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
  rw [rotatedStripeCoord_bisectorNormal_deg, rotatedStripeCoord_bisectorNormal_deg,
    rennesDay2Group1_apply, rennesDay2Group1_apply]
  have hcoord : ∀ a b : ℝ, (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := fun _ _ ↦ rfl
  have h0lt : ((⟨0, by decide⟩ : Fin 19) : ℕ) < 7 := by decide
  have h1lt : ((⟨1, by decide⟩ : Fin 19) : ℕ) < 7 := by decide
  simp only [h0lt, h1lt, ↓reduceIte, hcoord]
  norm_num

/-- Strict superiority `C < C'` of the square-wave objective over the sinusoidal objective on
the Day 2 Rennes crossing-flow configuration at `γ = 90°`, `λ = 2`, `ψ = 0`. -/
theorem sineObjective_rennesDay2_lt_squareObjective :
    sineObjective rennesDay2Group1 rennesDay2Group2 (degToRad 90) 2 0 <
      squareObjective rennesDay2Group1 rennesDay2Group2 (degToRad 90) 2 0 := by
  rw [squareObjective_rennesDay2]
  exact sineObjective_rennesDay2_lt_two

end Papers.arxiv_2404_16410
