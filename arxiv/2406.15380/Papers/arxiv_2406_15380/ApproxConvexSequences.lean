module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami, "On approximately
   Convex and Affine Sequences", arXiv:2406.15380 (v1), https://arxiv.org/abs/2406.15380v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15380.ConvexSequences
public import Papers.arxiv_2406_15380.EpsAffineFunctions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximately Convex and Affine Sequences

This module formalizes under standard Lean axioms the theory of approximately convex and
approximately affine real sequences, piecewise-affine secant bounds, Hyers–Ulam-type sequential
decompositions, statement-discrepancy counterexamples, and sharp repaired stability theorems from
Angshuman R. Goswami, *On approximately Convex and Affine Sequences* (`arXiv:2406.15380v1`):

1. **Literal increment definitions (`IsLiteralEpsConvexSeq`, `IsLiteralEpsAffineSeq`)**:
   the existential-`n` increment inequalities from the Abstract and Introduction, their exact
   equivalence for `0 ≤ ε` with uniform pairwise difference bounds `u_i - u_{i-1} ≤ u_j - u_{j-1}
   + ε`, simultaneous `u` / `-u` characterization, inclusion of ordinary convex sequences, and the
   three-point consecutive inequality `2 * u_i ≤ u_{i-1} + u_{i+1} + ε`.
2. **Piecewise-affine interpolation and mediant secant bounds**:
   barycentric representation of `TauCeti.linearInterpolate` on unit intervals `[n - 1, n]` and
   unconditional upper and lower secant bounds over integer intervals `Finset.Ico n₁ n₂`.
3. **Counterexamples to the literal existential-`n` formulations**:
   explicit ramp sequences `rampCounterexampleSeq ε N` (`u_n = ε * min(n, N)`) satisfying both
   `IsLiteralEpsConvexSeq ε u` and `IsLiteralEpsAffineSeq ε u` for every `ε > 0`, while admitting
   no slope-`ε`-convex extension on `[0, ∞)`, no convex `ε / 2`-approximant (`N = 5`), and no
   arithmetic `ε`-approximant (`N = 5`).
4. **Sharp repaired formulations (secant and universal-`n` increment conditions)**:
   * **Discrete secant `ε`-convexity and `ε`-affinity (`IsSecantEpsConvexSeq`,
     `IsSecantEpsAffineSeq`)**: exact equivalence for `0 ≤ ε` with slope `ε`-convexity (resp.
     `ε`-affinity) of `TauCeti.linearInterpolate u` on `[0, ∞)` and with existence of a convex
     `ε / 2`-approximant (plus `u = v + w` with `w_n ∈ [-ε / 2, ε / 2]`), together with uniform
     `ε`-approximation of secant `ε`-affine sequences by arithmetic progressions (`u = a + w` with
     `|w_n| ≤ ε`).
   * **Universal-`n` pairwise increment condition (`IsUniversalIncEpsConvexSeq`,
     `IsUniversalIncEpsAffineSeq`)**: endpoint `n = j` characterization, discrete quantile-coupling
     bridge `IsUniversalIncEpsConvexSeq ε u → IsSecantEpsConvexSeq ε u` yielding both conclusions of
     the sequential stability theorem, and rigidity `IsUniversalIncEpsAffineSeq ε u ↔
     IsArithmeticSeq u` for `0 ≤ ε`.
5. **Non-vacuity witnesses**:
   strictly non-convex sequences satisfying `IsUniversalIncEpsConvexSeq ε u` and strictly
   non-convex, non-concave, non-arithmetic sequences satisfying `IsSecantEpsAffineSeq ε u` for
   every `ε > 0`.

## Main declarations

* Literal increment predicates: `IsLiteralEpsConvexSeq`, `IsLiteralEpsAffineSeq`,
  `isLiteralEpsConvexSeq_iff_uniform_diff`, `isLiteralEpsAffineSeq_iff_uniform_diff`,
  `isLiteralEpsAffineSeq_iff_isLiteralEpsConvexSeq_and_neg`,
  `IsConvexSeq.isLiteralEpsConvexSeq`, `IsLiteralEpsConvexSeq.two_mul_le_add_eps`.
* Piecewise-affine interpolation and secant bounds: `linearInterpolate_neg`,
  `linearInterpolate_barycentric_succ`, `linearInterpolate_barycentric`,
  `linearInterpolate_secant_mem_Icc`, `secant_sub_le_max_unit_diff`,
  `min_unit_diff_add_le_secant`, `linearInterpolate_secant_bounds`,
  `exists_unit_diff_ge_secant_sub`, `exists_unit_diff_le_secant_add`.
* Literal-statement counterexamples: `rampCounterexampleSeq`,
  `isLiteralEpsAffineSeq_rampCounterexampleSeq`, `isLiteralEpsConvexSeq_rampCounterexampleSeq`,
  `isLiteralEpsConvexSeq_neg_rampCounterexampleSeq`,
  `rampCounterexampleSeq_not_ext_and_not_approx_convex`,
  `rampCounterexampleSeq_not_approx_arithmetic`.
* Secant `ε`-convex and `ε`-affine sequences: `IsSecantEpsConvexSeq`, `IsSecantEpsAffineSeq`,
  `isSecantEpsAffineSeq_iff_abs_secant`,
  `isEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq`,
  `isSlopeEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq`,
  `isEpsAffineOn_linearInterpolate_iff_isSecantEpsAffineSeq`,
  `exists_isSlopeEpsConvexOn_ext_iff_isSecantEpsConvexSeq`,
  `isSecantEpsConvexSeq_iff_exists_isConvexSeq_abs_sub_le_half`,
  `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq_nonneg`,
  `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq`,
  `exists_decomposition_isConvexSeq_add_bdd_of_isSecantEpsConvexSeq`,
  `exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq_nonneg`,
  `exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq`,
  `exists_decomposition_isArithmeticSeq_add_bdd_of_isSecantEpsAffineSeq`.
* Universal-`n` increment sequences: `IsUniversalIncEpsConvexSeq`, `IsUniversalIncEpsAffineSeq`,
  `isUniversalIncEpsConvexSeq_def`, `isUniversalIncEpsConvexSeq_iff`,
  `isUniversalIncEpsConvexSeq_iff_endpoint`, `IsUniversalIncEpsConvexSeq.isLiteralEpsConvexSeq`,
  `isUniversalIncEpsAffineSeq_def`, `isUniversalIncEpsAffineSeq_iff`,
  `isUniversalIncEpsAffineSeq_iff_endpoint`,
  `isUniversalIncEpsAffineSeq_iff_isUniversalIncEpsConvexSeq_and_neg`,
  `IsUniversalIncEpsConvexSeq.isSecantEpsConvexSeq`,
  `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isUniversalIncEpsConvexSeq`,
  `isUniversalIncEpsAffineSeq_iff_isArithmeticSeq`,
  `exists_isArithmeticSeq_abs_sub_le_of_isUniversalIncEpsAffineSeq`.
* Non-vacuity witnesses: `nonConvex_isUniversalIncEpsConvexSeq_witness`,
  `nonArithmetic_isSecantEpsAffineSeq_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2406.15380v1`):

* Abstract and Introduction (`\label{E1}`, compiled Equation `(2)`, lines 99–110, 147–162; note
  `\label{E99}` on line 121 is compiled Equation `(1)`): `IsLiteralEpsConvexSeq`,
  `IsLiteralEpsAffineSeq`, `isLiteralEpsConvexSeq_iff_uniform_diff`,
  `isLiteralEpsAffineSeq_iff_isLiteralEpsConvexSeq_and_neg`,
  `IsConvexSeq.isLiteralEpsConvexSeq`, `IsLiteralEpsConvexSeq.two_mul_le_add_eps`.
* Section 1 (`\label{E7878}`, lines 239–276):
  `linearInterpolate_barycentric`, `secant_sub_le_max_unit_diff`,
  `min_unit_diff_add_le_secant`, `linearInterpolate_secant_bounds`,
  `exists_unit_diff_ge_secant_sub`, `exists_unit_diff_le_secant_add`.
* Section 1 (`\label{T10}`, lines 235–301):
  `rampCounterexampleSeq_not_ext_and_not_approx_convex`,
  `rampCounterexampleSeq_not_approx_arithmetic`, `IsSecantEpsConvexSeq`, `IsSecantEpsAffineSeq`,
  `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq`,
  `exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq`,
  `IsUniversalIncEpsConvexSeq`, `IsUniversalIncEpsAffineSeq`,
  `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isUniversalIncEpsConvexSeq`,
  `exists_isArithmeticSeq_abs_sub_le_of_isUniversalIncEpsAffineSeq`.

## Formalization Notes

1. **Existential vs. universal quantifier in `\label{E1}` (compiled Equation `(2)`) and its use in
   `\label{T10}` and `\label{T11}` (`arXiv:2406.15380v1`, Abstract lines 99–109, Introduction
   lines 147–150, and Section 1 lines 235–237, 277–286, 298–301; note `\label{E99}` is compiled
   Equation `(1)`)**: In `\label{E1}` (compiled Equation `(2)`), `n ∈ [i + 1, j] ∩ ℕ` is
   existentially quantified. Because `n = i + 1` always lies in `[i + 1, j]` whenever `i < j` and
   gives `n - i = 1`, for `ε ≥ 0` the literal condition `\label{E1}` reduces to the uniform bound
   `u_i - u_{i-1} ≤ u_j - u_{j-1} + ε` (`isLiteralEpsConvexSeq_iff_uniform_diff`). In the proof of
   `\label{T10}` (lines 280–281), however, `\label{E1}` is applied with the externally fixed index
   `n = n₂` (and the proof assumes an integer `n₂` lies between the arbitrary real points). For
   every `ε > 0`, the ramp sequence `u_n = ε * min(n, 5)` satisfies both `IsLiteralEpsConvexSeq ε u`
   and `IsLiteralEpsAffineSeq ε u`, yet fails both conclusions of `\label{T10}`
   (`rampCounterexampleSeq_not_ext_and_not_approx_convex`) and the conclusion of `\label{T11}`
   (`rampCounterexampleSeq_not_approx_arithmetic`). Both results hold unconditionally under discrete
   secant `ε`-convexity / `ε`-affinity (`IsSecantEpsConvexSeq`, `IsSecantEpsAffineSeq`), which
   characterizes when `TauCeti.linearInterpolate u` is `ε`-convex (resp. `ε`-affine) on `[0, ∞)`;
   `\label{T10}` also holds under the universal-`n` reading of `\label{E1}`
   (`IsUniversalIncEpsConvexSeq`), whereas the two-sided universal-`n` condition
   `IsUniversalIncEpsAffineSeq` forces `IsArithmeticSeq`.
2. **Typographical slip `f(n) = v_n` in `\label{T10}` (`arXiv:2406.15380v1`, lines 237 and 241)**:
   The statement and first proof sentence of `\label{T10}` write `f(n) = v_n` before `v_n` is
   introduced, whereas the definition `\label{E7878}` (line 240) and lines 278, 295, and 300 use
   `f(n) = u_n`. All repaired theorems state `f n = u n`.
-/

public section

namespace Papers.arxiv_2406_15380

/-! ### 1. Literal increment definitions from the Abstract and Introduction -/

section LiteralDefs

/-- Literal `ε`-convexity of a sequence `u : ℕ → ℝ`: for every pair of positive indices `1 ≤ i < j`,
there exists an integer `n ∈ [i + 1, j]` such that
`u i - u (i - 1) ≤ u j - u (j - 1) + ε / (n - i)`. -/
def IsLiteralEpsConvexSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
    ∃ n : ℕ, i + 1 ≤ n ∧ n ≤ j ∧
      u i - u (i - 1) ≤ u j - u (j - 1) + ε / ((n : ℝ) - (i : ℝ))

/-- Unfolding characterization of `IsLiteralEpsConvexSeq`. -/
theorem isLiteralEpsConvexSeq_def (ε : ℝ) (u : ℕ → ℝ) :
    IsLiteralEpsConvexSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
        ∃ n : ℕ, i + 1 ≤ n ∧ n ≤ j ∧
          u i - u (i - 1) ≤ u j - u (j - 1) + ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

@[simp, grind =]
theorem isLiteralEpsConvexSeq_iff {ε : ℝ} {u : ℕ → ℝ} :
    IsLiteralEpsConvexSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
        ∃ n : ℕ, i + 1 ≤ n ∧ n ≤ j ∧
          u i - u (i - 1) ≤ u j - u (j - 1) + ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

/-- For `0 ≤ ε`, `IsLiteralEpsConvexSeq ε u` is equivalent to the uniform pairwise increment bound
`u i - u (i - 1) ≤ u j - u (j - 1) + ε` for all `1 ≤ i < j`, because `n = i + 1` always lies in
`[i + 1, j]` and maximizes `ε / (n - i)` at `ε`. -/
theorem isLiteralEpsConvexSeq_iff_uniform_diff {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ} :
    IsLiteralEpsConvexSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → u i - u (i - 1) ≤ u j - u (j - 1) + ε := by
  rw [isLiteralEpsConvexSeq_def]
  constructor
  · intro hu i j hi hij
    obtain ⟨n, hin, -, hle⟩ := hu hi hij
    have hni : (1 : ℝ) ≤ (n : ℝ) - (i : ℝ) := by
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin
      push_cast at hcast
      linarith
    have hdiv : ε / ((n : ℝ) - (i : ℝ)) ≤ ε := div_le_self hε hni
    linarith
  · intro h i j hi hij
    refine ⟨i + 1, le_rfl, by omega, ?_⟩
    have hsub : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
    rw [hsub, div_one]
    exact h hi hij

/-- Literal `ε`-affinity of a sequence `u : ℕ → ℝ`: for every pair of positive indices `1 ≤ i < j`,
there exists an integer `n ∈ [i + 1, j]` such that
`|(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / (n - i)`. -/
def IsLiteralEpsAffineSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
    ∃ n : ℕ, i + 1 ≤ n ∧ n ≤ j ∧
      |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / ((n : ℝ) - (i : ℝ))

/-- Unfolding characterization of `IsLiteralEpsAffineSeq`. -/
theorem isLiteralEpsAffineSeq_def (ε : ℝ) (u : ℕ → ℝ) :
    IsLiteralEpsAffineSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
        ∃ n : ℕ, i + 1 ≤ n ∧ n ≤ j ∧
          |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

@[simp, grind =]
theorem isLiteralEpsAffineSeq_iff {ε : ℝ} {u : ℕ → ℝ} :
    IsLiteralEpsAffineSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
        ∃ n : ℕ, i + 1 ≤ n ∧ n ≤ j ∧
          |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

/-- For `0 ≤ ε`, `IsLiteralEpsAffineSeq ε u` is equivalent to the uniform increment difference bound
`|(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε` for all `1 ≤ i < j`. -/
theorem isLiteralEpsAffineSeq_iff_uniform_diff {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ} :
    IsLiteralEpsAffineSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε := by
  rw [isLiteralEpsAffineSeq_def]
  constructor
  · intro hu i j hi hij
    obtain ⟨n, hin, -, hle⟩ := hu hi hij
    have hni : (1 : ℝ) ≤ (n : ℝ) - (i : ℝ) := by
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin
      push_cast at hcast
      linarith
    exact hle.trans (div_le_self hε hni)
  · intro h i j hi hij
    refine ⟨i + 1, le_rfl, by omega, ?_⟩
    have hsub : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
    rw [hsub, div_one]
    exact h hi hij

/-- For `0 ≤ ε`, a sequence `u` satisfies `IsLiteralEpsAffineSeq ε u` if and only if both `u` and
`-u` satisfy `IsLiteralEpsConvexSeq ε`. -/
theorem isLiteralEpsAffineSeq_iff_isLiteralEpsConvexSeq_and_neg {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} :
    IsLiteralEpsAffineSeq ε u ↔
      IsLiteralEpsConvexSeq ε u ∧ IsLiteralEpsConvexSeq ε (-u) := by
  rw [isLiteralEpsAffineSeq_iff_uniform_diff hε, isLiteralEpsConvexSeq_iff_uniform_diff hε,
    isLiteralEpsConvexSeq_iff_uniform_diff hε]
  constructor
  · intro hu
    refine ⟨fun i j hi hij ↦ ?_, fun i j hi hij ↦ ?_⟩
    · have h := (abs_le.mp (hu hi hij)).2
      linarith
    · have h := (abs_le.mp (hu hi hij)).1
      simp only [Pi.neg_apply]
      linarith
  · rintro ⟨hu₁, hu₂⟩ i j hi hij
    have h₁ := hu₁ hi hij
    have h₂ := hu₂ hi hij
    simp only [Pi.neg_apply] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every convex sequence satisfies `IsLiteralEpsConvexSeq ε u` whenever `0 ≤ ε`. -/
theorem IsConvexSeq.isLiteralEpsConvexSeq {ε : ℝ} {u : ℕ → ℝ} (hu : IsConvexSeq u)
    (hε : 0 ≤ ε) :
    IsLiteralEpsConvexSeq ε u := by
  rw [isLiteralEpsConvexSeq_iff_uniform_diff hε]
  intro i j hi hij
  have h := isConvexSeq_iff_sub_le_sub.mp hu hi hij
  linarith

/-- Three consecutive terms of any sequence satisfying `IsLiteralEpsConvexSeq ε u` obey the
approximate midpoint inequality `2 * u i ≤ u (i - 1) + u (i + 1) + ε` for every `i ≥ 1`. -/
theorem IsLiteralEpsConvexSeq.two_mul_le_add_eps {ε : ℝ} {u : ℕ → ℝ}
    (hu : IsLiteralEpsConvexSeq ε u) (i : ℕ) (hi : 1 ≤ i) :
    2 * u i ≤ u (i - 1) + u (i + 1) + ε := by
  obtain ⟨n, hin, hni, hle⟩ := hu (i := i) (j := i + 1) hi (by omega)
  have hn_eq : n = i + 1 := by omega
  subst hn_eq
  have hsub : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
  have hidx : i + 1 - 1 = i := by omega
  rw [hsub, div_one, hidx] at hle
  linarith

end LiteralDefs

/-! ### 2. Piecewise-affine interpolation and mediant secant bounds -/

section InterpolationBounds

/-- Piecewise-affine interpolation commutes with pointwise negation of sequences. -/
theorem linearInterpolate_neg (u : ℕ → ℝ) :
    TauCeti.linearInterpolate (-u) = -TauCeti.linearInterpolate u := by
  ext x
  simp only [TauCeti.linearInterpolate_def, Pi.neg_apply]
  ring

/-- Barycentric formula for `TauCeti.linearInterpolate` on a unit interval `[k, k + 1]`: for
`t ∈ [0, 1]`, `linearInterpolate u (t * k + (1 - t) * (k + 1)) = t * u k + (1 - t) * u (k + 1)`. -/
theorem linearInterpolate_barycentric_succ (u : ℕ → ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.linearInterpolate u (t * (k : ℝ) + (1 - t) * ((k + 1 : ℕ) : ℝ)) =
      t * u k + (1 - t) * u (k + 1) := by
  have hx : t * (k : ℝ) + (1 - t) * ((k + 1 : ℕ) : ℝ) ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
    push_cast
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [TauCeti.linearInterpolate_of_mem_Icc u hx]
  push_cast
  ring

/-- Barycentric formula for `TauCeti.linearInterpolate` on `[n - 1, n]` for `n ≥ 1` and
`t ∈ [0, 1]`. -/
theorem linearInterpolate_barycentric (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.linearInterpolate u (t * ((n : ℝ) - 1) + (1 - t) * (n : ℝ)) =
      t * u (n - 1) + (1 - t) * u n := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hsucc : n - 1 + 1 = n := by omega
  have h := linearInterpolate_barycentric_succ u (n - 1) ht
  rwa [hn1, hsucc] at h

private lemma linearInterpolate_clamp_step (u : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) (n : ℕ) :
    let c : ℕ → ℝ := fun k ↦ max x (min y (k : ℝ))
    0 ≤ c (n + 1) - c n ∧
      TauCeti.linearInterpolate u (c (n + 1)) - TauCeti.linearInterpolate u (c n) =
        (c (n + 1) - c n) * (u (n + 1) - u n) := by
  intro c
  have hmono : c n ≤ c (n + 1) := by
    dsimp [c]
    exact max_le_max_left x (min_le_min_left y (Nat.cast_le.mpr (Nat.le_succ n)))
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  by_cases hy : y ≤ (n : ℝ)
  · have hcn : c n = y := by
      dsimp [c]
      rw [min_eq_left hy, max_eq_right hxy]
    have hcn1 : c (n + 1) = y := by
      dsimp [c]
      have hy1 : y ≤ ((n + 1 : ℕ) : ℝ) := hy.trans (Nat.cast_le.mpr (Nat.le_succ n))
      rw [min_eq_left hy1, max_eq_right hxy]
    rw [hcn, hcn1]
    ring
  · push Not at hy
    by_cases hx : ((n + 1 : ℕ) : ℝ) ≤ x
    · have hcn : c n = x := by
        dsimp [c]
        have hmin : min y (n : ℝ) ≤ x :=
          (min_le_right y (n : ℝ)).trans ((Nat.cast_le.mpr (Nat.le_succ n)).trans hx)
        exact max_eq_left hmin
      have hcn1 : c (n + 1) = x := by
        dsimp [c]
        exact max_eq_left ((min_le_right y _).trans hx)
      rw [hcn, hcn1]
      ring
    · push Not at hx
      have hmem_n : c n ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
        dsimp [c]
        rw [min_eq_right hy.le]
        have hx' : x < (n : ℝ) + 1 := by push_cast at hx; exact hx
        exact ⟨le_max_right x (n : ℝ), max_le hx'.le (by linarith)⟩
      have hmem_n1 : c (n + 1) ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
        dsimp [c]
        have hmin_ge : (n : ℝ) ≤ min y ((n + 1 : ℕ) : ℝ) :=
          le_min hy.le (Nat.cast_le.mpr (Nat.le_succ n))
        have hmin_le : min y ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          exact (min_le_right y _).trans (by push_cast; rfl)
        have hx' : x < (n : ℝ) + 1 := by push_cast at hx; exact hx
        exact ⟨hmin_ge.trans (le_max_right x _), max_le hx'.le hmin_le⟩
      rw [TauCeti.linearInterpolate_of_mem_Icc u hmem_n1,
        TauCeti.linearInterpolate_of_mem_Icc u hmem_n]
      ring

/-- Over any integer interval `[n₁, n₂]` (`n₁ < n₂`), the secant slope of
`TauCeti.linearInterpolate u` between any two points `x < y` in `[n₁, n₂]` lies between the minimum
and maximum unit increments `u (n + 1) - u n` for `n ∈ Finset.Ico n₁ n₂`. -/
theorem linearInterpolate_secant_mem_Icc (u : ℕ → ℝ) {x y : ℝ} {n₁ n₂ : ℕ} (hn : n₁ < n₂)
    (hx : x ∈ Set.Icc (n₁ : ℝ) (n₂ : ℝ)) (hy : y ∈ Set.Icc (n₁ : ℝ) (n₂ : ℝ)) (hxy : x < y) :
    let f := TauCeti.linearInterpolate u
    (Finset.Ico n₁ n₂).inf' (Finset.nonempty_Ico.mpr hn) (fun n ↦ u (n + 1) - u n) ≤
        (f y - f x) / (y - x) ∧
      (f y - f x) / (y - x) ≤
        (Finset.Ico n₁ n₂).sup' (Finset.nonempty_Ico.mpr hn) (fun n ↦ u (n + 1) - u n) := by
  intro f
  let c : ℕ → ℝ := fun k ↦ max x (min y (k : ℝ))
  have hc_n1 : c n₁ = x := by
    dsimp [c]
    rw [min_eq_right (hx.1.trans hxy.le), max_eq_left hx.1]
  have hc_n2 : c n₂ = y := by
    dsimp [c]
    rw [min_eq_left hy.2, max_eq_right hxy.le]
  have hstep_nn : ∀ n : ℕ, 0 ≤ c (n + 1) - c n := fun n ↦
    (linearInterpolate_clamp_step u hxy.le n).1
  have hstep_eq : ∀ n : ℕ, f (c (n + 1)) - f (c n) = (c (n + 1) - c n) * (u (n + 1) - u n) :=
    fun n ↦ (linearInterpolate_clamp_step u hxy.le n).2
  have hsum_b : ∑ n ∈ Finset.Ico n₁ n₂, (c (n + 1) - c n) = y - x := by
    rw [Finset.sum_Ico_sub c hn.le, hc_n2, hc_n1]
  have hsum_a : ∑ n ∈ Finset.Ico n₁ n₂, (f (c (n + 1)) - f (c n)) = f y - f x := by
    rw [Finset.sum_Ico_sub (fun k ↦ f (c k)) hn.le, hc_n2, hc_n1]
  let s := (Finset.Ico n₁ n₂).filter (fun n ↦ 0 < c (n + 1) - c n)
  have hs_sum_b : ∑ n ∈ s, (c (n + 1) - c n) = y - x := by
    rw [← hsum_b]
    refine Finset.sum_filter_of_ne fun n _ hne ↦ ?_
    exact (hstep_nn n).lt_of_ne' hne
  have hs_sum_a : ∑ n ∈ s, (f (c (n + 1)) - f (c n)) = f y - f x := by
    rw [← hsum_a]
    refine Finset.sum_filter_of_ne fun n _ hne ↦ ?_
    have hne_b : c (n + 1) - c n ≠ 0 := fun h0 ↦ hne (by rw [hstep_eq n, h0, zero_mul])
    exact (hstep_nn n).lt_of_ne' hne_b
  have hs_ne : s.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hs_sum_b
    linarith
  have hb_pos : ∀ n ∈ s, 0 < c (n + 1) - c n := fun n hn_mem ↦ (Finset.mem_filter.mp hn_mem).2
  have hmed := mediant_mem_Icc_of_nonempty s hs_ne
    (fun n ↦ f (c (n + 1)) - f (c n)) (fun n ↦ c (n + 1) - c n) hb_pos
  rw [hs_sum_a, hs_sum_b] at hmed
  have hratio : ∀ n ∈ s, (f (c (n + 1)) - f (c n)) / (c (n + 1) - c n) = u (n + 1) - u n := by
    intro n hn_mem
    have hpos := hb_pos n hn_mem
    rw [hstep_eq n, mul_div_cancel_left₀ _ hpos.ne']
  have hinf_eq :
      s.inf' hs_ne (fun n ↦ (f (c (n + 1)) - f (c n)) / (c (n + 1) - c n)) =
        s.inf' hs_ne (fun n ↦ u (n + 1) - u n) :=
    Finset.inf'_congr hs_ne rfl hratio
  have hsup_eq :
      s.sup' hs_ne (fun n ↦ (f (c (n + 1)) - f (c n)) / (c (n + 1) - c n)) =
        s.sup' hs_ne (fun n ↦ u (n + 1) - u n) :=
    Finset.sup'_congr hs_ne rfl hratio
  rw [hinf_eq, hsup_eq] at hmed
  have hsub_s : s ⊆ Finset.Ico n₁ n₂ := Finset.filter_subset _ _
  refine ⟨?_, ?_⟩
  · exact (Finset.le_inf' hs_ne _ fun n hn_mem ↦
      Finset.inf'_le (fun k ↦ u (k + 1) - u k) (hsub_s hn_mem)).trans hmed.1
  · exact hmed.2.trans (Finset.sup'_le hs_ne _ fun n hn_mem ↦
      Finset.le_sup' (fun k ↦ u (k + 1) - u k) (hsub_s hn_mem))

/-- Upper secant bound for `TauCeti.linearInterpolate u`: for `0 ≤ ε`, `n₁ < n₂`,
`x ∈ [n₁, n₁ + 1]`, `y ∈ [n₂ - 1, n₂]`, and `x < y`, `(f y - f x - ε) / (y - x)` is bounded above
by the maximum of `f (n + 1) - f n - ε / (n₂ - n₁)` over `n ∈ Finset.Ico n₁ n₂`. -/
theorem secant_sub_le_max_unit_diff (u : ℕ → ℝ) {ε x y : ℝ} {n₁ n₂ : ℕ} (hε : 0 ≤ ε)
    (hn : n₁ < n₂) (hx : x ∈ Set.Icc (n₁ : ℝ) ((n₁ : ℝ) + 1))
    (hy : y ∈ Set.Icc ((n₂ : ℝ) - 1) (n₂ : ℝ)) (hxy : x < y) :
    let f := TauCeti.linearInterpolate u
    (f y - f x - ε) / (y - x) ≤
      (Finset.Ico n₁ n₂).sup' (Finset.nonempty_Ico.mpr hn)
        (fun n ↦ f (n + 1) - f n - ε / ((n₂ : ℝ) - (n₁ : ℝ))) := by
  intro f
  have hn12 : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hn
  have hx' : x ∈ Set.Icc (n₁ : ℝ) (n₂ : ℝ) := ⟨hx.1, hx.2.trans hn12⟩
  have hy' : y ∈ Set.Icc (n₁ : ℝ) (n₂ : ℝ) := ⟨by linarith [hy.1], hy.2⟩
  have hIco : (Finset.Ico n₁ n₂).Nonempty := Finset.nonempty_Ico.mpr hn
  have hsec := (linearInterpolate_secant_mem_Icc u hn hx' hy' hxy).2
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hIco (fun n ↦ u (n + 1) - u n)
  have hfi : f ((i : ℝ) + 1) - f i = u (i + 1) - u i := by
    dsimp [f]
    rw [show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
      TauCeti.linearInterpolate_natCast, TauCeti.linearInterpolate_natCast]
  have hdiv_eps : ε / ((n₂ : ℝ) - (n₁ : ℝ)) ≤ ε / (y - x) :=
    div_le_div_of_nonneg_left hε (sub_pos.mpr hxy) (by linarith [hx.1, hy.2])
  have hi_le : (f y - f x - ε) / (y - x) ≤ f ((i : ℝ) + 1) - f i - ε / ((n₂ : ℝ) - (n₁ : ℝ)) := by
    rw [sub_div, hfi, ← hi_eq]
    linarith
  exact hi_le.trans
    (Finset.le_sup' (fun n : ℕ ↦ f ((n : ℝ) + 1) - f n - ε / ((n₂ : ℝ) - (n₁ : ℝ))) hi_mem)

/-- Lower secant bound for `TauCeti.linearInterpolate u`: for any `ε : ℝ`, `n₁ < n₂`,
`x ∈ [n₁, n₁ + 1]`, `y ∈ [n₂ - 1, n₂]`, and `x < y`, the minimum of
`f (n + 1) - f n + ε / (y - x)` over `n ∈ Finset.Ico n₁ n₂` is bounded above by
`(f y - f x + ε) / (y - x)`. -/
theorem min_unit_diff_add_le_secant (u : ℕ → ℝ) (ε : ℝ) {x y : ℝ} {n₁ n₂ : ℕ}
    (hn : n₁ < n₂) (hx : x ∈ Set.Icc (n₁ : ℝ) ((n₁ : ℝ) + 1))
    (hy : y ∈ Set.Icc ((n₂ : ℝ) - 1) (n₂ : ℝ)) (hxy : x < y) :
    let f := TauCeti.linearInterpolate u
    (Finset.Ico n₁ n₂).inf' (Finset.nonempty_Ico.mpr hn)
      (fun n ↦ f (n + 1) - f n + ε / (y - x)) ≤
      (f y - f x + ε) / (y - x) := by
  intro f
  have hn12 : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hn
  have hx' : x ∈ Set.Icc (n₁ : ℝ) (n₂ : ℝ) := ⟨hx.1, hx.2.trans hn12⟩
  have hy' : y ∈ Set.Icc (n₁ : ℝ) (n₂ : ℝ) := ⟨by linarith [hy.1], hy.2⟩
  have hIco : (Finset.Ico n₁ n₂).Nonempty := Finset.nonempty_Ico.mpr hn
  have hsec := (linearInterpolate_secant_mem_Icc u hn hx' hy' hxy).1
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' hIco (fun n ↦ u (n + 1) - u n)
  have hfj : f ((j : ℝ) + 1) - f j = u (j + 1) - u j := by
    dsimp [f]
    rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      TauCeti.linearInterpolate_natCast, TauCeti.linearInterpolate_natCast]
  have hj_le :
      (Finset.Ico n₁ n₂).inf' hIco (fun n : ℕ ↦ f ((n : ℝ) + 1) - f n + ε / (y - x)) ≤
        f ((j : ℝ) + 1) - f j + ε / (y - x) :=
    Finset.inf'_le (fun n : ℕ ↦ f ((n : ℝ) + 1) - f n + ε / (y - x)) hj_mem
  refine hj_le.trans ?_
  rw [hfj, ← hj_eq, add_div]
  linarith

/-- Combined upper and lower secant bounds for `TauCeti.linearInterpolate u` across integer
intervals `Finset.Ico n₁ n₂` (`n₁ < n₂`) when `0 ≤ ε`. -/
theorem linearInterpolate_secant_bounds (u : ℕ → ℝ) {ε x y : ℝ} {n₁ n₂ : ℕ} (hε : 0 ≤ ε)
    (hn : n₁ < n₂) (hx : x ∈ Set.Icc (n₁ : ℝ) ((n₁ : ℝ) + 1))
    (hy : y ∈ Set.Icc ((n₂ : ℝ) - 1) (n₂ : ℝ)) (hxy : x < y) :
    let f := TauCeti.linearInterpolate u
    (f y - f x - ε) / (y - x) ≤
        (Finset.Ico n₁ n₂).sup' (Finset.nonempty_Ico.mpr hn)
          (fun n ↦ f (n + 1) - f n - ε / ((n₂ : ℝ) - (n₁ : ℝ))) ∧
      (Finset.Ico n₁ n₂).inf' (Finset.nonempty_Ico.mpr hn)
          (fun n ↦ f (n + 1) - f n + ε / (y - x)) ≤
        (f y - f x + ε) / (y - x) :=
  ⟨secant_sub_le_max_unit_diff u hε hn hx hy hxy, min_unit_diff_add_le_secant u ε hn hx hy hxy⟩

/-- Attained unit-increment witness for the upper secant bound: for `0 ≤ ε`, `n₁ < n₂`,
`x ∈ [n₁, n₁ + 1]`, `y ∈ [n₂ - 1, n₂]`, and `x < y`, there exists `i ∈ Finset.Ico n₁ n₂` such that
`(f y - f x - ε) / (y - x) ≤ f (i + 1) - f i - ε / (n₂ - n₁)`. -/
theorem exists_unit_diff_ge_secant_sub (u : ℕ → ℝ) {ε x y : ℝ} {n₁ n₂ : ℕ} (hε : 0 ≤ ε)
    (hn : n₁ < n₂) (hx : x ∈ Set.Icc (n₁ : ℝ) ((n₁ : ℝ) + 1))
    (hy : y ∈ Set.Icc ((n₂ : ℝ) - 1) (n₂ : ℝ)) (hxy : x < y) :
    let f := TauCeti.linearInterpolate u
    ∃ i ∈ Finset.Ico n₁ n₂,
      (f y - f x - ε) / (y - x) ≤ f (i + 1) - f i - ε / ((n₂ : ℝ) - (n₁ : ℝ)) := by
  intro f
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Ico.mpr hn)
    (fun n : ℕ ↦ f ((n : ℝ) + 1) - f n - ε / ((n₂ : ℝ) - (n₁ : ℝ)))
  exact ⟨i, hi_mem, hi_eq ▸ secant_sub_le_max_unit_diff u hε hn hx hy hxy⟩

/-- Attained unit-increment witness for the lower secant bound: for any `ε : ℝ`, `n₁ < n₂`,
`x ∈ [n₁, n₁ + 1]`, `y ∈ [n₂ - 1, n₂]`, and `x < y`, there exists `j ∈ Finset.Ico n₁ n₂` such that
`f (j + 1) - f j + ε / (y - x) ≤ (f y - f x + ε) / (y - x)`. -/
theorem exists_unit_diff_le_secant_add (u : ℕ → ℝ) (ε : ℝ) {x y : ℝ} {n₁ n₂ : ℕ}
    (hn : n₁ < n₂) (hx : x ∈ Set.Icc (n₁ : ℝ) ((n₁ : ℝ) + 1))
    (hy : y ∈ Set.Icc ((n₂ : ℝ) - 1) (n₂ : ℝ)) (hxy : x < y) :
    let f := TauCeti.linearInterpolate u
    ∃ j ∈ Finset.Ico n₁ n₂,
      f (j + 1) - f j + ε / (y - x) ≤ (f y - f x + ε) / (y - x) := by
  intro f
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Ico.mpr hn)
    (fun n : ℕ ↦ f ((n : ℝ) + 1) - f n + ε / (y - x))
  exact ⟨j, hj_mem, hj_eq ▸ min_unit_diff_add_le_secant u ε hn hx hy hxy⟩

end InterpolationBounds

/-! ### 3. Counterexamples to the literal existential-`n` formulations -/

section Counterexamples

/-- Explicit truncated-ramp sequence `u_n = ε * min(n, N)` whose unit increments equal `ε` up to
index `N` and `0` thereafter. -/
def rampCounterexampleSeq (ε : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  ε * ((min n N : ℕ) : ℝ)

/-- Unfolding equation for `rampCounterexampleSeq`. -/
theorem rampCounterexampleSeq_def (ε : ℝ) (N n : ℕ) :
    rampCounterexampleSeq ε N n = ε * ((min n N : ℕ) : ℝ) := by
  unfold rampCounterexampleSeq; rfl

@[simp, grind =]
theorem rampCounterexampleSeq_apply (ε : ℝ) (N n : ℕ) :
    rampCounterexampleSeq ε N n = ε * ((min n N : ℕ) : ℝ) := by
  unfold rampCounterexampleSeq; rfl

private lemma rampCounterexampleSeq_diff_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) {i : ℕ}
    (hi : 1 ≤ i) :
    rampCounterexampleSeq ε N i - rampCounterexampleSeq ε N (i - 1) ∈ Set.Icc 0 ε := by
  simp only [rampCounterexampleSeq_apply]
  rcases le_or_gt i N with hiN | hNi
  · rw [min_eq_left hiN, min_eq_left (by omega : i - 1 ≤ N), Nat.cast_sub hi, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hNi.le, min_eq_right (by omega : N ≤ i - 1)]
    exact ⟨by linarith, by linarith⟩

/-- For every `0 ≤ ε` and `N : ℕ`, `rampCounterexampleSeq ε N` satisfies `IsLiteralEpsAffineSeq ε`.
-/
theorem isLiteralEpsAffineSeq_rampCounterexampleSeq {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    IsLiteralEpsAffineSeq ε (rampCounterexampleSeq ε N) := by
  rw [isLiteralEpsAffineSeq_iff_uniform_diff hε]
  intro i j hi hij
  have hdi := rampCounterexampleSeq_diff_mem_Icc hε N hi
  have hdj := rampCounterexampleSeq_diff_mem_Icc hε N (hi.trans hij.le)
  exact abs_le.mpr ⟨by linarith [hdi.1, hdj.2], by linarith [hdi.2, hdj.1]⟩

/-- For every `0 ≤ ε` and `N : ℕ`, `rampCounterexampleSeq ε N` satisfies `IsLiteralEpsConvexSeq ε`.
-/
theorem isLiteralEpsConvexSeq_rampCounterexampleSeq {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    IsLiteralEpsConvexSeq ε (rampCounterexampleSeq ε N) :=
  ((isLiteralEpsAffineSeq_iff_isLiteralEpsConvexSeq_and_neg hε).mp
    (isLiteralEpsAffineSeq_rampCounterexampleSeq hε N)).1

/-- For every `0 ≤ ε` and `N : ℕ`, `-rampCounterexampleSeq ε N` satisfies
`IsLiteralEpsConvexSeq ε`. -/
theorem isLiteralEpsConvexSeq_neg_rampCounterexampleSeq {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    IsLiteralEpsConvexSeq ε (-rampCounterexampleSeq ε N) :=
  ((isLiteralEpsAffineSeq_iff_isLiteralEpsConvexSeq_and_neg hε).mp
    (isLiteralEpsAffineSeq_rampCounterexampleSeq hε N)).2

/-- Disproof of the literal existential-`n` statement of the sequential `ε`-convexity theorem: for
every `ε > 0`, `u := rampCounterexampleSeq ε 5` satisfies `IsLiteralEpsConvexSeq ε u`, yet admits
neither a slope-`ε`-convex extension `f` on `[0, ∞)` with `f n = u n` nor a convex sequence `v`
with `|u n - v n| ≤ ε / 2` for all `n : ℕ`. -/
theorem rampCounterexampleSeq_not_ext_and_not_approx_convex {ε : ℝ} (hε : 0 < ε) :
    let u := rampCounterexampleSeq ε 5
    IsLiteralEpsConvexSeq ε u ∧
      (¬ ∃ f : ℝ → ℝ, IsSlopeEpsConvexOn ε (Set.Ici 0) f ∧ ∀ n : ℕ, f n = u n) ∧
      (¬ ∃ v : ℕ → ℝ, IsConvexSeq v ∧ ∀ n : ℕ, |u n - v n| ≤ ε / 2) := by
  intro u
  have hu0 : u 0 = 0 := by simp [u]
  have hu5 : u 5 = 5 * ε := by
    simp only [u, rampCounterexampleSeq_apply, min_self, Nat.cast_ofNat]; ring
  have hu10 : u 10 = 5 * ε := by
    have hm : min 10 5 = 5 := by omega
    simp only [u, rampCounterexampleSeq_apply, hm, Nat.cast_ofNat]; ring
  refine ⟨isLiteralEpsConvexSeq_rampCounterexampleSeq hε.le 5, ?_, ?_⟩
  · rintro ⟨f, hf, hfu⟩
    rw [isSlopeEpsConvexOn_iff] at hf
    have hsec := hf (x := 0) (u := 5) (y := 10)
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr (by norm_num)) (by norm_num) (by norm_num)
    have hf0 : f 0 = u 0 := by simpa using hfu 0
    have hf5 : f 5 = u 5 := by simpa using hfu 5
    have hf10 : f 10 = u 10 := by simpa using hfu 10
    rw [hf0, hf5, hf10, hu0, hu5, hu10] at hsec
    linarith
  · rintro ⟨v, hv, hvu⟩
    have hw := (isWrightConvexSeq_iff.mp (isConvexSeq_iff_isWrightConvexSeq.mp hv))
      (p := 0) (q := 5) (r := 5) (s := 10) (by omega) (le_refl 5) (by omega) (by omega)
    have h0 := abs_le.mp (hvu 0)
    have h5 := abs_le.mp (hvu 5)
    have h10 := abs_le.mp (hvu 10)
    rw [hu0] at h0; rw [hu5] at h5; rw [hu10] at h10
    linarith

/-- Disproof of the literal existential-`n` statement of the sequential `ε`-affinity theorem: for
every `ε > 0`, `u := rampCounterexampleSeq ε 5` satisfies `IsLiteralEpsAffineSeq ε u`, yet admits
no arithmetic sequence `a` satisfying `|u n - a n| ≤ ε` for all `n : ℕ`. -/
theorem rampCounterexampleSeq_not_approx_arithmetic {ε : ℝ} (hε : 0 < ε) :
    let u := rampCounterexampleSeq ε 5
    IsLiteralEpsAffineSeq ε u ∧
      ¬ ∃ a : ℕ → ℝ, IsArithmeticSeq a ∧ ∀ n : ℕ, |u n - a n| ≤ ε := by
  intro u
  have hu0 : u 0 = 0 := by simp [u]
  have hu5 : u 5 = 5 * ε := by
    simp only [u, rampCounterexampleSeq_apply, min_self, Nat.cast_ofNat]; ring
  have hu10 : u 10 = 5 * ε := by
    have hm : min 10 5 = 5 := by omega
    simp only [u, rampCounterexampleSeq_apply, hm, Nat.cast_ofNat]; ring
  refine ⟨isLiteralEpsAffineSeq_rampCounterexampleSeq hε.le 5, ?_⟩
  rintro ⟨a, ha, hau⟩
  have ha_eq := isArithmeticSeq_iff_eq_add_mul_sub.mp ha
  have ha5 := ha_eq 5
  have ha10 := ha_eq 10
  push_cast at ha5 ha10
  have h0 := abs_le.mp (hau 0)
  have h5 := abs_le.mp (hau 5)
  have h10 := abs_le.mp (hau 10)
  rw [hu0] at h0; rw [hu5] at h5; rw [hu10] at h10
  linarith

end Counterexamples

/-! ### 4. Formulation A — Discrete secant `ε`-convexity and `ε`-affinity -/

section SecantFormulation

/-- A sequence `u : ℕ → ℝ` is secant `ε`-convex if for all indices `p < q < r`,
`(u q - u p - ε) / (q - p) ≤ (u r - u q + ε) / (r - q)`. -/
def IsSecantEpsConvexSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃p q r : ℕ⦄, p < q → q < r →
    (u q - u p - ε) / ((q : ℝ) - (p : ℝ)) ≤ (u r - u q + ε) / ((r : ℝ) - (q : ℝ))

/-- Unfolding characterization of `IsSecantEpsConvexSeq`. -/
theorem isSecantEpsConvexSeq_def (ε : ℝ) (u : ℕ → ℝ) :
    IsSecantEpsConvexSeq ε u ↔
      ∀ ⦃p q r : ℕ⦄, p < q → q < r →
        (u q - u p - ε) / ((q : ℝ) - (p : ℝ)) ≤ (u r - u q + ε) / ((r : ℝ) - (q : ℝ)) :=
  Iff.rfl

@[simp, grind =]
theorem isSecantEpsConvexSeq_iff {ε : ℝ} {u : ℕ → ℝ} :
    IsSecantEpsConvexSeq ε u ↔
      ∀ ⦃p q r : ℕ⦄, p < q → q < r →
        (u q - u p - ε) / ((q : ℝ) - (p : ℝ)) ≤ (u r - u q + ε) / ((r : ℝ) - (q : ℝ)) :=
  Iff.rfl

/-- A sequence `u : ℕ → ℝ` is secant `ε`-affine if both `u` and `-u` are secant `ε`-convex. -/
def IsSecantEpsAffineSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  IsSecantEpsConvexSeq ε u ∧ IsSecantEpsConvexSeq ε (-u)

/-- Unfolding characterization of `IsSecantEpsAffineSeq`. -/
theorem isSecantEpsAffineSeq_def (ε : ℝ) (u : ℕ → ℝ) :
    IsSecantEpsAffineSeq ε u ↔ IsSecantEpsConvexSeq ε u ∧ IsSecantEpsConvexSeq ε (-u) :=
  Iff.rfl

@[simp, grind =]
theorem isSecantEpsAffineSeq_iff {ε : ℝ} {u : ℕ → ℝ} :
    IsSecantEpsAffineSeq ε u ↔ IsSecantEpsConvexSeq ε u ∧ IsSecantEpsConvexSeq ε (-u) :=
  Iff.rfl

/-- Explicit two-sided secant characterization of `IsSecantEpsAffineSeq`: for all `p < q < r`,
`|(u q - u p) / (q - p) - (u r - u q) / (r - q)| ≤ ε * (1 / (q - p) + 1 / (r - q))`. -/
theorem isSecantEpsAffineSeq_iff_abs_secant {ε : ℝ} {u : ℕ → ℝ} :
    IsSecantEpsAffineSeq ε u ↔
      ∀ ⦃p q r : ℕ⦄, p < q → q < r →
        |(u q - u p) / ((q : ℝ) - (p : ℝ)) - (u r - u q) / ((r : ℝ) - (q : ℝ))| ≤
          ε * (1 / ((q : ℝ) - (p : ℝ)) + 1 / ((r : ℝ) - (q : ℝ))) := by
  rw [isSecantEpsAffineSeq_def, isSecantEpsConvexSeq_def, isSecantEpsConvexSeq_def]
  constructor
  · rintro ⟨hu₁, hu₂⟩ p q r hpq hqr
    have h₁ := hu₁ hpq hqr
    have h₂ := hu₂ hpq hqr
    simp only [Pi.neg_apply] at h₂
    rw [sub_div, add_div] at h₁ h₂
    have heps : ε / ((q : ℝ) - (p : ℝ)) + ε / ((r : ℝ) - (q : ℝ)) =
        ε * (1 / ((q : ℝ) - (p : ℝ)) + 1 / ((r : ℝ) - (q : ℝ))) := by ring
    have hneg1 : (-u q - -u p) / ((q : ℝ) - (p : ℝ)) = -(u q - u p) / ((q : ℝ) - (p : ℝ)) := by
      ring
    have hneg2 : (-u r - -u q) / ((r : ℝ) - (q : ℝ)) = -(u r - u q) / ((r : ℝ) - (q : ℝ)) := by
      ring
    rw [hneg1, hneg2, neg_div, neg_div] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨fun p q r hpq hqr ↦ ?_, fun p q r hpq hqr ↦ ?_⟩
    · have habs := (abs_le.mp (h hpq hqr)).2
      rw [sub_div, add_div]
      linarith [show ε * (1 / ((q : ℝ) - (p : ℝ)) + 1 / ((r : ℝ) - (q : ℝ))) =
        ε / ((q : ℝ) - (p : ℝ)) + ε / ((r : ℝ) - (q : ℝ)) by ring]
    · have habs := (abs_le.mp (h hpq hqr)).1
      simp only [Pi.neg_apply]
      rw [sub_div, add_div]
      have hneg1 :
          (-u q - -u p) / ((q : ℝ) - (p : ℝ)) = -((u q - u p) / ((q : ℝ) - (p : ℝ))) := by ring
      have hneg2 :
          (-u r - -u q) / ((r : ℝ) - (q : ℝ)) = -((u r - u q) / ((r : ℝ) - (q : ℝ))) := by ring
      rw [hneg1, hneg2]
      linarith [show ε * (1 / ((q : ℝ) - (p : ℝ)) + 1 / ((r : ℝ) - (q : ℝ))) =
        ε / ((q : ℝ) - (p : ℝ)) + ε / ((r : ℝ) - (q : ℝ)) by ring]

private lemma secant_int_chord_le {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : IsSecantEpsConvexSeq ε u) {p m r : ℕ} (hpm : p ≤ m) (hmr : m ≤ r) (hpr : p < r) :
    u m ≤ (((r : ℝ) - (m : ℝ)) / ((r : ℝ) - (p : ℝ))) * u p +
      (((m : ℝ) - (p : ℝ)) / ((r : ℝ) - (p : ℝ))) * u r + ε := by
  have hpr_pos : 0 < (r : ℝ) - (p : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hpr)
  rcases hpm.eq_or_lt with rfl | hpm_lt
  · simp [div_self hpr_pos.ne', hε]
  · rcases hmr.eq_or_lt with rfl | hmr_lt
    · simp [div_self hpr_pos.ne', hε]
    · have hmp_pos : 0 < (m : ℝ) - (p : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hpm_lt)
      have hrm_pos : 0 < (r : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmr_lt)
      have hsl := hu hpm_lt hmr_lt
      rw [div_le_div_iff₀ hmp_pos hrm_pos] at hsl
      have hdiv := (le_div_iff₀ hpr_pos).mpr (show u m * ((r : ℝ) - (p : ℝ)) ≤
        ((r : ℝ) - (m : ℝ)) * u p + ((m : ℝ) - (p : ℝ)) * u r +
          ε * ((r : ℝ) - (p : ℝ)) by linarith)
      have hrhs : (((r : ℝ) - (m : ℝ)) * u p + ((m : ℝ) - (p : ℝ)) * u r +
          ε * ((r : ℝ) - (p : ℝ))) / ((r : ℝ) - (p : ℝ)) =
          (((r : ℝ) - (m : ℝ)) / ((r : ℝ) - (p : ℝ))) * u p +
            (((m : ℝ) - (p : ℝ)) / ((r : ℝ) - (p : ℝ))) * u r + ε := by
        field_simp [hpr_pos.ne']
      rwa [hrhs] at hdiv

private lemma linearInterpolate_int_barycentric_le_ord {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : IsSecantEpsConvexSeq ε u) {p r : ℕ} (hpr : p ≤ r) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.linearInterpolate u (s * (p : ℝ) + (1 - s) * (r : ℝ)) ≤
      s * u p + (1 - s) * u r + ε := by
  rcases hpr.eq_or_lt with rfl | hpr_lt
  · have harg : s * (p : ℝ) + (1 - s) * (p : ℝ) = (p : ℝ) := by ring
    rw [harg, TauCeti.linearInterpolate_natCast]
    linarith [show s * u p + (1 - s) * u p = u p by ring]
  · have hpr_pos : 0 < (r : ℝ) - (p : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hpr_lt)
    let z := s * (p : ℝ) + (1 - s) * (r : ℝ)
    let L : ℝ → ℝ := fun w ↦
      (((r : ℝ) - w) / ((r : ℝ) - (p : ℝ))) * u p +
        ((w - (p : ℝ)) / ((r : ℝ) - (p : ℝ))) * u r
    have hLz : L z = s * u p + (1 - s) * u r := by
      dsimp [L, z]; field_simp [hpr_pos.ne']; ring
    have hpz : (p : ℝ) ≤ z := by
      have : 0 ≤ (1 - s) * ((r : ℝ) - (p : ℝ)) := mul_nonneg (sub_nonneg.mpr hs.2) hpr_pos.le
      dsimp [z]; linarith
    have hzr : z ≤ (r : ℝ) := by
      have : 0 ≤ s * ((r : ℝ) - (p : ℝ)) := mul_nonneg hs.1 hpr_pos.le
      dsimp [z]; linarith
    rcases hzr.eq_or_lt with hzr_eq | hzr_lt
    · change TauCeti.linearInterpolate u z ≤ s * u p + (1 - s) * u r + ε
      rw [← hLz, hzr_eq, TauCeti.linearInterpolate_natCast]
      dsimp [L]
      rw [sub_self, zero_div, zero_mul, zero_add, div_self hpr_pos.ne', one_mul]
      linarith
    · have hz0 : 0 ≤ z := (Nat.cast_nonneg p).trans hpz
      let k := ⌊z⌋₊
      have hpk : p ≤ k := Nat.le_floor hpz
      have hkr : k < r := (Nat.floor_lt hz0).mpr hzr_lt
      have hz_mem : z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨Nat.floor_le hz0, (Nat.lt_floor_add_one z).le⟩
      let α := (k : ℝ) + 1 - z
      have hα0 : 0 ≤ α := sub_nonneg.mpr hz_mem.2
      have h1α0 : 0 ≤ 1 - α := by dsimp [α]; linarith [hz_mem.1]
      have hfz : TauCeti.linearInterpolate u z = α * u k + (1 - α) * u (k + 1) := by
        rw [TauCeti.linearInterpolate_of_mem_Icc u hz_mem]; dsimp [α]; ring
      have hLk : u k ≤ L (k : ℝ) + ε := secant_int_chord_le hε hu hpk hkr.le hpr_lt
      have hLk1 : u (k + 1) ≤ L ((k + 1 : ℕ) : ℝ) + ε :=
        secant_int_chord_le hε hu (hpk.trans (Nat.le_succ k)) hkr hpr_lt
      have hL_aff : α * L (k : ℝ) + (1 - α) * L ((k + 1 : ℕ) : ℝ) = L z := by
        dsimp [L, α]; push_cast; field_simp [hpr_pos.ne']; ring
      change TauCeti.linearInterpolate u z ≤ s * u p + (1 - s) * u r + ε
      rw [hfz, ← hLz, ← hL_aff]
      nlinarith

private lemma linearInterpolate_int_barycentric_le {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : IsSecantEpsConvexSeq ε u) (p r : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.linearInterpolate u (s * (p : ℝ) + (1 - s) * (r : ℝ)) ≤
      s * u p + (1 - s) * u r + ε := by
  rcases le_total p r with hpr | hrp
  · exact linearInterpolate_int_barycentric_le_ord hε hu hpr hs
  · have h := linearInterpolate_int_barycentric_le_ord hε hu hrp
      (s := 1 - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have h1 : (1 - s) * (r : ℝ) + (1 - (1 - s)) * (p : ℝ) = s * (p : ℝ) + (1 - s) * (r : ℝ) := by
      ring
    have h2 : (1 - s) * u r + (1 - (1 - s)) * u p = s * u p + (1 - s) * u r := by ring
    rwa [h1, h2] at h

/-- For `0 ≤ ε`, `TauCeti.linearInterpolate u` satisfies `Convex.IsEpsConvexOn ε (Set.Ici 0)` if
and only if `u` satisfies `IsSecantEpsConvexSeq ε u`. -/
theorem isEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} :
    Convex.IsEpsConvexOn ε (Set.Ici (0 : ℝ)) (TauCeti.linearInterpolate u) ↔
      IsSecantEpsConvexSeq ε u := by
  let f := TauCeti.linearInterpolate u
  constructor
  · intro hf
    have hsl := (isSlopeEpsConvexOn_iff_isEpsConvexOn (convex_Ici 0) hε).mpr hf
    rw [isSlopeEpsConvexOn_iff] at hsl
    intro p q r hpq hqr
    have h := hsl (Nat.cast_nonneg p) (Nat.cast_nonneg q) (Nat.cast_nonneg r)
      (Nat.cast_lt.mpr hpq) (Nat.cast_lt.mpr hqr)
    simpa only [f, TauCeti.linearInterpolate_natCast] using h
  · intro hu
    rw [Convex.isEpsConvexOn_iff]
    intro x hx y hy t ht
    simp only [smul_eq_mul]
    let m := ⌊x⌋₊
    let n := ⌊y⌋₊
    have hx_mem : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
      ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
    have hy_mem : y ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
      ⟨Nat.floor_le hy, (Nat.lt_floor_add_one y).le⟩
    let a := (m : ℝ) + 1 - x
    let b := (n : ℝ) + 1 - y
    have ha0 : 0 ≤ a := sub_nonneg.mpr hx_mem.2
    have h1a0 : 0 ≤ 1 - a := by dsimp [a]; linarith [hx_mem.1]
    have hb0 : 0 ≤ b := sub_nonneg.mpr hy_mem.2
    have h1b0 : 0 ≤ 1 - b := by dsimp [b]; linarith [hy_mem.1]
    have hx_eq : a * (m : ℝ) + (1 - a) * ((m + 1 : ℕ) : ℝ) = x := by dsimp [a]; push_cast; ring
    have hy_eq : b * (n : ℝ) + (1 - b) * ((n + 1 : ℕ) : ℝ) = y := by dsimp [b]; push_cast; ring
    have hfx_eq : a * f (m : ℝ) + (1 - a) * f ((m + 1 : ℕ) : ℝ) = f x := by
      dsimp [f]
      rw [TauCeti.linearInterpolate_natCast, TauCeti.linearInterpolate_natCast,
        TauCeti.linearInterpolate_of_mem_Icc u hx_mem]; dsimp [a]; ring
    have hfy_eq : b * f (n : ℝ) + (1 - b) * f ((n + 1 : ℕ) : ℝ) = f y := by
      dsimp [f]
      rw [TauCeti.linearInterpolate_natCast, TauCeti.linearInterpolate_natCast,
        TauCeti.linearInterpolate_of_mem_Icc u hy_mem]; dsimp [b]; ring
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨r, rfl⟩, s, hs, hcomb_x, hcomb_f⟩ :=
      exists_two_point_comb_le_of_four (S := Set.range (Nat.cast : ℕ → ℝ)) f
        ⟨m, rfl⟩ ⟨m + 1, rfl⟩ ⟨n, rfl⟩ ⟨n + 1, rfl⟩
        (mul_nonneg ht.1 ha0) (mul_nonneg ht.1 h1a0)
        (mul_nonneg (sub_nonneg.mpr ht.2) hb0) (mul_nonneg (sub_nonneg.mpr ht.2) h1b0) (by ring)
    have hcomb_x' : s * (p : ℝ) + (1 - s) * (r : ℝ) = t * x + (1 - t) * y := by
      linarith [hcomb_x, congrArg (t * ·) hx_eq, congrArg ((1 - t) * ·) hy_eq]
    have hcomb_f' : s * u p + (1 - s) * u r ≤ t * f x + (1 - t) * f y := by
      have hp_eq : f (p : ℝ) = u p := TauCeti.linearInterpolate_natCast u p
      have hr_eq : f (r : ℝ) = u r := TauCeti.linearInterpolate_natCast u r
      linarith [hcomb_f, congrArg (s * ·) hp_eq, congrArg ((1 - s) * ·) hr_eq,
        congrArg (t * ·) hfx_eq, congrArg ((1 - t) * ·) hfy_eq]
    have hint := linearInterpolate_int_barycentric_le hε hu p r hs
    change f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y + ε
    rw [← hcomb_x']
    linarith

/-- For `0 ≤ ε`, `TauCeti.linearInterpolate u` is slope-`ε`-convex on `[0, ∞)` if and only if `u`
is secant `ε`-convex. -/
theorem isSlopeEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} :
    IsSlopeEpsConvexOn ε (Set.Ici (0 : ℝ)) (TauCeti.linearInterpolate u) ↔
      IsSecantEpsConvexSeq ε u := by
  rw [isSlopeEpsConvexOn_iff_isEpsConvexOn (convex_Ici 0) hε,
    isEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq hε]

/-- For `0 ≤ ε`, `TauCeti.linearInterpolate u` is `ε`-affine on `[0, ∞)` if and only if `u` is
secant `ε`-affine. -/
theorem isEpsAffineOn_linearInterpolate_iff_isSecantEpsAffineSeq {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} :
    IsEpsAffineOn ε (Set.Ici (0 : ℝ)) (TauCeti.linearInterpolate u) ↔
      IsSecantEpsAffineSeq ε u := by
  rw [isEpsAffineOn_iff_isEpsConvexOn_and_neg, ← linearInterpolate_neg,
    isEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq hε,
    isEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq hε,
    isSecantEpsAffineSeq_iff]

/-- Every convex sequence is secant `ε`-convex whenever `0 ≤ ε`. -/
theorem IsConvexSeq.isSecantEpsConvexSeq {ε : ℝ} {u : ℕ → ℝ} (hu : IsConvexSeq u)
    (hε : 0 ≤ ε) :
    IsSecantEpsConvexSeq ε u := by
  rw [← isEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq hε, Convex.isEpsConvexOn_iff]
  have hconv := (isConvexSeq_iff_convexOn_linearInterpolate.mp hu).2
  intro x hx y hy t ht
  have h := hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- For `0 ≤ ε`, a sequence `u : ℕ → ℝ` extends to a slope-`ε`-convex function on `[0, ∞)` if and
only if `u` satisfies `IsSecantEpsConvexSeq ε u`. -/
theorem exists_isSlopeEpsConvexOn_ext_iff_isSecantEpsConvexSeq {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} :
    (∃ f : ℝ → ℝ, IsSlopeEpsConvexOn ε (Set.Ici (0 : ℝ)) f ∧ ∀ n : ℕ, f n = u n) ↔
      IsSecantEpsConvexSeq ε u := by
  constructor
  · rintro ⟨f, hf, hfu⟩
    rw [isSlopeEpsConvexOn_iff] at hf
    intro p q r hpq hqr
    have h := hf (Nat.cast_nonneg p) (Nat.cast_nonneg q) (Nat.cast_nonneg r)
      (Nat.cast_lt.mpr hpq) (Nat.cast_lt.mpr hqr)
    rwa [hfu p, hfu q, hfu r] at h
  · intro hu
    exact ⟨TauCeti.linearInterpolate u,
      (isSlopeEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq hε).mpr hu,
      TauCeti.linearInterpolate_natCast u⟩

/-- Repaired sequential `ε`-convexity theorem for `0 ≤ ε`: every secant `ε`-convex sequence `u`
admits both a slope-`ε`-convex extension `f` on `[0, ∞)` with `f n = u n` and a convex sequence `v`
satisfying `|u n - v n| ≤ ε / 2` for all `n : ℕ`. -/
theorem exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq_nonneg {ε : ℝ}
    (hε : 0 ≤ ε) {u : ℕ → ℝ} (hu : IsSecantEpsConvexSeq ε u) :
    (∃ f : ℝ → ℝ, IsSlopeEpsConvexOn ε (Set.Ici (0 : ℝ)) f ∧ ∀ n : ℕ, f n = u n) ∧
      (∃ v : ℕ → ℝ, IsConvexSeq v ∧ ∀ n : ℕ, |u n - v n| ≤ ε / 2) := by
  have hf : IsSlopeEpsConvexOn ε (Set.Ici (0 : ℝ)) (TauCeti.linearInterpolate u) :=
    (isSlopeEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq hε).mpr hu
  obtain ⟨g, hg_conv, hg_bd⟩ :=
    exists_convexOn_abs_sub_le_half_of_isSlopeEpsConvexOn (convex_Ici 0) hε hf
  refine ⟨⟨TauCeti.linearInterpolate u, hf, TauCeti.linearInterpolate_natCast u⟩,
    ⟨fun n ↦ g n, isConvexSeq_of_convexOn_Ici hg_conv, fun n ↦ ?_⟩⟩
  simpa only [TauCeti.linearInterpolate_natCast] using hg_bd n (Nat.cast_nonneg n)

/-- Repaired sequential `ε`-convexity theorem for `ε > 0`: every secant `ε`-convex sequence `u`
admits both a slope-`ε`-convex extension `f` on `[0, ∞)` with `f n = u n` and a convex sequence `v`
satisfying `|u n - v n| ≤ ε / 2` for all `n : ℕ`. -/
theorem exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq {ε : ℝ} (hε : 0 < ε)
    {u : ℕ → ℝ} (hu : IsSecantEpsConvexSeq ε u) :
    (∃ f : ℝ → ℝ, IsSlopeEpsConvexOn ε (Set.Ici (0 : ℝ)) f ∧ ∀ n : ℕ, f n = u n) ∧
      (∃ v : ℕ → ℝ, IsConvexSeq v ∧ ∀ n : ℕ, |u n - v n| ≤ ε / 2) :=
  exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq_nonneg hε.le hu

/-- Exact Hyers–Ulam characterization of secant `ε`-convex sequences for `0 ≤ ε`: `u` is secant
`ε`-convex if and only if there exists a convex sequence `v` with `|u n - v n| ≤ ε / 2` for all
`n : ℕ`. -/
theorem isSecantEpsConvexSeq_iff_exists_isConvexSeq_abs_sub_le_half {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} :
    IsSecantEpsConvexSeq ε u ↔ ∃ v : ℕ → ℝ, IsConvexSeq v ∧ ∀ n : ℕ, |u n - v n| ≤ ε / 2 := by
  constructor
  · intro hu
    exact (exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq_nonneg hε hu).2
  · rintro ⟨v, hv, hvu⟩
    have hv0 : IsSecantEpsConvexSeq 0 v := hv.isSecantEpsConvexSeq le_rfl
    intro p q r hpq hqr
    have hv_sec := hv0 hpq hqr
    rw [sub_zero, add_zero] at hv_sec
    have hqp_pos : 0 < (q : ℝ) - (p : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hpq)
    have hrq_pos : 0 < (r : ℝ) - (q : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hqr)
    have hp := abs_le.mp (hvu p); have hq := abs_le.mp (hvu q); have hr := abs_le.mp (hvu r)
    have hleft : (u q - u p - ε) / ((q : ℝ) - (p : ℝ)) ≤ (v q - v p) / ((q : ℝ) - (p : ℝ)) :=
      (div_le_div_iff_of_pos_right hqp_pos).mpr (by linarith)
    have hright : (v r - v q) / ((r : ℝ) - (q : ℝ)) ≤ (u r - u q + ε) / ((r : ℝ) - (q : ℝ)) :=
      (div_le_div_iff_of_pos_right hrq_pos).mpr (by linarith)
    exact (hleft.trans hv_sec).trans hright

/-- Additive decomposition of a secant `ε`-convex sequence (`0 ≤ ε`) as `u = v + w` with `v`
convex and `w n ∈ [-ε / 2, ε / 2]` for every `n : ℕ`. -/
theorem exists_decomposition_isConvexSeq_add_bdd_of_isSecantEpsConvexSeq {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} (hu : IsSecantEpsConvexSeq ε u) :
    ∃ v w : ℕ → ℝ, IsConvexSeq v ∧ (∀ n : ℕ, w n ∈ Set.Icc (-ε / 2) (ε / 2)) ∧ u = v + w := by
  obtain ⟨v, hv, hvu⟩ :=
    (exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq_nonneg hε hu).2
  refine ⟨v, u - v, hv, fun n ↦ ?_, by ext n; simp⟩
  have h := abs_le.mp (hvu n)
  exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-- Repaired sequential `ε`-affinity theorem for `0 ≤ ε`: every secant `ε`-affine sequence `u`
admits an arithmetic sequence `a` satisfying `|u n - a n| ≤ ε` for all `n : ℕ`. -/
theorem exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq_nonneg {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} (hu : IsSecantEpsAffineSeq ε u) :
    ∃ a : ℕ → ℝ, IsArithmeticSeq a ∧ ∀ n : ℕ, |u n - a n| ≤ ε := by
  have hf : IsEpsAffineOn ε (Set.Ici (0 : ℝ)) (TauCeti.linearInterpolate u) :=
    (isEpsAffineOn_linearInterpolate_iff_isSecantEpsAffineSeq hε).mpr hu
  obtain ⟨A, hA⟩ := exists_affineMap_abs_sub_le_of_isEpsAffineOn_nonneg (convex_Ici 0) hε hf
  refine ⟨fun n ↦ A n, ?_, fun n ↦ ?_⟩
  · rw [isArithmeticSeq_iff]
    refine ⟨A 0, A.linear 1, fun n ↦ ?_⟩
    have hn : (n : ℝ) = ((n : ℝ) • (1 : ℝ)) +ᵥ (0 : ℝ) := by simp [vadd_eq_add]
    calc
      A (n : ℝ) = A (((n : ℝ) • (1 : ℝ)) +ᵥ (0 : ℝ)) := congrArg A hn
      _ = A.linear ((n : ℝ) • (1 : ℝ)) +ᵥ A 0 := A.map_vadd 0 ((n : ℝ) • (1 : ℝ))
      _ = A 0 + (n : ℝ) * A.linear 1 := by
        rw [LinearMap.map_smul, vadd_eq_add, smul_eq_mul, add_comm]
  · simpa only [TauCeti.linearInterpolate_natCast] using hA n (Nat.cast_nonneg n)

/-- Repaired sequential `ε`-affinity theorem for `ε > 0`: every secant `ε`-affine sequence `u`
admits an arithmetic sequence `a` satisfying `|u n - a n| ≤ ε` for all `n : ℕ`. -/
theorem exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq {ε : ℝ} (hε : 0 < ε)
    {u : ℕ → ℝ} (hu : IsSecantEpsAffineSeq ε u) :
    ∃ a : ℕ → ℝ, IsArithmeticSeq a ∧ ∀ n : ℕ, |u n - a n| ≤ ε :=
  exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq_nonneg hε.le hu

/-- Additive decomposition of a secant `ε`-affine sequence (`0 ≤ ε`) as `u = a + w` with `a`
arithmetic and `|w n| ≤ ε` for every `n : ℕ`. -/
theorem exists_decomposition_isArithmeticSeq_add_bdd_of_isSecantEpsAffineSeq {ε : ℝ}
    (hε : 0 ≤ ε) {u : ℕ → ℝ} (hu : IsSecantEpsAffineSeq ε u) :
    ∃ a w : ℕ → ℝ, IsArithmeticSeq a ∧ (∀ n : ℕ, |w n| ≤ ε) ∧ u = a + w := by
  obtain ⟨a, ha, hau⟩ := exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq_nonneg hε hu
  exact ⟨a, u - a, ha, hau, by ext n; simp⟩

end SecantFormulation

/-! ### 5. Formulation B — Universal-`n` pairwise increment condition and quantile coupling -/

section UniversalIncEpsFormulation

/-- Universal-`n` pairwise increment `ε`-convexity: for all `1 ≤ i < j` and *every* integer
`n ∈ [i + 1, j]`, `u i - u (i - 1) ≤ u j - u (j - 1) + ε / (n - i)`. -/
def IsUniversalIncEpsConvexSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → ∀ n : ℕ, i + 1 ≤ n → n ≤ j →
    u i - u (i - 1) ≤ u j - u (j - 1) + ε / ((n : ℝ) - (i : ℝ))

/-- Unfolding characterization of `IsUniversalIncEpsConvexSeq`. -/
theorem isUniversalIncEpsConvexSeq_def (ε : ℝ) (u : ℕ → ℝ) :
    IsUniversalIncEpsConvexSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → ∀ n : ℕ, i + 1 ≤ n → n ≤ j →
        u i - u (i - 1) ≤ u j - u (j - 1) + ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

@[simp, grind =]
theorem isUniversalIncEpsConvexSeq_iff {ε : ℝ} {u : ℕ → ℝ} :
    IsUniversalIncEpsConvexSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → ∀ n : ℕ, i + 1 ≤ n → n ≤ j →
        u i - u (i - 1) ≤ u j - u (j - 1) + ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

/-- For `0 ≤ ε`, `IsUniversalIncEpsConvexSeq ε u` is equivalent to its `n = j` endpoint case
`u i - u (i - 1) ≤ u j - u (j - 1) + ε / (j - i)` for all `1 ≤ i < j`. -/
theorem isUniversalIncEpsConvexSeq_iff_endpoint {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ} :
    IsUniversalIncEpsConvexSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
        u i - u (i - 1) ≤ u j - u (j - 1) + ε / ((j : ℝ) - (i : ℝ)) := by
  rw [isUniversalIncEpsConvexSeq_def]
  constructor
  · exact fun hu i j hi hij ↦ hu hi hij j (by omega) le_rfl
  · intro h i j hi hij n hin hnj
    have hni_pos : 0 < (n : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
    have hnj_le : (n : ℝ) - (i : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
      linarith [show (n : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hnj]
    linarith [h hi hij, div_le_div_of_nonneg_left hε hni_pos hnj_le]

/-- Every sequence satisfying `IsUniversalIncEpsConvexSeq ε u` satisfies
`IsLiteralEpsConvexSeq ε u`. -/
theorem IsUniversalIncEpsConvexSeq.isLiteralEpsConvexSeq {ε : ℝ} {u : ℕ → ℝ}
    (hu : IsUniversalIncEpsConvexSeq ε u) :
    IsLiteralEpsConvexSeq ε u :=
  fun _ _ hi hij ↦ ⟨_, le_rfl, by omega, hu hi hij _ le_rfl (by omega)⟩

/-- Universal-`n` pairwise increment `ε`-affinity: for all `1 ≤ i < j` and *every* integer
`n ∈ [i + 1, j]`, `|(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / (n - i)`. -/
def IsUniversalIncEpsAffineSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → ∀ n : ℕ, i + 1 ≤ n → n ≤ j →
    |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / ((n : ℝ) - (i : ℝ))

/-- Unfolding characterization of `IsUniversalIncEpsAffineSeq`. -/
theorem isUniversalIncEpsAffineSeq_def (ε : ℝ) (u : ℕ → ℝ) :
    IsUniversalIncEpsAffineSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → ∀ n : ℕ, i + 1 ≤ n → n ≤ j →
        |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

@[simp, grind =]
theorem isUniversalIncEpsAffineSeq_iff {ε : ℝ} {u : ℕ → ℝ} :
    IsUniversalIncEpsAffineSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → ∀ n : ℕ, i + 1 ≤ n → n ≤ j →
        |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / ((n : ℝ) - (i : ℝ)) :=
  Iff.rfl

/-- For `0 ≤ ε`, `IsUniversalIncEpsAffineSeq ε u` is equivalent to its `n = j` endpoint case
`|(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / (j - i)` for all `1 ≤ i < j`. -/
theorem isUniversalIncEpsAffineSeq_iff_endpoint {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ} :
    IsUniversalIncEpsAffineSeq ε u ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j →
        |(u i - u (i - 1)) - (u j - u (j - 1))| ≤ ε / ((j : ℝ) - (i : ℝ)) := by
  rw [isUniversalIncEpsAffineSeq_def]
  constructor
  · exact fun hu i j hi hij ↦ hu hi hij j (by omega) le_rfl
  · intro h i j hi hij n hin hnj
    have hni_pos : 0 < (n : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
    have hnj_le : (n : ℝ) - (i : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
      linarith [show (n : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hnj]
    exact (h hi hij).trans (div_le_div_of_nonneg_left hε hni_pos hnj_le)

/-- A sequence `u` satisfies `IsUniversalIncEpsAffineSeq ε u` if and only if both `u` and `-u`
satisfy `IsUniversalIncEpsConvexSeq ε`. -/
theorem isUniversalIncEpsAffineSeq_iff_isUniversalIncEpsConvexSeq_and_neg {ε : ℝ} {u : ℕ → ℝ} :
    IsUniversalIncEpsAffineSeq ε u ↔
      IsUniversalIncEpsConvexSeq ε u ∧ IsUniversalIncEpsConvexSeq ε (-u) := by
  rw [isUniversalIncEpsAffineSeq_def, isUniversalIncEpsConvexSeq_def,
    isUniversalIncEpsConvexSeq_def]
  constructor
  · intro hu
    refine ⟨fun i j hi hij n hin hnj ↦ ?_, fun i j hi hij n hin hnj ↦ ?_⟩
    · linarith [(abs_le.mp (hu hi hij n hin hnj)).2]
    · simp only [Pi.neg_apply]; linarith [(abs_le.mp (hu hi hij n hin hnj)).1]
  · rintro ⟨hu₁, hu₂⟩ i j hi hij n hin hnj
    have h₁ := hu₁ hi hij n hin hnj
    have h₂ := hu₂ hi hij n hin hnj
    simp only [Pi.neg_apply] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_range_mul_div (g : ℕ → ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range (m * n), g (k / n) = (n : ℝ) * ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    have htail : ∑ r ∈ Finset.range n, g ((m * n + r) / n) = (n : ℝ) * g m := by
      have hcongr : ∀ r ∈ Finset.range n, g ((m * n + r) / n) = g m := fun r hr ↦ by
        rw [Nat.mul_comm m n, Nat.add_comm, Nat.add_mul_div_left r m hn,
          Nat.div_eq_of_lt (Finset.mem_range.mp hr), zero_add]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [htail]; ring

private lemma sub_one_sub_div_eq {m n k : ℕ} (hm : 0 < m) (hk : k < m * n) :
    (m * n - 1 - k) / m = n - 1 - k / m := by
  let q := k / m
  let r := k % m
  have hkm : m * q + r = k := Nat.div_add_mod k m
  have hr : r < m := Nat.mod_lt k hm
  have hq : q < n := (Nat.div_lt_iff_lt_mul hm).mpr (by linarith [Nat.mul_comm m n])
  have hrew : m * n - 1 - k = (m - 1 - r) + m * (n - 1 - q) := by
    have hsum : ((m - 1 - r) + m * (n - 1 - q)) + 1 + (m * q + r) = m * n := by
      calc
        ((m - 1 - r) + m * (n - 1 - q)) + 1 + (m * q + r) =
            (m - 1 - r + r + 1) + m * (n - 1 - q) + m * q := by ring
        _ = m + m * (n - 1 - q) + m * q := by rw [show m - 1 - r + r + 1 = m by omega]
        _ = m * (n - 1 - q + q + 1) := by ring
        _ = m * n := by congr 1; omega
    omega
  rw [hrew, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega : m - 1 - r < m), zero_add]

private lemma min_le_coupling_gap {A B k : ℕ} (hA : 0 < A) (hB : 0 < B) (hk : k < A * B) :
    min A B + k / B ≤ A + k / A := by
  have hkB_lt : k / B < A := (Nat.div_lt_iff_lt_mul hB).mpr (by linarith [Nat.mul_comm A B])
  have hkA_lt : k / A < B := (Nat.div_lt_iff_lt_mul hA).mpr (by linarith [Nat.mul_comm A B])
  rcases le_total A B with hAB | hBA
  · rw [min_eq_left hAB]
    exact Nat.add_le_add_left (Nat.div_le_div_left hAB hA) A
  · rw [min_eq_right hBA]
    let k' := A * B - 1 - k
    have hk'_A : k' / A = B - 1 - k / A := sub_one_sub_div_eq hA hk
    have hk'_B : k' / B = A - 1 - k / B := by
      have h := sub_one_sub_div_eq hB (by linarith [Nat.mul_comm A B] : k < B * A)
      rwa [Nat.mul_comm B A] at h
    have hdiv' : k' / A ≤ k' / B := Nat.div_le_div_left hBA hB
    omega

/-- Discrete quantile-coupling bridge: for `0 ≤ ε`, every sequence satisfying the universal-`n`
increment condition `IsUniversalIncEpsConvexSeq ε u` is secant `ε`-convex
(`IsSecantEpsConvexSeq ε u`). -/
theorem IsUniversalIncEpsConvexSeq.isSecantEpsConvexSeq {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : IsUniversalIncEpsConvexSeq ε u) :
    IsSecantEpsConvexSeq ε u := by
  have hu_end := (isUniversalIncEpsConvexSeq_iff_endpoint hε).mp hu
  intro p q r hpq hqr
  let A := q - p
  let B := r - q
  have hA : 0 < A := by omega
  have hB : 0 < B := by omega
  have hpA : p + A = q := by omega
  have hpAB : p + A + B = r := by omega
  let m₀ : ℕ := min A B
  let M₀ : ℕ := max A B
  let d : ℕ → ℝ := fun m ↦ u (p + m + 1) - u (p + m)
  have hsum_left : ∑ k ∈ Finset.range (A * B), d (k / B) = (B : ℝ) * (u q - u p) := by
    rw [sum_range_mul_div d A hB]
    have htel := Finset.sum_range_sub (fun m ↦ u (p + m)) A
    have hd_eq : (fun i ↦ u (p + (i + 1)) - u (p + i)) = d := by
      ext i; dsimp [d]; rw [Nat.add_assoc]
    rw [hd_eq, hpA, Nat.add_zero] at htel; rw [htel]
  have hsum_right : ∑ k ∈ Finset.range (A * B), d (A + k / A) = (A : ℝ) * (u r - u q) := by
    rw [Nat.mul_comm A B, sum_range_mul_div (fun j ↦ d (A + j)) B hA]
    have htel := Finset.sum_range_sub (fun j ↦ u (p + A + j)) B
    have hd_eq : (fun j ↦ u (p + A + (j + 1)) - u (p + A + j)) = fun j ↦ d (A + j) := by
      ext j; dsimp [d]; congr 2 <;> omega
    rw [hd_eq, hpAB, Nat.add_zero, hpA] at htel; rw [htel]
  have hm₀_pos : 0 < m₀ := lt_min hA hB
  have hmin_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  have hterm : ∀ k ∈ Finset.range (A * B), d (k / B) - d (A + k / A) ≤ ε / (m₀ : ℝ) := by
    intro k hk_mem
    have hmin : m₀ + k / B ≤ A + k / A := min_le_coupling_gap hA hB (Finset.mem_range.mp hk_mem)
    let ik := p + k / B + 1
    let jk := p + A + k / A + 1
    have hnat : m₀ + ik ≤ jk := by dsimp [ik, jk]; linarith [hmin]
    have hstep := hu_end (i := ik) (j := jk) (Nat.le_add_left 1 _) (by linarith [hm₀_pos, hnat])
    have hd_i : u ik - u (ik - 1) = d (k / B) := rfl
    have hd_j : u jk - u (jk - 1) = d (A + k / A) := by dsimp [jk, d]; rw [Nat.add_assoc p A]
    have hgap : (m₀ : ℝ) ≤ (jk : ℝ) - (ik : ℝ) := by
      have hcast : ((m₀ + ik : ℕ) : ℝ) ≤ (jk : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast; linarith
    linarith [div_le_div_of_nonneg_left hε hmin_pos hgap]
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hsum_left, hsum_right, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_le
  have hAB_eq : ((A * B : ℕ) : ℝ) * (ε / (m₀ : ℝ)) = (M₀ : ℝ) * ε := by
    have hprod : ((A * B : ℕ) : ℝ) = (m₀ : ℝ) * (M₀ : ℝ) := by
      dsimp [m₀, M₀]; exact_mod_cast (min_mul_max A B).symm
    rw [hprod]; field_simp [hmin_pos.ne']
  rw [hAB_eq] at hsum_le
  have hmax_le : (M₀ : ℝ) ≤ (A : ℝ) + (B : ℝ) := by
    have hnat : M₀ ≤ A + B := max_le (Nat.le_add_right A B) (Nat.le_add_left B A)
    exact_mod_cast hnat
  have hmax_eps : (M₀ : ℝ) * ε ≤ ((A : ℝ) + (B : ℝ)) * ε := mul_le_mul_of_nonneg_right hmax_le hε
  have hA_eq : (A : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq.le
  have hB_eq : (B : ℝ) = (r : ℝ) - (q : ℝ) := Nat.cast_sub hqr.le
  rw [div_le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hpq)) (sub_pos.mpr (Nat.cast_lt.mpr hqr))]
  rw [hA_eq, hB_eq] at hsum_le hmax_eps
  linarith

/-- Stability corollary under the universal-`n` increment condition (`0 ≤ ε`): every sequence
satisfying `IsUniversalIncEpsConvexSeq ε u` admits both a slope-`ε`-convex extension `f` on `[0, ∞)`
with `f n = u n` and a convex sequence `v` with `|u n - v n| ≤ ε / 2` for all `n : ℕ`. -/
theorem exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isUniversalIncEpsConvexSeq {ε : ℝ}
    (hε : 0 ≤ ε) {u : ℕ → ℝ} (hu : IsUniversalIncEpsConvexSeq ε u) :
    (∃ f : ℝ → ℝ, IsSlopeEpsConvexOn ε (Set.Ici (0 : ℝ)) f ∧ ∀ n : ℕ, f n = u n) ∧
      (∃ v : ℕ → ℝ, IsConvexSeq v ∧ ∀ n : ℕ, |u n - v n| ≤ ε / 2) :=
  exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq_nonneg hε
    (hu.isSecantEpsConvexSeq hε)

/-- Rigidity of the universal-`n` affine condition: for `0 ≤ ε`, a sequence `u : ℕ → ℝ` satisfies
`IsUniversalIncEpsAffineSeq ε u` if and only if `u` is already an exact arithmetic sequence
(`IsArithmeticSeq u`). -/
theorem isUniversalIncEpsAffineSeq_iff_isArithmeticSeq {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ} :
    IsUniversalIncEpsAffineSeq ε u ↔ IsArithmeticSeq u := by
  rw [isUniversalIncEpsAffineSeq_iff_endpoint hε]
  constructor
  · intro hu
    have hd_const : ∀ k : ℕ, u (k + 1) - u k = u 1 - u 0 := by
      intro k
      by_contra hne
      have hpos : 0 < |(u (k + 1) - u k) - (u 1 - u 0)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * ε / |(u (k + 1) - u k) - (u 1 - u 0)|)
      let j := k + M + 2
      have h1 : |(u 1 - u 0) - (u j - u (j - 1))| ≤ ε / ((j : ℝ) - 1) := by
        simpa using hu (i := 1) (j := j) le_rfl (by omega)
      have hk : |(u (k + 1) - u k) - (u j - u (j - 1))| ≤ ε / ((j : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
        simpa only [Nat.add_sub_cancel] using hu (i := k + 1) (j := j) (by omega) (by omega)
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hb1 : |(u 1 - u 0) - (u j - u (j - 1))| ≤ ε / ((M : ℝ) + 1) :=
        h1.trans (div_le_div_of_nonneg_left hε hM1_pos (by dsimp [j]; push_cast; linarith))
      have hbk : |(u (k + 1) - u k) - (u j - u (j - 1))| ≤ ε / ((M : ℝ) + 1) :=
        hk.trans (div_le_div_of_nonneg_left hε hM1_pos (by dsimp [j]; push_cast; linarith))
      have htri : |(u (k + 1) - u k) - (u 1 - u 0)| ≤ 2 * ε / ((M : ℝ) + 1) := by
        have h1' := abs_le.mp hb1; have hk' := abs_le.mp hbk
        rw [show 2 * ε / ((M : ℝ) + 1) = ε / ((M : ℝ) + 1) + ε / ((M : ℝ) + 1) by ring]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hmul_le : |(u (k + 1) - u k) - (u 1 - u 0)| * ((M : ℝ) + 1) ≤ 2 * ε :=
        (le_div_iff₀ hM1_pos).mp htri
      have hmul_gt : 2 * ε < (M : ℝ) * |(u (k + 1) - u k) - (u 1 - u 0)| :=
        (div_lt_iff₀ hpos).mp hM
      nlinarith
    rw [isArithmeticSeq_iff_eq_add_mul_sub]
    intro n
    induction n with
    | zero => simp
    | succ n ih => have hstep := hd_const n; push_cast; linarith
  · intro ha i j hi hij
    obtain ⟨a, d, h⟩ := isArithmeticSeq_iff.mp ha
    have hdi : u i - u (i - 1) = d := by rw [h i, h (i - 1), Nat.cast_sub hi, Nat.cast_one]; ring
    have hdj : u j - u (j - 1) = d := by
      rw [h j, h (j - 1), Nat.cast_sub (hi.trans hij.le), Nat.cast_one]; ring
    rw [hdi, hdj, sub_self, abs_zero]
    exact div_nonneg hε (sub_pos.mpr (Nat.cast_lt.mpr hij)).le

/-- Every sequence satisfying `IsUniversalIncEpsAffineSeq ε u` (`0 ≤ ε`) admits an arithmetic
`ε`-approximant (in fact `u` itself). -/
theorem exists_isArithmeticSeq_abs_sub_le_of_isUniversalIncEpsAffineSeq {ε : ℝ} (hε : 0 ≤ ε)
    {u : ℕ → ℝ} (hu : IsUniversalIncEpsAffineSeq ε u) :
    ∃ a : ℕ → ℝ, IsArithmeticSeq a ∧ ∀ n : ℕ, |u n - a n| ≤ ε :=
  ⟨u, (isUniversalIncEpsAffineSeq_iff_isArithmeticSeq hε).mp hu, fun n ↦ by simp [hε]⟩

end UniversalIncEpsFormulation

/-! ### 6. Intended-domain non-vacuity witnesses -/

section Witnesses

/-- Non-convex witness for `IsUniversalIncEpsConvexSeq`: for every `ε > 0`, the perturbed quadratic
sequence `u n := (ε / 4) * n ^ 2 + (if n = 1 then ε / 2 else 0)` satisfies
`IsUniversalIncEpsConvexSeq ε u` (hence also `IsSecantEpsConvexSeq ε u` and
`IsLiteralEpsConvexSeq ε u`), while being strictly non-convex (`¬ IsConvexSeq u`) and
non-arithmetic (`¬ IsArithmeticSeq u`). -/
theorem nonConvex_isUniversalIncEpsConvexSeq_witness {ε : ℝ} (hε : 0 < ε) :
    let u : ℕ → ℝ := fun n ↦ (ε / 4) * (n : ℝ) ^ 2 + (if n = 1 then ε / 2 else 0)
    IsUniversalIncEpsConvexSeq ε u ∧ IsSecantEpsConvexSeq ε u ∧ IsLiteralEpsConvexSeq ε u ∧
      ¬ IsConvexSeq u ∧ ¬ IsArithmeticSeq u := by
  intro u
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 3 * ε / 4 := by
    simp only [u, Nat.cast_one, ↓reduceIte]; ring
  have hu2 : u 2 = ε := by
    simp only [u, Nat.cast_ofNat, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]; ring
  have hd1 : u 1 - u 0 = 3 * ε / 4 := by rw [hu1, hu0]; ring
  have hd2 : u 2 - u 1 = ε / 4 := by rw [hu2, hu1]; ring
  have hdk : ∀ k : ℕ, 3 ≤ k → u k - u (k - 1) = (ε / 4) * (2 * (k : ℝ) - 1) := by
    intro k hk
    have hk1 : k ≠ 1 := by omega
    have hk2 : k - 1 ≠ 1 := by omega
    simp only [u, hk1, hk2, ↓reduceIte, add_zero]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have huniv : IsUniversalIncEpsConvexSeq ε u := by
    rw [isUniversalIncEpsConvexSeq_iff_endpoint hε.le]
    intro i j hi hij
    have heps_nn : 0 ≤ ε / ((j : ℝ) - (i : ℝ)) :=
      div_nonneg hε.le (sub_pos.mpr (Nat.cast_lt.mpr hij)).le
    rcases eq_or_lt_of_le hi with rfl | hi2
    · rcases eq_or_lt_of_le (show 2 ≤ j by omega) with rfl | hj2
      · rw [hd1, hd2, show ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = 1 by push_cast; ring, div_one]
        linarith
      · have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
        rw [hd1, hdk j (by omega)]; nlinarith
    · rcases eq_or_lt_of_le (show 2 ≤ i by omega) with rfl | hi3
      · have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
        rw [hd2, hdk j (by omega)]; nlinarith
      · have hij_r : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        rw [hdk i (by omega), hdk j (by omega)]; nlinarith
  have hnot_conv : ¬ IsConvexSeq u := by
    intro hc
    have h1 := (isConvexSeq_iff.mp hc) 1 le_rfl
    rw [Nat.sub_self, hu0, hu1, hu2] at h1; linarith
  exact ⟨huniv, huniv.isSecantEpsConvexSeq hε.le, huniv.isLiteralEpsConvexSeq, hnot_conv,
    fun ha ↦ hnot_conv (isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq.mp ha).1⟩

/-- Non-arithmetic witness for `IsSecantEpsAffineSeq`: for every `ε > 0`, the parity-perturbed
linear sequence `u n := 2 * n + (if n % 2 = 0 then 0 else ε / 2)` satisfies
`IsSecantEpsAffineSeq ε u` (and `IsSecantEpsConvexSeq ε u`), while being neither convex
(`¬ IsConvexSeq u`), nor concave (`¬ IsConcaveSeq u`), nor arithmetic (`¬ IsArithmeticSeq u`). -/
theorem nonArithmetic_isSecantEpsAffineSeq_witness {ε : ℝ} (hε : 0 < ε) :
    let u : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) + (if n % 2 = 0 then 0 else ε / 2)
    IsSecantEpsAffineSeq ε u ∧ ¬ IsConvexSeq u ∧ ¬ IsConcaveSeq u ∧ ¬ IsArithmeticSeq u := by
  intro u
  let a : ℕ → ℝ := fun n ↦ 0 + (n : ℝ) * 2
  have ha_conv : IsConvexSeq a :=
    (isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq.mp (isArithmeticSeq_affine 0 2)).1
  have hna_conv : IsConvexSeq (-a) :=
    isConcaveSeq_iff_isConvexSeq_neg.mp
      (isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq.mp (isArithmeticSeq_affine 0 2)).2
  have hbd : ∀ n : ℕ, |u n - a n| ≤ ε / 2 := by
    intro n
    rw [show u n - a n = if n % 2 = 0 then 0 else ε / 2 by dsimp [u, a]; ring]
    split_ifs
    · simp only [abs_zero]; exact (half_pos hε).le
    · rw [abs_of_pos (half_pos hε)]
  have hu_sec : IsSecantEpsConvexSeq ε u :=
    (isSecantEpsConvexSeq_iff_exists_isConvexSeq_abs_sub_le_half hε.le).mpr ⟨a, ha_conv, hbd⟩
  have hnu_sec : IsSecantEpsConvexSeq ε (-u) := by
    refine (isSecantEpsConvexSeq_iff_exists_isConvexSeq_abs_sub_le_half hε.le).mpr
      ⟨-a, hna_conv, fun n ↦ ?_⟩
    simp only [Pi.neg_apply]
    rw [show -u n - -a n = -(u n - a n) by ring, abs_neg]
    exact hbd n
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 2 + ε / 2 := by simp [u]
  have hu2 : u 2 = 4 := by
    simp only [u, Nat.cast_ofNat, (by decide : 2 % 2 = 0), ↓reduceIte]; ring
  have hu3 : u 3 = 6 + ε / 2 := by
    simp only [u, Nat.cast_ofNat, (by decide : ¬(3 % 2 = 0)), ↓reduceIte]; ring
  have hnot_conv : ¬ IsConvexSeq u := by
    intro hc
    have h1 := isConvexSeq_iff_succ.mp hc 0
    rw [hu0, hu1, hu2] at h1; linarith
  have hnot_conc : ¬ IsConcaveSeq u := by
    intro hc
    have h2 := isConcaveSeq_iff_succ.mp hc 1
    rw [hu1, hu2, hu3] at h2; linarith
  exact ⟨⟨hu_sec, hnu_sec⟩, hnot_conv, hnot_conc,
    fun ha ↦ hnot_conv (isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq.mp ha).1⟩

end Witnesses

end Papers.arxiv_2406_15380
