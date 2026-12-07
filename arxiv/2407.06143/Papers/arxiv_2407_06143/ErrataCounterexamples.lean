module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Robert Burlacu, Alexander
   Martin, "Parabolic Approximation & Relaxation for MINLP", arXiv:2407.06143 (v2),
   https://arxiv.org/abs/2407.06143. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06143.Defs
public import Papers.arxiv_2407_06143.MipCorrectness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancy Counterexamples

Self-contained Lean 4 counterexamples on genuine `BoxIntegral.Box`, `Paraboloid`, and `ℝ`-valued
`l1LipschitzOn` carriers certifying four mathematical discrepancies in `arXiv:2407.06143v2`,
under standard Lean axioms:

1. **Boundary-slope omission in raw `(5d)`** (`approximation.tex:97-99, 208-212, 225`):
   explicit zero-objective solution `(p, s, v)` on `D = [0, 1/3]` with non-constant
   `f x = x 0 / 2` (`L = 1`), `ε = 1`, `δ = 1 / 2`, `ν = 1 / 4`, `C = 12`, `Δt = ![1 / 3]`,
   `mt = ![1]`, `Δd = ![1 / 36]`, `md = ![12]`, `K = 2`, `M₁ = 10`, `M₂ = 12`, satisfying all
   standing assumptions, discretization bounds `(2)` and `(3)`, `IsApproxMipFeasibleRaw`, and
   `approxMipObjective = 0`, yet failing condition `(C1)` (`¬ IsEpsBelowApprox`) at `![1 / 6]`.
2. **Grid cardinality off-by-one** (`approximation.tex:130`): on `D = [0, 1]`, `Δ = 1 / 2`,
   `m = ![2]`, the closed grid `gridFinset` has cardinality `3`, whereas `∏ i, ⌈(b_i - a_i)/Δ⌉`
   equals `2`, and no `2`-element family can cover all points of `gridSet`.
3. **Upper-boundary sub-box integral scope `(5f)`/`(5k)`** (`approximation.tex:101, 106` and
   `appendix.tex:82`): on `D = [0, 1]`, with `L = 1`, `ε = 12`, `δ = 6`, `ν = 1 / 4`, `C = 2`,
   `Δ = 1`, `m = ![1]`, `K = 2` (satisfying `(2)`, `(3)`, and `thm:upper-bound-K`), globally
   continuous non-constant `f x = x 0 - 20 * max 0 (x 0 - 1)`, and `existenceParaboloid` family
   `p`, the upper-boundary point `d₀ = ![1] ∈ gridSet` generates `subBox d₀ Δd = [1, 2] ⊄ D.Icc`
   with positive integrals `19 / 6` and `37 / 6`, so `v = 0` solves the repaired MIP at zero
   objective yet violates raw `(5f)`.
4. **Practice algorithm shift sign `min` vs `max`** (`method.tex:91`, `alg:practice-para`): on
   `D = [0, 1]`, with the exact same valid MIP parameters (`L = 1`, `ε = 12`, `δ = 6`,
   `ν = 1 / 4`, `C = 2`, `Δ = 1`, `m = ![1]`, `K = 2`), non-constant `f x = x 0`, and
   `existenceParaboloid` solution `(p, s, 0)` (zero-objective feasible for `(5)`), minimizing
   `p l - f` yields `c 0 = -8 ≤ 0` and `c 1 = -6 ≤ 0`, so shifting by `-c` passes `(C1)` (`D`-bound)
   yet violates `(C2)` (`IsOneSidedUnderestimator`) at `![0]`.

## Main declarations

- `Papers.arxiv_2407_06143.err1Box`, `err1Fun`, `err1Paraboloid`, `err1Assign`, `err1Slack`,
  `err1_isApproxMipFeasibleRaw`, `err1_approxMipObjective_eq_zero`,
  `err1_not_isEpsBelowApprox`, `raw_5d_not_epsBelowApprox`.
- `Papers.arxiv_2407_06143.err2Box`, `gridFinset_card_ne_ceil_prod`,
  `gridSet_not_covered_by_two_points`.
- `Papers.arxiv_2407_06143.err3Box`, `err3Fun`, `err3Paraboloid`, `err3Assign`,
  `err3_boundary_subBox_integral_eq`, `err3_zero_slack_repaired_feasible_but_raw_infeasible`.
- `Papers.arxiv_2407_06143.err4Box`, `err4Fun`, `err4Paraboloid`, `err4Assign`,
  `err4_min_shift_violates_C2`, `err4_max_shift_satisfies_C2`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06143

open MeasureTheory Set
open scoped NNReal

/-! ### Erratum 1: Boundary-Slope Omission in Raw `(5d)` -/

/-- One-dimensional domain `[0, 1/3]` for the raw neighbor-slope counterexample. -/
noncomputable def err1Box : BoxIntegral.Box (Fin 1) :=
  ⟨![0], ![1 / 3], fun i ↦ by fin_cases i; norm_num⟩

/-- Non-constant linear objective `x ↦ x 0 / 2` for the raw neighbor-slope counterexample. -/
noncomputable def err1Fun (x : Fin 1 → ℝ) : ℝ := x 0 / 2

/-- Pair of convex paraboloids attaining `f - δ` at `![0]` and `![1/3]` with zero slope at
the opposite grid neighbor. -/
noncomputable def err1Paraboloid : Fin 2 → Paraboloid 1 :=
  fun l ↦ if l = 0 then ⟨![18], ![-12], -1 / 2⟩ else ⟨![18], ![0], -7 / 3⟩

/-- Active-grid binary indicator assigning paraboloid `0` to `![0]` and `1` to `![1/3]`. -/
noncomputable def err1Assign (l : Fin 2) (t : Fin 1 → ℝ) : ℝ := by
  classical
  exact if l = 0 then (if t = ![0] then 1 else 0) else (if t = ![1 / 3] then 1 else 0)

/-- Nonnegative integral slack matching zero on half-open sub-boxes and exact integral violation
excess on upper-boundary grid points. -/
noncomputable def err1Slack (l : Fin 2) (d : Fin 1 → ℝ) : ℝ := by
  classical
  exact if d ∈ gridHalfOpenSet err1Box ![1 / 36] ![12] then 0
  else max 0 (∫ x in subBox d ![1 / 36], err1Paraboloid l x - (err1Fun x - (1 / 4 : ℝ) * 1))

lemma err1Fun_def (x : Fin 1 → ℝ) : err1Fun x = x 0 / 2 := rfl

lemma err1Paraboloid_zero_apply (x : Fin 1 → ℝ) :
    err1Paraboloid 0 x = 18 * (x 0) ^ 2 - 12 * x 0 - 1 / 2 := by
  rw [Paraboloid.apply_eq]
  simp only [err1Paraboloid, ↓reduceIte, Fin.sum_univ_one, Matrix.cons_val_zero]
  ring

lemma err1Paraboloid_one_apply (x : Fin 1 → ℝ) :
    err1Paraboloid 1 x = 18 * (x 0) ^ 2 - 7 / 3 := by
  rw [Paraboloid.apply_eq]
  simp only [err1Paraboloid, one_ne_zero, ↓reduceIte, Fin.sum_univ_one, Matrix.cons_val_zero]
  ring

lemma err1Paraboloid_zero_partialDeriv (x : Fin 1 → ℝ) :
    (err1Paraboloid 0).partialDeriv 0 x = 36 * x 0 - 12 := by
  rw [Paraboloid.partialDeriv_def]
  simp only [err1Paraboloid, ↓reduceIte, Matrix.cons_val_zero]
  ring

lemma err1Paraboloid_one_partialDeriv (x : Fin 1 → ℝ) :
    (err1Paraboloid 1).partialDeriv 0 x = 36 * x 0 := by
  rw [Paraboloid.partialDeriv_def]
  simp only [err1Paraboloid, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
  ring

private lemma err1Assign_zero_at_zero : err1Assign 0 ![0] = 1 := by
  dsimp only [err1Assign]
  rw [ite_eq_left_iff.mpr (by decide)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma err1Assign_zero_at_oneThird : err1Assign 0 ![1 / 3] = 0 := by
  dsimp only [err1Assign]
  rw [ite_eq_left_iff.mpr (by decide)]
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  have h0 := congr_fun h 0
  norm_num at h0

private lemma err1Assign_one_at_zero : err1Assign 1 ![0] = 0 := by
  dsimp only [err1Assign]
  rw [ite_eq_right_iff.mpr (by decide)]
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  have h0 := congr_fun h 0
  norm_num at h0

private lemma err1Assign_one_at_oneThird : err1Assign 1 ![1 / 3] = 1 := by
  dsimp only [err1Assign]
  rw [ite_eq_right_iff.mpr (by decide)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma err1Assign_isBinary (l : Fin 2) (t : Fin 1 → ℝ) :
    Optimization.IsBinary (err1Assign l t) := by
  classical
  dsimp only [err1Assign]
  split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero;
    exact Optimization.isBinary_one; exact Optimization.isBinary_zero]

private lemma err1Slack_eq_zero_of_mem {l : Fin 2} {d : Fin 1 → ℝ}
    (hd : d ∈ gridHalfOpenSet err1Box ![1 / 36] ![12]) : err1Slack l d = 0 := by
  classical
  dsimp only [err1Slack]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hd h

private lemma err1Slack_eq_max_of_not_mem {l : Fin 2} {d : Fin 1 → ℝ}
    (hd : d ∉ gridHalfOpenSet err1Box ![1 / 36] ![12]) :
    err1Slack l d =
      max 0 (∫ x in subBox d ![1 / 36], err1Paraboloid l x - (err1Fun x - (1 / 4 : ℝ) * 1)) := by
  classical
  dsimp only [err1Slack]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hd

private lemma err1Slack_nonneg (l : Fin 2) (d : Fin 1 → ℝ) : 0 ≤ err1Slack l d := by
  classical
  dsimp only [err1Slack]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- `err1Fun` is non-constant and `1`-Lipschitz wrt the `ℓ¹`-norm on `err1Box`. -/
theorem err1Fun_l1LipschitzOn :
    err1Fun ![0] ≠ err1Fun ![1 / 3] ∧
      l1LipschitzOn (1 : ℝ≥0) err1Fun (BoxIntegral.Box.Icc err1Box) := by
  refine ⟨by norm_num [err1Fun_def], ?_⟩
  rw [l1LipschitzOn_iff]
  intro x _ y _
  rw [err1Fun_def, err1Fun_def, l1Norm_def, Fin.sum_univ_one, Pi.sub_apply]
  simp only [NNReal.coe_one, one_mul]
  rw [← sub_div, abs_div]
  norm_num

private lemma err1_gridSet_t_iff {t : Fin 1 → ℝ} :
    t ∈ gridSet err1Box.lower ![1 / 3] ![1] ↔ t = ![0] ∨ t = ![1 / 3] := by
  rw [mem_gridSet_iff]
  constructor
  · intro ht
    obtain ⟨k, hk, hkt⟩ := ht 0
    simp only [Matrix.cons_val_zero] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left
      ext i
      obtain rfl := Subsingleton.elim i 0
      norm_num [err1Box] at hkt ⊢
      exact hkt
    · right
      ext i
      obtain rfl := Subsingleton.elim i 0
      norm_num [err1Box] at hkt ⊢
      exact hkt
  · intro ht i
    obtain rfl := Subsingleton.elim i 0
    rcases ht with rfl | rfl
    · exact ⟨0, Nat.zero_le _, by norm_num [err1Box]⟩
    · exact ⟨1, le_rfl, by norm_num [err1Box]⟩

private lemma err1_neighbor_zero {t' : Fin 1 → ℝ}
    (ht' : t' ∈ neighborSet err1Box.lower ![1 / 3] ![1] ![0]) : t' = ![1 / 3] := by
  rw [mem_neighborSet_iff] at ht'
  obtain ⟨ht'_grid, u, hu, rfl⟩ := ht'
  rcases err1_gridSet_t_iff.mp ht'_grid with h0 | h1
  · have hval := congr_fun h0 0
    rcases hu 0 with hm | hp
    · norm_num [hm] at hval
    · norm_num [hp] at hval
  · exact h1

private lemma err1_neighbor_oneThird {t' : Fin 1 → ℝ}
    (ht' : t' ∈ neighborSet err1Box.lower ![1 / 3] ![1] ![1 / 3]) : t' = ![0] := by
  rw [mem_neighborSet_iff] at ht'
  obtain ⟨ht'_grid, u, hu, rfl⟩ := ht'
  rcases err1_gridSet_t_iff.mp ht'_grid with h0 | h1
  · exact h0
  · have hval := congr_fun h1 0
    rcases hu 0 with hm | hp
    · norm_num [hm] at hval
    · norm_num [hp] at hval

private lemma err1_le_sub_nu_eps (l : Fin 2) (x : Fin 1 → ℝ)
    (hx : x ∈ BoxIntegral.Box.Icc err1Box) :
    err1Paraboloid l x ≤ err1Fun x - (1 / 4 : ℝ) * 1 := by
  rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hx
  have hx0 : 0 ≤ x 0 := by simpa [err1Box] using hx.1 0
  have hx1 : x 0 ≤ 1 / 3 := by simpa [err1Box] using hx.2 0
  rw [err1Fun_def]
  by_cases hl : l = 0
  · subst hl
    rw [err1Paraboloid_zero_apply]
    nlinarith
  · have hl1 : l = 1 := by omega
    subst hl1
    rw [err1Paraboloid_one_apply]
    nlinarith

private lemma err1_deltaD_pos : ∀ i : Fin 1, (0 : ℝ) < (![1 / 36] : Fin 1 → ℝ) i := by
  intro i; obtain rfl := Subsingleton.elim i 0; norm_num

private lemma err1_md_eq : ∀ i : Fin 1,
    err1Box.upper i - err1Box.lower i =
      ((![12] : Fin 1 → ℕ) i : ℝ) * (![1 / 36] : Fin 1 → ℝ) i := by
  intro i; obtain rfl := Subsingleton.elim i 0; norm_num [err1Box]

/-- The counterexample tuple satisfies every constraint of raw MIP feasibility on `err1Box`. -/
theorem err1_isApproxMipFeasibleRaw :
    IsApproxMipFeasibleRaw err1Box err1Fun 1 1 (1 / 2) (1 / 4) 12 ![1 / 3] ![1 / 36] ![1] ![12]
      10 12 err1Paraboloid err1Assign err1Slack := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l t ht
    rcases err1_gridSet_t_iff.mp ht with rfl | rfl <;> (by_cases hl : l = 0)
    · subst hl; rw [err1Assign_zero_at_zero, err1Paraboloid_zero_apply, err1Fun_def]; norm_num
    · have hl1 : l = 1 := by omega
      subst hl1; rw [err1Assign_one_at_zero, err1Paraboloid_one_apply, err1Fun_def]; norm_num
    · subst hl
      rw [err1Assign_zero_at_oneThird, err1Paraboloid_zero_apply, err1Fun_def]; norm_num
    · have hl1 : l = 1 := by omega
      subst hl1
      rw [err1Assign_one_at_oneThird, err1Paraboloid_one_apply, err1Fun_def]; norm_num
  · intro t ht
    rw [Fin.sum_univ_two]
    rcases err1_gridSet_t_iff.mp ht with rfl | rfl
    · rw [err1Assign_zero_at_zero, err1Assign_one_at_zero]; norm_num
    · rw [err1Assign_zero_at_oneThird, err1Assign_one_at_oneThird]; norm_num
  · intro l i t ht t' ht'
    obtain rfl := Subsingleton.elim i 0
    rcases err1_gridSet_t_iff.mp ht with rfl | rfl
    · have ht'_eq := err1_neighbor_zero ht'
      subst ht'_eq
      by_cases hl : l = 0
      · subst hl; rw [err1Assign_zero_at_zero, err1Paraboloid_zero_partialDeriv]; norm_num
      · have hl1 : l = 1 := by omega
        subst hl1; rw [err1Assign_one_at_zero, err1Paraboloid_one_partialDeriv]; norm_num
    · have ht'_eq := err1_neighbor_oneThird ht'
      subst ht'_eq
      by_cases hl : l = 0
      · subst hl; rw [err1Assign_zero_at_oneThird, err1Paraboloid_zero_partialDeriv]; norm_num
      · have hl1 : l = 1 := by omega
        subst hl1; rw [err1Assign_one_at_oneThird, err1Paraboloid_one_partialDeriv]; norm_num
  · intro l d hd
    exact err1_le_sub_nu_eps l d (gridSet_subset_Icc err1_deltaD_pos err1_md_eq hd)
  · intro l d _hd
    by_cases hd_half : d ∈ gridHalfOpenSet err1Box ![1 / 36] ![12]
    · rw [err1Slack_eq_zero_of_mem hd_half]
      refine MeasureTheory.setIntegral_nonpos measurableSet_Icc fun x hx ↦ ?_
      exact sub_nonpos.mpr
        (err1_le_sub_nu_eps l x (subBox_subset_Icc err1_deltaD_pos err1_md_eq hd_half hx))
    · rw [err1Slack_eq_max_of_not_mem hd_half]
      exact le_max_right _ _
  · intro l i
    obtain rfl := Subsingleton.elim i 0
    by_cases hl : l = 0
    · subst hl; rw [err1Paraboloid_zero_partialDeriv]; norm_num [err1Box]
    · have hl1 : l = 1 := by omega
      subst hl1; rw [err1Paraboloid_one_partialDeriv]; norm_num [err1Box]
  · intro l i
    obtain rfl := Subsingleton.elim i 0
    by_cases hl : l = 0
    · subst hl; rw [err1Paraboloid_zero_partialDeriv]; norm_num [err1Box]
    · have hl1 : l = 1 := by omega
      subst hl1; rw [err1Paraboloid_one_partialDeriv]; norm_num [err1Box]
  · intro l t _
    exact err1Assign_isBinary l t
  · intro l d _
    exact err1Slack_nonneg l d

/-- The counterexample tuple achieves objective value zero in the approximation MIP. -/
theorem err1_approxMipObjective_eq_zero :
    approxMipObjective err1Box ![1 / 36] ![12] err1Slack = 0 := by
  change ∑ l : Fin 2, ∑ d ∈ gridHalfOpenFinset err1Box ![1 / 36] ![12], err1Slack l d = 0
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun d hd ↦ ?_
  exact err1Slack_eq_zero_of_mem ((mem_gridHalfOpenFinset_iff err1_deltaD_pos err1_md_eq).mp hd)

/-- The counterexample paraboloids fail the global `ε`-below condition `(C1)` at the midpoint
`![1 / 6]`. -/
theorem err1_not_isEpsBelowApprox :
    ¬ IsEpsBelowApprox err1Paraboloid err1Fun (BoxIntegral.Box.Icc err1Box) 1 := by
  intro hc1
  have hmem : (![1 / 6] : Fin 1 → ℝ) ∈ BoxIntegral.Box.Icc err1Box := by
    rw [BoxIntegral.Box.Icc_def, Set.mem_Icc]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> obtain rfl := Subsingleton.elim i 0 <;>
      norm_num [err1Box]
  rw [isEpsBelowApprox_iff_exists] at hc1
  obtain ⟨l, hl⟩ := hc1 ![1 / 6] hmem
  by_cases hl0 : l = 0
  · subst hl0; rw [err1Paraboloid_zero_apply, err1Fun_def] at hl; norm_num at hl
  · have hl1 : l = 1 := by omega
    subst hl1; rw [err1Paraboloid_one_apply, err1Fun_def] at hl; norm_num at hl

/-- Full counterexample to raw `(5d)`: there exists a tuple satisfying every standing Lipschitz
assumption, both discretization bounds, zero MIP objective, and all raw MIP constraints whose
paraboloids nonetheless violate `(C1)` (and hence fail repaired MIP feasibility). -/
theorem raw_5d_not_epsBelowApprox :
    ∃ (D : BoxIntegral.Box (Fin 1)) (f : (Fin 1 → ℝ) → ℝ) (L : ℝ≥0)
      (ε δ ν C : ℝ) (Δt Δd : Fin 1 → ℝ) (mt md : Fin 1 → ℕ)
      (M₁ M₂ : ℝ) (p : Fin 2 → Paraboloid 1) (s v : Fin 2 → (Fin 1 → ℝ) → ℝ),
      f ![0] ≠ f ![1 / 3] ∧
      0 < (L : ℝ) ∧ l1LipschitzOn L f (BoxIntegral.Box.Icc D) ∧
      0 < δ ∧ δ < ε ∧ ν = δ / (2 * ε) ∧ (L : ℝ) ≤ C ∧
      (∀ i, 0 < Δt i) ∧ (∀ i, D.upper i - D.lower i = (mt i : ℝ) * Δt i) ∧
      ∑ i, Δt i ≤ ((1 : ℝ) + 1) / (1 : ℝ) * ((ε - δ) / (3 * (L : ℝ))) ∧
      (∀ i, 0 < Δd i) ∧ (∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i) ∧
      (∀ i, Δd i ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (1 : ℝ) * (C + (L : ℝ)))) ∧
      2 = (gridFinset D.lower Δt mt).card ∧
      IsApproxMipFeasibleRaw D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ p s v ∧
      approxMipObjective D Δd md v = 0 ∧
      ¬ IsEpsBelowApprox p f (BoxIntegral.Box.Icc D) ε ∧
      ¬ IsApproxMipFeasible D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ p s v := by
  have hL : (0 : ℝ) < ((1 : ℝ≥0) : ℝ) := by norm_num
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hΔt_pos : ∀ i : Fin 1, (0 : ℝ) < (![1 / 3] : Fin 1 → ℝ) i := by
    intro i; obtain rfl := Subsingleton.elim i 0; norm_num
  have hmt : ∀ i : Fin 1,
      err1Box.upper i - err1Box.lower i =
        ((![1] : Fin 1 → ℕ) i : ℝ) * (![1 / 3] : Fin 1 → ℝ) i := by
    intro i; obtain rfl := Subsingleton.elim i 0; norm_num [err1Box]
  have hΔt_sum : ∑ i : Fin 1, (![1 / 3] : Fin 1 → ℝ) i ≤
      ((1 : ℝ) + 1) / (1 : ℝ) * ((1 - 1 / 2) / (3 * ((1 : ℝ≥0) : ℝ))) := by
    norm_num [Fin.sum_univ_one]
  have hΔd_bd : ∀ i : Fin 1, (![1 / 36] : Fin 1 → ℝ) i ≤
      2 * (1 / 4 : ℝ) * 1 / ((Real.sqrt 3 - 1) * (1 : ℝ) * (12 + ((1 : ℝ≥0) : ℝ))) := by
    intro i
    obtain rfl := Subsingleton.elim i 0
    have hden_pos : 0 < (Real.sqrt 3 - 1) * (1 : ℝ) * (12 + ((1 : ℝ≥0) : ℝ)) := by
      have h1 : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hsqrt_gt
      positivity
    rw [le_div_iff₀ hden_pos]
    norm_num
    linarith
  have hcard : 2 = (gridFinset err1Box.lower ![1 / 3] ![1]).card := by
    rw [card_gridFinset (fun i ↦ (hΔt_pos i).ne'), Fin.prod_univ_one]
    norm_num
  have hnot_rep : ¬ IsApproxMipFeasible err1Box err1Fun 1 1 (1 / 2) (1 / 4) 12
      ![1 / 3] ![1 / 36] ![1] ![12] 10 12 err1Paraboloid err1Assign err1Slack := by
    intro hrep
    exact err1_not_isEpsBelowApprox (isEpsBelowApprox_of_isApproxMipFeasible
      hL err1Fun_l1LipschitzOn.2 hΔt_pos hmt (by simpa using hΔt_sum) hrep)
  exact ⟨err1Box, err1Fun, 1, 1, 1 / 2, 1 / 4, 12, ![1 / 3], ![1 / 36], ![1], ![12], 10, 12,
    err1Paraboloid, err1Assign, err1Slack, err1Fun_l1LipschitzOn.1, hL,
    err1Fun_l1LipschitzOn.2, by norm_num, by norm_num, by norm_num, by norm_num, hΔt_pos, hmt,
    hΔt_sum, err1_deltaD_pos, err1_md_eq, hΔd_bd, hcard, err1_isApproxMipFeasibleRaw,
    err1_approxMipObjective_eq_zero, err1_not_isEpsBelowApprox, hnot_rep⟩

/-! ### Erratum 2: Grid Cardinality Off-By-One -/

/-- Unit interval box `[0, 1]` used for the grid-cardinality counterexample. -/
noncomputable def err2Box : BoxIntegral.Box (Fin 1) :=
  ⟨![0], ![1], fun i ↦ by fin_cases i; norm_num⟩

/-- On `[0, 1]` with `Δ = 1 / 2` and `m = ![2]`, `gridFinset` has cardinality `3` rather than
`∏ i, ⌈(b_i - a_i) / Δ⌉ = 2`. -/
theorem gridFinset_card_ne_ceil_prod :
    (∀ i : Fin 1,
      err2Box.upper i - err2Box.lower i = ((![2] : Fin 1 → ℕ) i : ℝ) * (1 / 2 : ℝ)) ∧
    (gridFinset err2Box.lower (fun _ ↦ (1 / 2 : ℝ)) ![2]).card = 3 ∧
    (∏ i : Fin 1, Nat.ceil ((err2Box.upper i - err2Box.lower i) / (1 / 2 : ℝ))) = 2 ∧
    (gridFinset err2Box.lower (fun _ ↦ (1 / 2 : ℝ)) ![2]).card ≠
      ∏ i : Fin 1, Nat.ceil ((err2Box.upper i - err2Box.lower i) / (1 / 2 : ℝ)) := by
  have hm : ∀ i : Fin 1,
      err2Box.upper i - err2Box.lower i = ((![2] : Fin 1 → ℕ) i : ℝ) * (1 / 2 : ℝ) := by
    intro i; obtain rfl := Subsingleton.elim i 0; norm_num [err2Box]
  have hcard : (gridFinset err2Box.lower (fun _ ↦ (1 / 2 : ℝ)) ![2]).card = 3 := by
    rw [card_gridFinset (fun _ ↦ by norm_num), Fin.prod_univ_one]
    norm_num
  have hceil :
      (∏ i : Fin 1, Nat.ceil ((err2Box.upper i - err2Box.lower i) / (1 / 2 : ℝ))) = 2 := by
    rw [Fin.prod_univ_one]
    have hval : (err2Box.upper 0 - err2Box.lower 0) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by
      norm_num [err2Box]
    rw [hval, Nat.ceil_natCast]
  refine ⟨hm, hcard, hceil, ?_⟩
  omega

/-- No `2`-element family of centers covers the `3`-point discretization grid on `[0, 1]`. -/
theorem gridSet_not_covered_by_two_points :
    ¬ ∃ g : Fin 2 → Fin 1 → ℝ,
      gridSet err2Box.lower (fun _ ↦ (1 / 2 : ℝ)) ![2] ⊆ Set.range g := by
  classical
  rintro ⟨g, hg⟩
  have hsub :
      gridFinset err2Box.lower (fun _ ↦ (1 / 2 : ℝ)) ![2] ⊆ Finset.univ.image g := by
    intro t ht
    obtain ⟨l, rfl⟩ := hg (mem_gridFinset_iff.mp ht)
    exact Finset.mem_image_of_mem g (Finset.mem_univ l)
  have hle : (gridFinset err2Box.lower (fun _ ↦ (1 / 2 : ℝ)) ![2]).card ≤
      (Finset.univ.image g).card := Finset.card_le_card hsub
  have himg : (Finset.univ.image g).card ≤ 2 :=
    (Finset.card_image_le).trans (by simp)
  have hcard := gridFinset_card_ne_ceil_prod.2.1
  omega

/-! ### Erratum 3: Upper-Boundary Sub-Box Integral Scope `(5f)`/`(5k)` -/

/-- Unit interval box `[0, 1]` for the upper-boundary sub-box integral counterexample. -/
noncomputable def err3Box : BoxIntegral.Box (Fin 1) :=
  ⟨![0], ![1], fun i ↦ by fin_cases i; norm_num⟩

/-- Globally continuous piecewise-linear function `x ↦ x 0 - 20 * max 0 (x 0 - 1)`, equal to the
non-constant linear function `x ↦ x 0` on `[0, 1]`. -/
noncomputable def err3Fun (x : Fin 1 → ℝ) : ℝ := x 0 - 20 * max 0 (x 0 - 1)

/-- Grid-centered `existenceParaboloid` family for `err3Fun` with `L = 1`, `Δ = 1`, `δ = 6`. -/
noncomputable def err3Paraboloid : Fin 2 → Paraboloid 1 :=
  fun l ↦ existenceParaboloid err3Fun 1 1 6 (if l = 0 then ![0] else ![1])

/-- Binary grid-assignment indicator pairing paraboloid `0` with `![0]` and `1` with `![1]`. -/
noncomputable def err3Assign (l : Fin 2) (t : Fin 1 → ℝ) : ℝ := by
  classical
  exact if l = 0 then (if t = ![0] then 1 else 0) else (if t = ![1] then 1 else 0)

lemma err3Fun_continuous : Continuous err3Fun :=
  (continuous_apply 0).sub
    (continuous_const.mul (continuous_const.max ((continuous_apply 0).sub continuous_const)))

lemma err3Fun_eq_on_Icc {x : Fin 1 → ℝ} (hx : x ∈ BoxIntegral.Box.Icc err3Box) :
    err3Fun x = x 0 := by
  rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hx
  have hx1 : x 0 ≤ 1 := by simpa [err3Box] using hx.2 0
  have hmax : max (0 : ℝ) (x 0 - 1) = 0 := max_eq_left (sub_nonpos.mpr hx1)
  simp [err3Fun, hmax]

lemma err3Fun_eq_zero_at_zero : err3Fun ![0] = 0 := by
  simp [err3Fun]

lemma err3Fun_eq_one_at_one : err3Fun ![1] = 1 := by
  simp [err3Fun]

lemma err3Paraboloid_zero_apply (x : Fin 1 → ℝ) :
    err3Paraboloid 0 x = -((x 0) ^ 2) - 6 := by
  rw [err3Paraboloid, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    existenceParaboloid_apply, err3Fun_eq_zero_at_zero]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, div_one, one_mul, sub_zero]
  ring

lemma err3Paraboloid_one_apply (x : Fin 1 → ℝ) :
    err3Paraboloid 1 x = -(x 0 - 1) ^ 2 - 5 := by
  rw [err3Paraboloid, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    existenceParaboloid_apply, err3Fun_eq_one_at_one]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, div_one, one_mul]
  ring

private lemma err3Paraboloid_zero_partialDeriv (x : Fin 1 → ℝ) :
    (err3Paraboloid 0).partialDeriv 0 x = -2 * x 0 := by
  rw [err3Paraboloid, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    existenceParaboloid_partialDeriv]
  simp only [Matrix.cons_val_zero, div_one]
  ring

private lemma err3Paraboloid_one_partialDeriv (x : Fin 1 → ℝ) :
    (err3Paraboloid 1).partialDeriv 0 x = 2 * (1 - x 0) := by
  rw [err3Paraboloid, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    existenceParaboloid_partialDeriv]
  simp only [Matrix.cons_val_zero, div_one]
  ring

/-- `err3Fun` is non-constant and `1`-Lipschitz wrt the `ℓ¹`-norm on `err3Box`. -/
theorem err3Fun_l1LipschitzOn :
    err3Fun ![0] ≠ err3Fun ![1] ∧
      l1LipschitzOn (1 : ℝ≥0) err3Fun (BoxIntegral.Box.Icc err3Box) := by
  refine ⟨by rw [err3Fun_eq_zero_at_zero, err3Fun_eq_one_at_one]; norm_num, ?_⟩
  rw [l1LipschitzOn_iff]
  intro x hx y hy
  rw [err3Fun_eq_on_Icc hx, err3Fun_eq_on_Icc hy, l1Norm_def, Fin.sum_univ_one, Pi.sub_apply]
  simp only [NNReal.coe_one, one_mul, le_refl]

private lemma err3_gridSet_iff {t : Fin 1 → ℝ} :
    t ∈ gridSet err3Box.lower ![1] ![1] ↔ t = ![0] ∨ t = ![1] := by
  rw [mem_gridSet_iff]
  constructor
  · intro ht
    obtain ⟨k, hk, hkt⟩ := ht 0
    simp only [Matrix.cons_val_zero] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left; ext i; obtain rfl := Subsingleton.elim i 0
      norm_num [err3Box] at hkt ⊢; exact hkt
    · right; ext i; obtain rfl := Subsingleton.elim i 0
      norm_num [err3Box] at hkt ⊢; exact hkt
  · intro ht i
    obtain rfl := Subsingleton.elim i 0
    rcases ht with rfl | rfl
    · exact ⟨0, Nat.zero_le _, by norm_num [err3Box]⟩
    · exact ⟨1, le_rfl, by norm_num [err3Box]⟩

/-- Every paraboloid in `err3Paraboloid` satisfies `p l x ≤ f x - ν * ε` everywhere on `[0, 1]`.
-/
theorem err3_paraboloid_le_sub_nu_eps (l : Fin 2) (x : Fin 1 → ℝ)
    (hx : x ∈ BoxIntegral.Box.Icc err3Box) :
    err3Paraboloid l x ≤ err3Fun x - (1 / 4 : ℝ) * 12 := by
  rw [err3Fun_eq_on_Icc hx]
  rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hx
  have hx0 : 0 ≤ x 0 := by simpa [err3Box] using hx.1 0
  have hx1 : x 0 ≤ 1 := by simpa [err3Box] using hx.2 0
  rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
  · rw [err3Paraboloid_zero_apply]; nlinarith
  · rw [err3Paraboloid_one_apply]; nlinarith

/-- At `d₀ = ![1]`, the grid point lies in `gridSet` but not in `gridHalfOpenSet`, and its
sub-box `[1, 2]` escapes `err3Box`. -/
theorem err3_upper_boundary_properties :
    (![1] : Fin 1 → ℝ) ∈ gridSet err3Box.lower ![1] ![1] ∧
    (![1] : Fin 1 → ℝ) ∉ gridHalfOpenSet err3Box ![1] ![1] ∧
    subBox ![1] (![1] : Fin 1 → ℝ) = Set.Icc ![1] ![2] ∧
    ¬ (subBox ![1] (![1] : Fin 1 → ℝ) ⊆ BoxIntegral.Box.Icc err3Box) := by
  have hmem : (![1] : Fin 1 → ℝ) ∈ gridSet err3Box.lower ![1] ![1] :=
    err3_gridSet_iff.mpr (Or.inr rfl)
  have hnot_half : (![1] : Fin 1 → ℝ) ∉ gridHalfOpenSet err3Box ![1] ![1] := by
    intro h
    have hlt := ((mem_gridHalfOpenSet_iff.mp h).2 0).2
    norm_num [err3Box] at hlt
  have hsub_eq : subBox ![1] (![1] : Fin 1 → ℝ) = Set.Icc ![1] ![2] := by
    ext x
    simp only [mem_subBox_iff, Set.mem_Icc, Pi.le_def, forall_and]
    refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
    obtain rfl := Subsingleton.elim i 0
    norm_num
  have hnot_sub : ¬ (subBox ![1] (![1] : Fin 1 → ℝ) ⊆ BoxIntegral.Box.Icc err3Box) := by
    intro hsub
    have h2 : (![2] : Fin 1 → ℝ) ∈ subBox ![1] (![1] : Fin 1 → ℝ) := by
      rw [hsub_eq, Set.mem_Icc]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> obtain rfl := Subsingleton.elim i 0 <;> norm_num
    have h2_box := hsub h2
    rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at h2_box
    have hle := h2_box.2 0
    norm_num [err3Box] at hle
  exact ⟨hmem, hnot_half, hsub_eq, hnot_sub⟩

private lemma setIntegral_Icc_fin1_subBox_eq {g : (Fin 1 → ℝ) → ℝ}
    {antideriv : ℝ → ℝ} {derivFn : ℝ → ℝ}
    (hcongr : Set.EqOn (fun u : ℝ ↦ g (fun _ ↦ u)) derivFn (Set.uIcc 1 2))
    (hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt antideriv (derivFn u) u)
    (hint : IntervalIntegrable derivFn volume 1 2) :
    ∫ x in subBox ![1] (![1] : Fin 1 → ℝ), g x = antideriv 2 - antideriv 1 := by
  rw [err3_upper_boundary_properties.2.2.1]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e.symm volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e.symm ⁻¹' (Set.Icc (![1] : Fin 1 → ℝ) ![2]) = Set.Icc (1 : ℝ) 2 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    have he : ∀ v : ℝ, e.symm v = fun _ : Fin 1 ↦ v := fun _ ↦ rfl
    rw [he u]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨by simpa using h1 0, by simpa using h2 0⟩
    · intro ⟨h1, h2⟩
      exact ⟨fun i ↦ by obtain rfl := Subsingleton.elim i 0; exact h1,
        fun i ↦ by obtain rfl := Subsingleton.elim i 0; exact h2⟩
  have hpull :
      ∫ u in Set.Icc (1 : ℝ) 2, g (e.symm u) =
        ∫ x in Set.Icc (![1] : Fin 1 → ℝ) ![2], g x := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb e.symm.measurableEmbedding g
      (Set.Icc (![1] : Fin 1 → ℝ) ![2])
  rw [← hpull, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have he_symm : (fun u : ℝ ↦ g (e.symm u)) = fun u : ℝ ↦ g (fun _ ↦ u) := rfl
  rw [he_symm, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- Exact integrals of `p l x - (f x - ν * ε)` over `subBox ![1] ![1] = [1, 2]` equal `19 / 6`
for `l = 0` and `37 / 6` for `l = 1`. -/
theorem err3_boundary_subBox_integral_eq :
    (∫ x in subBox ![1] (![1] : Fin 1 → ℝ),
      (err3Paraboloid 0 x - (err3Fun x - (1 / 4 : ℝ) * 12)) = 19 / 6) ∧
    (∫ x in subBox ![1] (![1] : Fin 1 → ℝ),
      (err3Paraboloid 1 x - (err3Fun x - (1 / 4 : ℝ) * 12)) = 37 / 6) := by
  have hc1 : IntervalIntegrable (fun u : ℝ ↦ -(u ^ 2) + 19 * u - 23) volume 1 2 :=
    ((((continuous_pow 2).neg).add (continuous_const.mul continuous_id)).sub
      continuous_const).intervalIntegrable 1 2
  have hc2 : IntervalIntegrable (fun u : ℝ ↦ -(u ^ 2) + 21 * u - 23) volume 1 2 :=
    ((((continuous_pow 2).neg).add (continuous_const.mul continuous_id)).sub
      continuous_const).intervalIntegrable 1 2
  refine ⟨?_, ?_⟩
  · have hcongr : Set.EqOn
        (fun u : ℝ ↦ err3Paraboloid 0 (fun _ ↦ u) - (err3Fun (fun _ ↦ u) - (1 / 4 : ℝ) * 12))
        (fun u : ℝ ↦ -(u ^ 2) + 19 * u - 23) (Set.uIcc 1 2) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      have hmax : max (0 : ℝ) (u - 1) = u - 1 := max_eq_right (sub_nonneg.mpr hu.1)
      dsimp only
      rw [err3Paraboloid_zero_apply, err3Fun, hmax]
      ring
    have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ -(1 / 3 : ℝ) * t ^ 3 + (19 / 2 : ℝ) * t ^ 2 - 23 * t)
          (-(u ^ 2) + 19 * u - 23) u := by
      intro u _
      have h1 := (hasDerivAt_pow 3 u).const_mul (-(1 / 3 : ℝ))
      have h2 := (hasDerivAt_pow 2 u).const_mul (19 / 2 : ℝ)
      have h3 := (hasDerivAt_id' u).const_mul (23 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by norm_num; ring)
    rw [setIntegral_Icc_fin1_subBox_eq hcongr hderiv hc1]; norm_num
  · have hcongr : Set.EqOn
        (fun u : ℝ ↦ err3Paraboloid 1 (fun _ ↦ u) - (err3Fun (fun _ ↦ u) - (1 / 4 : ℝ) * 12))
        (fun u : ℝ ↦ -(u ^ 2) + 21 * u - 23) (Set.uIcc 1 2) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      have hmax : max (0 : ℝ) (u - 1) = u - 1 := max_eq_right (sub_nonneg.mpr hu.1)
      dsimp only
      rw [err3Paraboloid_one_apply, err3Fun, hmax]
      ring
    have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ -(1 / 3 : ℝ) * t ^ 3 + (21 / 2 : ℝ) * t ^ 2 - 23 * t)
          (-(u ^ 2) + 21 * u - 23) u := by
      intro u _
      have h1 := (hasDerivAt_pow 3 u).const_mul (-(1 / 3 : ℝ))
      have h2 := (hasDerivAt_pow 2 u).const_mul (21 / 2 : ℝ)
      have h3 := (hasDerivAt_id' u).const_mul (23 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by norm_num; ring)
    rw [setIntegral_Icc_fin1_subBox_eq hcongr hderiv hc2]; norm_num

private lemma err3_norm_eq : ‖err3Box.upper - err3Box.lower‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · obtain rfl := Subsingleton.elim i 0; norm_num [err3Box]
  · have h0 := norm_le_pi_norm (err3Box.upper - err3Box.lower) 0
    simpa [err3Box] using h0

/-- Under all standing discretization bounds `(2)`–`(3)` and `thm:upper-bound-K` hypotheses with
non-constant `err3Fun`, zero slack `v = 0` achieves `IsZeroObjApproxMipOptimal` and
`IsParabolicApprox` for the repaired MIP yet violates raw `(5f)` at `d₀ = ![1]`. -/
theorem err3_zero_slack_repaired_feasible_but_raw_infeasible :
    let v : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    err3Fun ![0] ≠ err3Fun ![1] ∧
    Continuous err3Fun ∧
    l1LipschitzOn (1 : ℝ≥0) err3Fun (BoxIntegral.Box.Icc err3Box) ∧
    (2 : ℝ) = 2 * (1 : ℝ) * ‖err3Box.upper - err3Box.lower‖ / 1 ∧
    (1 : ℝ) ≤ ((1 : ℝ) + 1) / (1 : ℝ) ^ 2 * ((12 - 6) / (3 * (1 : ℝ))) ∧
    (1 : ℝ) ≤ 2 * (1 / 4 : ℝ) * 12 / ((Real.sqrt 3 - 1) * (1 : ℝ) * (2 + (1 : ℝ))) ∧
    (1 : ℝ) ≤ 2 * 6 / ((1 : ℝ) * (1 : ℝ)) ∧
    2 = (gridFinset err3Box.lower (fun _ ↦ (1 : ℝ)) ![1]).card ∧
    IsZeroObjApproxMipOptimal err3Box err3Fun 1 12 6 (1 / 4) 2 ![1] ![1] ![1] ![1]
      4 2 err3Paraboloid err3Assign v ∧
    IsParabolicApprox err3Paraboloid err3Fun (BoxIntegral.Box.Icc err3Box) 12 ∧
    ¬ IsApproxMipFeasibleRaw err3Box err3Fun 1 12 6 (1 / 4) 2 ![1] ![1] ![1] ![1]
      4 2 err3Paraboloid err3Assign v ∧
    ∀ v' : Fin 2 → (Fin 1 → ℝ) → ℝ,
      IsApproxMipFeasibleRaw err3Box err3Fun 1 12 6 (1 / 4) 2 ![1] ![1] ![1] ![1]
        4 2 err3Paraboloid err3Assign v' →
        19 / 6 ≤ v' 0 ![1] ∧ 37 / 6 ≤ v' 1 ![1] := by
  classical
  intro v
  have hΔ : ∀ i : Fin 1, (0 : ℝ) < (![1] : Fin 1 → ℝ) i := by
    intro i; obtain rfl := Subsingleton.elim i 0; norm_num
  have hm : ∀ i : Fin 1,
      err3Box.upper i - err3Box.lower i = ((![1] : Fin 1 → ℕ) i : ℝ) * (![1] : Fin 1 → ℝ) i := by
    intro i; obtain rfl := Subsingleton.elim i 0; norm_num [err3Box]
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hΔ2 : (1 : ℝ) ≤ 2 * (1 / 4 : ℝ) * 12 / ((Real.sqrt 3 - 1) * (1 : ℝ) * (2 + (1 : ℝ))) := by
    have hden : 0 < (Real.sqrt 3 - 1) * (1 : ℝ) * (2 + (1 : ℝ)) := by
      have h1 : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hsqrt_gt; positivity
    rw [le_div_iff₀ hden]; norm_num; linarith
  have hcard : 2 = (gridFinset err3Box.lower (fun _ ↦ (1 : ℝ)) ![1]).card := by
    rw [card_gridFinset (fun _ ↦ one_ne_zero), Fin.prod_univ_one]; norm_num
  have ha0 : err3Assign 0 ![0] = 1 := by
    dsimp only [err3Assign]; rw [ite_eq_left_iff.mpr (by decide)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have ha1 : err3Assign 0 ![1] = 0 := by
    dsimp only [err3Assign]; rw [ite_eq_left_iff.mpr (by decide)]
    refine ite_eq_right_iff.mpr fun h ↦ ?_; have h0 := congr_fun h 0; norm_num at h0
  have hb0 : err3Assign 1 ![0] = 0 := by
    dsimp only [err3Assign]; rw [ite_eq_right_iff.mpr (by decide)]
    refine ite_eq_right_iff.mpr fun h ↦ ?_; have h0 := congr_fun h 0; norm_num at h0
  have hb1 : err3Assign 1 ![1] = 1 := by
    dsimp only [err3Assign]; rw [ite_eq_right_iff.mpr (by decide)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hfeas : IsApproxMipFeasible err3Box err3Fun 1 12 6 (1 / 4) 2 ![1] ![1] ![1] ![1]
      4 2 err3Paraboloid err3Assign v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l t ht
      rcases err3_gridSet_iff.mp ht with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [ha0, err3Paraboloid_zero_apply, err3Fun_eq_zero_at_zero]; norm_num
      · rw [hb0, err3Paraboloid_one_apply, err3Fun_eq_zero_at_zero]; norm_num
      · rw [ha1, err3Paraboloid_zero_apply, err3Fun_eq_one_at_one]; norm_num
      · rw [hb1, err3Paraboloid_one_apply, err3Fun_eq_one_at_one]; norm_num
    · intro t ht
      rw [Fin.sum_univ_two]
      rcases err3_gridSet_iff.mp ht with rfl | rfl
      · rw [ha0, hb0]; norm_num
      · rw [ha1, hb1]; norm_num
    · intro l i t ht t' ht'
      obtain rfl := Subsingleton.elim i 0
      have ht'_grid : t' ∈ gridSet err3Box.lower ![1] ![1] := by
        rcases Set.mem_insert_iff.mp ht' with rfl | hmem
        · exact ht
        · exact ((mem_neighborSet_iff).mp hmem).1
      rcases err3_gridSet_iff.mp ht with rfl | rfl <;>
        rcases err3_gridSet_iff.mp ht'_grid with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [ha0, err3Paraboloid_zero_partialDeriv]; norm_num
      · rw [hb0, err3Paraboloid_one_partialDeriv]; norm_num
      · rw [ha0, err3Paraboloid_zero_partialDeriv]; norm_num
      · rw [hb0, err3Paraboloid_one_partialDeriv]; norm_num
      · rw [ha1, err3Paraboloid_zero_partialDeriv]; norm_num
      · rw [hb1, err3Paraboloid_one_partialDeriv]; norm_num
      · rw [ha1, err3Paraboloid_zero_partialDeriv]; norm_num
      · rw [hb1, err3Paraboloid_one_partialDeriv]; norm_num
    · intro l d hd
      exact err3_paraboloid_le_sub_nu_eps l d (gridSet_subset_Icc hΔ hm hd)
    · intro l d hd
      dsimp only [v]
      refine MeasureTheory.setIntegral_nonpos measurableSet_Icc fun x hx ↦ ?_
      exact sub_nonpos.mpr (err3_paraboloid_le_sub_nu_eps l x (subBox_subset_Icc hΔ hm hd hx))
    · intro l i; obtain rfl := Subsingleton.elim i 0
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [err3Paraboloid_zero_partialDeriv]; norm_num [err3Box]
      · rw [err3Paraboloid_one_partialDeriv]; norm_num [err3Box]
    · intro l i; obtain rfl := Subsingleton.elim i 0
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [err3Paraboloid_zero_partialDeriv]; norm_num [err3Box]
      · rw [err3Paraboloid_one_partialDeriv]; norm_num [err3Box]
    · intro l t _
      dsimp only [err3Assign]
      split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero;
        exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · intro l d _; exact le_rfl
  have hobj : approxMipObjective err3Box ![1] ![1] v = 0 := by
    change ∑ l : Fin 2, ∑ d ∈ gridHalfOpenFinset err3Box ![1] ![1], (0 : ℝ) = 0; simp
  have hopt : IsZeroObjApproxMipOptimal err3Box err3Fun 1 12 6 (1 / 4) 2
      ![1] ![1] ![1] ![1] 4 2 err3Paraboloid err3Assign v := by
    refine ⟨hfeas, hobj, fun p' s' v' hfeas' ↦ ?_⟩
    rw [hobj]
    exact approxMipObjective_nonneg hΔ hm hfeas'.2.2.2.2.2.2.2.2
  have happrox : IsParabolicApprox err3Paraboloid err3Fun (BoxIntegral.Box.Icc err3Box) 12 := by
    have hL : (0 : ℝ) < ((1 : ℝ≥0) : ℝ) := by norm_num
    have hΔt_sum : ∑ _i : Fin 1, (![1] : Fin 1 → ℝ) _i ≤
        (((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ) * ((12 - 6) / (3 * ((1 : ℝ≥0) : ℝ))) := by
      norm_num [Fin.sum_univ_one]
    have hΔd_bd : ∀ i : Fin 1, (![1] : Fin 1 → ℝ) i ≤
        2 * (1 / 4 : ℝ) * 12 / ((Real.sqrt 3 - 1) * ((1 : ℕ) : ℝ) * (2 + ((1 : ℝ≥0) : ℝ))) := by
      intro i; obtain rfl := Subsingleton.elim i 0
      simpa only [Matrix.cons_val_zero, Nat.cast_one, NNReal.coe_one] using hΔ2
    exact isParabolicApprox_of_isApproxMipFeasible_zeroObj hL err3Fun_l1LipschitzOn.2
      hΔ hm hΔt_sum hΔ hm hΔd_bd hfeas hobj
  have hraw_lb : ∀ v' : Fin 2 → (Fin 1 → ℝ) → ℝ,
      IsApproxMipFeasibleRaw err3Box err3Fun 1 12 6 (1 / 4) 2 ![1] ![1] ![1] ![1]
        4 2 err3Paraboloid err3Assign v' →
        19 / 6 ≤ v' 0 ![1] ∧ 37 / 6 ≤ v' 1 ![1] := by
    intro v' hraw'
    have h0 := hraw'.2.2.2.2.1 0 ![1] err3_upper_boundary_properties.1
    have h1 := hraw'.2.2.2.2.1 1 ![1] err3_upper_boundary_properties.1
    exact ⟨by linarith [err3_boundary_subBox_integral_eq.1],
      by linarith [err3_boundary_subBox_integral_eq.2]⟩
  have hnot_raw : ¬ IsApproxMipFeasibleRaw err3Box err3Fun 1 12 6 (1 / 4) 2
      ![1] ![1] ![1] ![1] 4 2 err3Paraboloid err3Assign v := by
    intro hraw
    have hle := (hraw_lb v hraw).1
    dsimp only [v] at hle
    norm_num at hle
  refine ⟨err3Fun_l1LipschitzOn.1, err3Fun_continuous, err3Fun_l1LipschitzOn.2, ?_,
    by norm_num, hΔ2, by norm_num, hcard, hopt, happrox, hnot_raw, hraw_lb⟩
  rw [err3_norm_eq]; norm_num

/-! ### Erratum 4: Practice Algorithm `min` vs `max` Shift Sign -/

/-- Unit interval box `[0, 1]` for the shift-sign counterexample. -/
noncomputable def err4Box : BoxIntegral.Box (Fin 1) :=
  ⟨![0], ![1], fun i ↦ by fin_cases i; norm_num⟩

/-- Non-constant `1`-Lipschitz linear target function `x ↦ x 0` on `[0, 1]`. -/
def err4Fun (x : Fin 1 → ℝ) : ℝ := x 0

/-- Grid-centered `existenceParaboloid` family for `err4Fun` (`L = 1`, `Δ = 1`, `δ = 6`). -/
noncomputable def err4Paraboloid : Fin 2 → Paraboloid 1 :=
  fun l ↦ existenceParaboloid err4Fun 1 1 6 (if l = 0 then ![0] else ![1])

/-- Binary grid-assignment indicator pairing paraboloid `0` with `![0]` and `1` with `![1]`. -/
noncomputable def err4Assign (l : Fin 2) (t : Fin 1 → ℝ) : ℝ := by
  classical
  exact if l = 0 then (if t = ![0] then 1 else 0) else (if t = ![1] then 1 else 0)

lemma err4Fun_def (x : Fin 1 → ℝ) : err4Fun x = x 0 := rfl

lemma err4Paraboloid_zero_apply (x : Fin 1 → ℝ) :
    err4Paraboloid 0 x = -((x 0) ^ 2) - 6 := by
  rw [err4Paraboloid, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    existenceParaboloid_apply, err4Fun_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, div_one, one_mul, sub_zero]
  ring

lemma err4Paraboloid_one_apply (x : Fin 1 → ℝ) :
    err4Paraboloid 1 x = -(x 0 - 1) ^ 2 - 5 := by
  rw [err4Paraboloid, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    existenceParaboloid_apply, err4Fun_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, div_one, one_mul]
  ring

/-- `err4Fun` is non-constant and `1`-Lipschitz wrt the `ℓ¹`-norm on `err4Box`. -/
theorem err4Fun_l1LipschitzOn :
    err4Fun ![0] ≠ err4Fun ![1] ∧
      l1LipschitzOn (1 : ℝ≥0) err4Fun (BoxIntegral.Box.Icc err4Box) := by
  refine ⟨by norm_num [err4Fun_def], ?_⟩
  rw [l1LipschitzOn_iff]
  intro x _ y _
  rw [err4Fun_def, err4Fun_def, l1Norm_def, Fin.sum_univ_one, Pi.sub_apply]
  simp only [NNReal.coe_one, one_mul, le_refl]

/-- End-to-end counterexample to literal `alg:practice-para` (`method.tex:91-97`):
starting from a valid zero-objective MIP solution `(err4Paraboloid, err4Assign, 0)` satisfying all
standing discretization bounds `(2)`–`(3)` and constraints `(5b)`–`(5k)` for non-constant
`err4Fun`, minimizing `p l - f` yields `c = ![-8, -6] ≤ 0`, passes the `T`-bound and `D`-bound
checks (`(C1)` holds), and shifts `p 0` upward to violate `(C2)` at `![0]`. -/
theorem err4_min_shift_violates_C2 :
    let c : Fin 2 → ℝ := fun l ↦
      if l = 0 then err4Paraboloid 0 ![1] - err4Fun ![1]
      else err4Paraboloid 1 ![0] - err4Fun ![0]
    let pShifted : Fin 2 → Paraboloid 1 := fun l ↦ (err4Paraboloid l).shift (-c l)
    let v : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    err4Fun ![0] ≠ err4Fun ![1] ∧
    l1LipschitzOn (1 : ℝ≥0) err4Fun (BoxIntegral.Box.Icc err4Box) ∧
    (1 : ℝ) ≤ ((1 : ℝ) + 1) / (1 : ℝ) ^ 2 * ((12 - 6) / (3 * (1 : ℝ))) ∧
    (1 : ℝ) ≤ 2 * (1 / 4 : ℝ) * 12 / ((Real.sqrt 3 - 1) * (1 : ℝ) * (2 + (1 : ℝ))) ∧
    IsApproxMipFeasible err4Box err4Fun 1 12 6 (1 / 4) 2 ![1] ![1] ![1] ![1]
      4 2 err4Paraboloid err4Assign v ∧
    approxMipObjective err4Box ![1] ![1] v = 0 ∧
    IsParabolicApprox err4Paraboloid err4Fun (BoxIntegral.Box.Icc err4Box) 12 ∧
    IsMinOn (fun x ↦ err4Paraboloid 0 x - err4Fun x) (BoxIntegral.Box.Icc err4Box) ![1] ∧
    IsMinOn (fun x ↦ err4Paraboloid 1 x - err4Fun x) (BoxIntegral.Box.Icc err4Box) ![0] ∧
    c 0 = -8 ∧ c 1 = -6 ∧ (∀ l : Fin 2, c l ≤ 0) ∧
    IsEpsBelowApprox pShifted err4Fun (BoxIntegral.Box.Icc err4Box) 12 ∧
    ¬ IsOneSidedUnderestimator pShifted err4Fun (BoxIntegral.Box.Icc err4Box) := by
  intro c pShifted v
  have hfeas : IsApproxMipFeasible err4Box err4Fun 1 12 6 (1 / 4) 2 ![1] ![1] ![1] ![1]
      4 2 err4Paraboloid err4Assign v := by
    have hbase := err3_zero_slack_repaired_feasible_but_raw_infeasible.2.2.2.2.2.2.2.2.1.1
    rcases hbase with ⟨h5b, h5c, h5d, h5e, h5f, h5g, h5h, h5i, h5k⟩
    have hpar_eval : ∀ l x, err4Paraboloid l x = err3Paraboloid l x := by
      intro l x
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [err4Paraboloid_zero_apply, err3Paraboloid_zero_apply]
      · rw [err4Paraboloid_one_apply, err3Paraboloid_one_apply]
    have hpar_deriv : ∀ l i x,
        (err4Paraboloid l).partialDeriv i x = (err3Paraboloid l).partialDeriv i x := by
      intro l i x
      simp only [err4Paraboloid, err3Paraboloid, existenceParaboloid_partialDeriv]
    have hbox_eq : err4Box = err3Box := rfl
    have hass_eq : err4Assign = err3Assign := rfl
    rw [hbox_eq, hass_eq]
    refine ⟨?_, h5c, ?_, ?_, ?_, ?_, ?_, h5i, h5k⟩
    · intro l t ht
      have ht_icc := gridSet_subset_Icc (fun i ↦ by fin_cases i; norm_num)
        (fun i ↦ by fin_cases i; norm_num [err3Box]) ht
      simpa only [hpar_eval, err4Fun_def, err3Fun_eq_on_Icc ht_icc] using h5b l t ht
    · intro l i t ht t' ht'
      simpa only [hpar_deriv] using h5d l i t ht t' ht'
    · intro l d hd
      have hd_icc := gridSet_subset_Icc (fun i ↦ by fin_cases i; norm_num)
        (fun i ↦ by fin_cases i; norm_num [err3Box]) hd
      simpa only [hpar_eval, err4Fun_def, err3Fun_eq_on_Icc hd_icc] using h5e l d hd
    · intro l d hd
      have hint_eq :
          ∫ x in subBox d ![1], (err4Paraboloid l x - (err4Fun x - (1 / 4 : ℝ) * 12)) =
            ∫ x in subBox d ![1], (err3Paraboloid l x - (err3Fun x - (1 / 4 : ℝ) * 12)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        have hx_icc := subBox_subset_Icc (fun i ↦ by fin_cases i; norm_num)
          (fun i ↦ by fin_cases i; norm_num [err3Box]) hd hx
        rw [hpar_eval, err4Fun_def, err3Fun_eq_on_Icc hx_icc]
      rw [hint_eq]
      exact h5f l d hd
    · intro l i; simpa only [hpar_deriv] using h5g l i
    · intro l i; simpa only [hpar_deriv] using h5h l i
  have hobj : approxMipObjective err4Box ![1] ![1] v = 0 := by
    change ∑ l : Fin 2, ∑ d ∈ gridHalfOpenFinset err4Box ![1] ![1], (0 : ℝ) = 0; simp
  have happrox : IsParabolicApprox err4Paraboloid err4Fun (BoxIntegral.Box.Icc err4Box) 12 := by
    have hL : (0 : ℝ) < ((1 : ℝ≥0) : ℝ) := by norm_num
    have hΔ : ∀ i : Fin 1, (0 : ℝ) < (![1] : Fin 1 → ℝ) i := by
      intro i; obtain rfl := Subsingleton.elim i 0; norm_num
    have hm : ∀ i : Fin 1, err4Box.upper i - err4Box.lower i =
        ((![1] : Fin 1 → ℕ) i : ℝ) * (![1] : Fin 1 → ℝ) i := by
      intro i; obtain rfl := Subsingleton.elim i 0; norm_num [err4Box]
    have hΔt_sum : ∑ _i : Fin 1, (![1] : Fin 1 → ℝ) _i ≤
        (((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ) * ((12 - 6) / (3 * ((1 : ℝ≥0) : ℝ))) := by
      norm_num [Fin.sum_univ_one]
    have hΔd_bd : ∀ i : Fin 1, (![1] : Fin 1 → ℝ) i ≤
        2 * (1 / 4 : ℝ) * 12 / ((Real.sqrt 3 - 1) * ((1 : ℕ) : ℝ) * (2 + ((1 : ℝ≥0) : ℝ))) := by
      intro i; obtain rfl := Subsingleton.elim i 0
      simpa only [Matrix.cons_val_zero, Nat.cast_one, NNReal.coe_one] using
        err3_zero_slack_repaired_feasible_but_raw_infeasible.2.2.2.2.2.1
    exact isParabolicApprox_of_isApproxMipFeasible_zeroObj hL err4Fun_l1LipschitzOn.2
      hΔ hm hΔt_sum hΔ hm hΔd_bd hfeas hobj
  have hmin0 : IsMinOn (fun x ↦ err4Paraboloid 0 x - err4Fun x)
      (BoxIntegral.Box.Icc err4Box) ![1] := by
    rw [isMinOn_iff]
    intro x hx
    rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hx
    have hx0 : 0 ≤ x 0 := by simpa [err4Box] using hx.1 0
    have hx1 : x 0 ≤ 1 := by simpa [err4Box] using hx.2 0
    rw [err4Paraboloid_zero_apply, err4Paraboloid_zero_apply, err4Fun_def, err4Fun_def]
    norm_num
    nlinarith
  have hmin1 : IsMinOn (fun x ↦ err4Paraboloid 1 x - err4Fun x)
      (BoxIntegral.Box.Icc err4Box) ![0] := by
    rw [isMinOn_iff]
    intro x hx
    rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hx
    have hx0 : 0 ≤ x 0 := by simpa [err4Box] using hx.1 0
    have hx1 : x 0 ≤ 1 := by simpa [err4Box] using hx.2 0
    rw [err4Paraboloid_one_apply, err4Paraboloid_one_apply, err4Fun_def, err4Fun_def]
    norm_num
    nlinarith
  have hc0 : c 0 = -8 := by
    dsimp only [c]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      err4Paraboloid_zero_apply, err4Fun_def]; norm_num
  have hc1 : c 1 = -6 := by
    dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      err4Paraboloid_one_apply, err4Fun_def]; norm_num
  have hc_nonpos : ∀ l : Fin 2, c l ≤ 0 := fun l ↦ by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> linarith [hc0, hc1]
  have hc1_shifted : IsEpsBelowApprox pShifted err4Fun (BoxIntegral.Box.Icc err4Box) 12 := by
    rw [isEpsBelowApprox_iff_exists]
    intro x hx
    obtain ⟨l, hl⟩ := isEpsBelowApprox_iff_exists.mp happrox.1 x hx
    refine ⟨l, ?_⟩
    dsimp only [pShifted]
    rw [Paraboloid.shift_apply]
    linarith [hc_nonpos l]
  have hnot_c2 : ¬ IsOneSidedUnderestimator pShifted err4Fun (BoxIntegral.Box.Icc err4Box) := by
    intro hc2
    have h0_mem : (![0] : Fin 1 → ℝ) ∈ BoxIntegral.Box.Icc err4Box := by
      rw [BoxIntegral.Box.Icc_def, Set.mem_Icc]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> obtain rfl := Subsingleton.elim i 0 <;>
        norm_num [err4Box]
    have hle := (isOneSidedUnderestimator_iff_forall.mp hc2) 0 ![0] h0_mem
    dsimp only [pShifted] at hle
    rw [Paraboloid.shift_apply, err4Paraboloid_zero_apply, err4Fun_def, hc0] at hle
    norm_num at hle
  refine ⟨err4Fun_l1LipschitzOn.1, err4Fun_l1LipschitzOn.2, by norm_num,
    err3_zero_slack_repaired_feasible_but_raw_infeasible.2.2.2.2.2.1,
    hfeas, hobj, happrox, hmin0, hmin1, hc0, hc1, hc_nonpos, hc1_shifted, hnot_c2⟩

/-- Contrast: maximizing `p l - f` over `[0, 1]` on the same example yields `cMax 0 = -6 ≤ 0` at
`![0]` and `cMax 1 = -23 / 4 ≤ 0` at `![1 / 2]`, and shifting by `-cMax` preserves global
approximation `IsParabolicApprox` (`(C1) ∧ (C2)`). -/
theorem err4_max_shift_satisfies_C2 :
    let cMax : Fin 2 → ℝ := fun l ↦
      if l = 0 then err4Paraboloid 0 ![0] - err4Fun ![0]
      else err4Paraboloid 1 ![1 / 2] - err4Fun ![1 / 2]
    let pShifted : Fin 2 → Paraboloid 1 := fun l ↦ (err4Paraboloid l).shift (-cMax l)
    IsMaxOn (fun x ↦ err4Paraboloid 0 x - err4Fun x) (BoxIntegral.Box.Icc err4Box) ![0] ∧
    IsMaxOn (fun x ↦ err4Paraboloid 1 x - err4Fun x) (BoxIntegral.Box.Icc err4Box) ![1 / 2] ∧
    cMax 0 = -6 ∧ cMax 1 = -23 / 4 ∧ (∀ l : Fin 2, cMax l ≤ 0) ∧
    IsParabolicApprox pShifted err4Fun (BoxIntegral.Box.Icc err4Box) 12 := by
  intro cMax pShifted
  have hmax0 : IsMaxOn (fun x ↦ err4Paraboloid 0 x - err4Fun x)
      (BoxIntegral.Box.Icc err4Box) ![0] := by
    rw [isMaxOn_iff]
    intro x hx
    rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hx
    have hx0 : 0 ≤ x 0 := by simpa [err4Box] using hx.1 0
    rw [err4Paraboloid_zero_apply, err4Paraboloid_zero_apply, err4Fun_def, err4Fun_def]
    norm_num
    nlinarith
  have hmax1 : IsMaxOn (fun x ↦ err4Paraboloid 1 x - err4Fun x)
      (BoxIntegral.Box.Icc err4Box) ![1 / 2] := by
    rw [isMaxOn_iff]
    intro x _
    rw [err4Paraboloid_one_apply, err4Paraboloid_one_apply, err4Fun_def, err4Fun_def]
    have hsq : 0 ≤ (x 0 - 1 / 2) ^ 2 := sq_nonneg _
    norm_num
    linarith
  have hc0 : cMax 0 = -6 := by
    dsimp only [cMax]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      err4Paraboloid_zero_apply, err4Fun_def]; norm_num
  have hc1 : cMax 1 = -23 / 4 := by
    dsimp only [cMax]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      err4Paraboloid_one_apply, err4Fun_def]; norm_num
  have hc_nonpos : ∀ l : Fin 2, cMax l ≤ 0 := fun l ↦ by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> linarith [hc0, hc1]
  have happrox : IsParabolicApprox err4Paraboloid err4Fun (BoxIntegral.Box.Icc err4Box) 12 :=
    err4_min_shift_violates_C2.2.2.2.2.2.2.1
  have hc1_ok : IsEpsBelowApprox pShifted err4Fun (BoxIntegral.Box.Icc err4Box) 12 := by
    rw [isEpsBelowApprox_iff_exists]
    intro x hx
    obtain ⟨l, hl⟩ := isEpsBelowApprox_iff_exists.mp happrox.1 x hx
    refine ⟨l, ?_⟩
    dsimp only [pShifted]; rw [Paraboloid.shift_apply]; linarith [hc_nonpos l]
  have hc2_ok : IsOneSidedUnderestimator pShifted err4Fun (BoxIntegral.Box.Icc err4Box) := by
    rw [isOneSidedUnderestimator_iff_forall]
    intro l x hx
    dsimp only [pShifted]; rw [Paraboloid.shift_apply]
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · have hle : err4Paraboloid 0 x - err4Fun x ≤ err4Paraboloid 0 ![0] - err4Fun ![0] :=
        hmax0 hx
      have h0 : err4Paraboloid 0 ![0] - err4Fun ![0] = -6 := by
        rw [err4Paraboloid_zero_apply, err4Fun_def]; norm_num
      rw [hc0]; linarith
    · have hle : err4Paraboloid 1 x - err4Fun x ≤
          err4Paraboloid 1 ![1 / 2] - err4Fun ![1 / 2] := hmax1 hx
      have h1 : err4Paraboloid 1 ![1 / 2] - err4Fun ![1 / 2] = -23 / 4 := by
        rw [err4Paraboloid_one_apply, err4Fun_def]; norm_num
      rw [hc1]; linarith
  exact ⟨hmax0, hmax1, hc0, hc1, hc_nonpos, hc1_ok, hc2_ok⟩

end Papers.arxiv_2407_06143
