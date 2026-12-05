module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishikesh Gajjala, Jayanth Ravi, "Improved
   upper bounds for the Heilbronn's Problem for $k$-gons", arXiv:2405.12945 (v1),
   https://arxiv.org/abs/2405.12945. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Heilbronn.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Repairs for Discrepancies in `arXiv:2405.12945v1`

Formal counterexamples and sharp repairs for two compiled-source discrepancies in
`text.tex`, verified in Lean with standard Lean axioms:

1. **Reversed denominator inequality in Corollary 3.8 and Corollary 4.4**:
   For $n' \ge 3$ and $k \ge 3$, $0 < n' - 2 < n' - 1$ implies
   $\frac{k - 2}{n' - 1} < \frac{k - 2}{n' - 2}$, refuting the step
   $\frac{k - 2}{n' - 2} < \frac{k - 2}{n' - 1}$ in the proofs of Corollary 3.8 (`text.tex:151`)
   and Corollary 4.4 (`text.tex:236`). Replacing the real floor estimate
   $\lfloor x \rfloor > x - 1$ with the integer-division bound
   $\lfloor (n - 1)/(n' - 1) \rfloor^{-1} \le (n' - 1)/(n - n' + 1)$ yields the sharp repaired
   upper bound $\frac{(k - 2)(n' - 1)}{(n' - 2)(n - n' + 1)} \le \frac{2(k - 2)}{n - n' + 1}$.
2. **Range-of-validity boundary $n \ge 6$ in Corollary 3.3**:
   In Corollary 3.3 (`text.tex:89-92`), the inequality
   $\Delta_4(n) \le \frac{1}{2} \lfloor \frac{n - 1}{5} \rfloor^{-1} \le \frac{2.5}{n - 5}$
   requires $n \ge 6$. At $n = 4$, placing points at the four corners of $[0, 1]^2$ yields
   $\Delta_4(4) = 1$, whereas $\frac{2.5}{4 - 5} = -\frac{5}{2} < 1$.

## Main declarations

* `Papers.arxiv_2405_12945.counterexample_two_div_sub_two_lt`
* `Papers.arxiv_2405_12945.counterexample_sub_two_div_sub_two_lt`
* `Papers.arxiv_2405_12945.one_div_floor_sub_one_div_le_sub_div_add_one`
* `Papers.arxiv_2405_12945.repaired_pigeonhole_bound`
* `Papers.arxiv_2405_12945.heilbronnSquare_four_four_eq_one`
* `Papers.arxiv_2405_12945.not_heilbronnSquare_four_four_le_five_halves_div`
* `Papers.arxiv_2405_12945.counterexample_heilbronnSquare_four_le_five_halves_div`

## Source correspondence

* `text.tex`:
  - Corollary 3.3 (lines 89--92).
  - Corollary 3.8 (following Theorem 3.6 and Observation 3.7, line 151).
  - Corollary 4.4 (following Theorem 4.2 and Observation 4.3, line 236).
-/

public section

namespace Papers.arxiv_2405_12945

open EuclideanGeometry MeasureTheory Set

/-! ### Discrepancy 1: Reversed Denominator Inequality and Sharp Repair -/

section DenominatorInequality

/-- Counterexample at $n' = 4$ showing that there exists $n' \ge 4$ refuting the strict inequality
$\frac{2}{n' - 2} < \frac{2}{n' - 1}$. -/
theorem counterexample_two_div_sub_two_lt :
    ∃ n' : ℕ, 4 ≤ n' ∧ ¬ ((2 : ℝ) / ((n' : ℝ) - 2) < (2 : ℝ) / ((n' : ℝ) - 1)) :=
  ⟨4, le_rfl, by norm_num⟩

/-- Counterexample at $(k, n') = (4, 4)$ showing that there exist integers $k \ge 4$ and $n' \ge 4$
refuting the strict inequality $\frac{k - 2}{n' - 2} < \frac{k - 2}{n' - 1}$. -/
theorem counterexample_sub_two_div_sub_two_lt :
    ∃ k n' : ℕ, 4 ≤ k ∧ 4 ≤ n' ∧
      ¬ (((k : ℝ) - 2) / ((n' : ℝ) - 2) < ((k : ℝ) - 2) / ((n' : ℝ) - 1)) :=
  ⟨4, 4, le_rfl, le_rfl, by norm_num⟩

/-- Exact integer-division reciprocal bound for $3 \le n' \le n$:
$\lfloor (n - 1) / (n' - 1) \rfloor^{-1} \le (n' - 1) / (n - n' + 1)$. -/
theorem one_div_floor_sub_one_div_le_sub_div_add_one {n n' : ℕ} (hn' : 3 ≤ n') (hn : n' ≤ n) :
    (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ)⁻¹ ≤
      ((n' : ℝ) - 1) / ((n : ℝ) - (n' : ℝ) + 1) := by
  have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcast_n' : ((n' - 1 : ℕ) : ℝ) = (n' : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n'), Nat.cast_one]
  have hn'1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    linarith
  have hdiv_le_real :
      (((n - 1) / (n' - 1) : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / ((n' : ℝ) - 1) := by
    rw [le_div_iff₀ hn'1_pos, ← hcast_n, ← hcast_n', ← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self (n - 1) (n' - 1)
  have hfloor_ge : (n - 1) / (n' - 1) ≤ ⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ :=
    Nat.le_floor hdiv_le_real
  have hmod_lt : (n - 1) % (n' - 1) < n' - 1 := Nat.mod_lt (n - 1) (by omega)
  have hdiv_mod : (n - 1) / (n' - 1) * (n' - 1) + (n - 1) % (n' - 1) = n - 1 :=
    Nat.div_add_mod' (n - 1) (n' - 1)
  have hnat_mul : n - n' + 1 ≤ (n - 1) / (n' - 1) * (n' - 1) := by omega
  have hnat_pos : 1 ≤ (n - 1) / (n' - 1) := by
    by_contra hzero
    rw [Nat.not_le, Nat.lt_one_iff] at hzero
    rw [hzero, zero_mul] at hnat_mul
    omega
  have hreal_mul :
      (n : ℝ) - (n' : ℝ) + 1 ≤
        (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ) * ((n' : ℝ) - 1) := by
    have hsub_cast : ((n - n' + 1 : ℕ) : ℝ) = (n : ℝ) - (n' : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
    have hmul_cast :
        (((n - 1) / (n' - 1) * (n' - 1) : ℕ) : ℝ) =
          (((n - 1) / (n' - 1) : ℕ) : ℝ) * ((n' : ℝ) - 1) := by
      rw [Nat.cast_mul, hcast_n']
    have hfloor_cast :
        (((n - 1) / (n' - 1) : ℕ) : ℝ) ≤
          (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ) := by
      exact_mod_cast hfloor_ge
    calc
      (n : ℝ) - (n' : ℝ) + 1 = ((n - n' + 1 : ℕ) : ℝ) := hsub_cast.symm
      _ ≤ (((n - 1) / (n' - 1) * (n' - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_mul
      _ = (((n - 1) / (n' - 1) : ℕ) : ℝ) * ((n' : ℝ) - 1) := hmul_cast
      _ ≤ (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ) * ((n' : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hfloor_cast hn'1_pos.le
  have hfl_pos : (0 : ℝ) < (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ) := by
    have hpos_div : (0 : ℝ) < (((n - 1) / (n' - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_pos
    have hfloor_cast :
        (((n - 1) / (n' - 1) : ℕ) : ℝ) ≤
          (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ) := by
      exact_mod_cast hfloor_ge
    linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) - (n' : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    have : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← one_div, div_le_div_iff₀ hfl_pos hden_pos]
  linarith

/-- Sharp repaired pigeonhole product upper bound for $3 \le k$ and $3 \le n' \le n$: multiplying
$\frac{k - 2}{n' - 2}$ by $\lfloor (n - 1) / (n' - 1) \rfloor^{-1}$ yields at most
$\frac{(k - 2)(n' - 1)}{(n' - 2)(n - n' + 1)} \le \frac{2(k - 2)}{n - n' + 1}$. -/
theorem repaired_pigeonhole_bound {k n n' : ℕ} (hk : 3 ≤ k) (hn' : 3 ≤ n') (hn : n' ≤ n) :
    (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ)⁻¹ * (((k : ℝ) - 2) / ((n' : ℝ) - 2)) ≤
      (((k : ℝ) - 2) * ((n' : ℝ) - 1)) / (((n' : ℝ) - 2) * ((n : ℝ) - (n' : ℝ) + 1)) ∧
    (((k : ℝ) - 2) * ((n' : ℝ) - 1)) / (((n' : ℝ) - 2) * ((n : ℝ) - (n' : ℝ) + 1)) ≤
      (2 * ((k : ℝ) - 2)) / ((n : ℝ) - (n' : ℝ) + 1) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn'_real : (3 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
  have hn_real : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have hn'2_pos : (0 : ℝ) < (n' : ℝ) - 2 := by linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) - (n' : ℝ) + 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hinv := one_div_floor_sub_one_div_le_sub_div_add_one hn' hn
    have hfrac_nonneg : (0 : ℝ) ≤ ((k : ℝ) - 2) / ((n' : ℝ) - 2) :=
      div_nonneg hk_nonneg hn'2_pos.le
    calc
      (⌊((n : ℝ) - 1) / ((n' : ℝ) - 1)⌋₊ : ℝ)⁻¹ * (((k : ℝ) - 2) / ((n' : ℝ) - 2))
          ≤ (((n' : ℝ) - 1) / ((n : ℝ) - (n' : ℝ) + 1)) * (((k : ℝ) - 2) / ((n' : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_right hinv hfrac_nonneg
      _ = (((n' : ℝ) - 1) * ((k : ℝ) - 2)) / (((n : ℝ) - (n' : ℝ) + 1) * ((n' : ℝ) - 2)) :=
        div_mul_div_comm _ _ _ _
      _ = (((k : ℝ) - 2) * ((n' : ℝ) - 1)) / (((n' : ℝ) - 2) * ((n : ℝ) - (n' : ℝ) + 1)) := by
        ring
  · have hprod_pos : (0 : ℝ) < ((n' : ℝ) - 2) * ((n : ℝ) - (n' : ℝ) + 1) :=
      mul_pos hn'2_pos hden_pos
    rw [div_le_div_iff₀ hprod_pos hden_pos]
    have hnum : ((k : ℝ) - 2) * ((n' : ℝ) - 1) ≤ (2 * ((k : ℝ) - 2)) * ((n' : ℝ) - 2) := by
      nlinarith
    calc
      ((k : ℝ) - 2) * ((n' : ℝ) - 1) * ((n : ℝ) - (n' : ℝ) + 1)
          ≤ (2 * ((k : ℝ) - 2)) * ((n' : ℝ) - 2) * ((n : ℝ) - (n' : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hnum hden_pos.le
      _ = 2 * ((k : ℝ) - 2) * (((n' : ℝ) - 2) * ((n : ℝ) - (n' : ℝ) + 1)) := by
        ring

end DenominatorInequality

/-! ### Discrepancy 2: Small-$n$ Boundary in Corollary 3.3 -/

section SmallNBoundary

private noncomputable def unitSquareCorners : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 0, planarPoint 1 0, planarPoint 1 1, planarPoint 0 1}

private lemma unitSquareCorners_card : unitSquareCorners.card = 4 := by
  have h01 : planarPoint 0 0 ≠ planarPoint 1 0 := by
    rw [ne_eq, planarPoint_inj]
    norm_num
  have h02 : planarPoint 0 0 ≠ planarPoint 1 1 := by
    rw [ne_eq, planarPoint_inj]
    norm_num
  have h03 : planarPoint 0 0 ≠ planarPoint 0 1 := by
    rw [ne_eq, planarPoint_inj]
    norm_num
  have h12 : planarPoint 1 0 ≠ planarPoint 1 1 := by
    rw [ne_eq, planarPoint_inj]
    norm_num
  have h13 : planarPoint 1 0 ≠ planarPoint 0 1 := by
    rw [ne_eq, planarPoint_inj]
    norm_num
  have h23 : planarPoint 1 1 ≠ planarPoint 0 1 := by
    rw [ne_eq, planarPoint_inj]
    norm_num
  simp only [unitSquareCorners, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.card_insert_of_notMem, Finset.card_singleton, h01, h02, h03, h12, h13, h23,
    not_false_eq_true, and_self]

private lemma unitSquareCorners_subset_unitCoordSquare :
    (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitCoordSquare := by
  intro p hp
  simp only [unitSquareCorners, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp [mem_unitCoordSquare_iff, planarPoint_apply_zero, planarPoint_apply_one]

private lemma convexHull_unitSquareCorners :
    convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) = unitCoordSquare := by
  refine subset_antisymm (convexHull_min unitSquareCorners_subset_unitCoordSquare
    convex_unitCoordSquare) ?_
  intro p hp
  rw [mem_unitCoordSquare_iff, mem_Icc, mem_Icc] at hp
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hp
  have hconv := convex_convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2)))
  have h00 : planarPoint 0 0 ∈
      convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [unitSquareCorners])
  have h10 : planarPoint 1 0 ∈
      convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [unitSquareCorners])
  have h11 : planarPoint 1 1 ∈
      convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [unitSquareCorners])
  have h01 : planarPoint 0 1 ∈
      convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [unitSquareCorners])
  have hbot : (1 - p 0) • planarPoint 0 0 + p 0 • planarPoint 1 0 ∈
      convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) :=
    hconv h00 h10 (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 (p 0))
  have htop : (1 - p 0) • planarPoint 0 1 + p 0 • planarPoint 1 1 ∈
      convexHull ℝ (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) :=
    hconv h01 h11 (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 (p 0))
  have hp_comb :
      (1 - p 1) • ((1 - p 0) • planarPoint 0 0 + p 0 • planarPoint 1 0) +
        p 1 • ((1 - p 0) • planarPoint 0 1 + p 0 • planarPoint 1 1) = p := by
    ext i
    fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one] <;> ring
  rw [← hp_comb]
  exact hconv hbot htop (sub_nonneg.mpr hy1) hy0 (sub_add_cancel 1 (p 1))

private lemma minHullArea_unitSquareCorners : minHullArea 4 unitSquareCorners = 1 := by
  obtain ⟨S, hS, hSeq⟩ := exists_mem_powersetCard_minHullArea_eq
    (by omega : 0 < 4) unitSquareCorners_card.ge
  obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hSeq_set : S = unitSquareCorners :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [unitSquareCorners_card, hScard])
  rw [← hSeq, hSeq_set, convexHull_unitSquareCorners, volume_real_unitCoordSquare]

/-- Exact extremal value $\Delta_4(4) = 1$ on the unit coordinate square $[0, 1]^2$, realized by
its four vertices. -/
theorem heilbronnSquare_four_four_eq_one : heilbronnSquare 4 4 = 1 := by
  refine le_antisymm (heilbronnSquare_le_one 4 4) ?_
  calc
    (1 : ℝ) = minHullArea 4 unitSquareCorners := minHullArea_unitSquareCorners.symm
    _ ≤ heilbronnSquare 4 unitSquareCorners.card :=
      minHullArea_le_heilbronnSquare unitSquareCorners_subset_unitCoordSquare
    _ = heilbronnSquare 4 4 := by rw [unitSquareCorners_card]

/-- At $n = 4$, $\Delta_4(4) = 1 > -\frac{5}{2} = \frac{5 / 2}{4 - 5}$, so the rational bound
$\Delta_4(n) \le \frac{5 / 2}{n - 5}$ requires $n \ge 6$. -/
theorem not_heilbronnSquare_four_four_le_five_halves_div :
    ¬ (heilbronnSquare 4 4 ≤ (5 / 2 : ℝ) / ((4 : ℝ) - 5)) := by
  rw [heilbronnSquare_four_four_eq_one]
  norm_num

/-- Existential witness at $n = 4$ showing that the rational bound
$\Delta_4(n) \le \frac{5 / 2}{n - 5}$ fails when $4 \le n < 6$. -/
theorem counterexample_heilbronnSquare_four_le_five_halves_div :
    ∃ n : ℕ, 4 ≤ n ∧ ¬ (heilbronnSquare 4 n ≤ (5 / 2 : ℝ) / ((n : ℝ) - 5)) :=
  ⟨4, le_rfl, not_heilbronnSquare_four_four_le_five_halves_div⟩

end SmallNBoundary

end Papers.arxiv_2405_12945
