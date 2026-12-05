module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

/-!
# Continuous Comparison Process, Barrier Inequalities, and Blocking Parameters

This module formalizes the 1D potential inequalities, discrete vertical-crossing barrier
bounds, continuous HV-path comparison process, and multiscale matrix/sequence parameters
for `arxiv-2405.14723` (*Competing deterministic growth models in two dimensions*,
Janko Gravner and David Sivakoff).

## Main declarations

- **1D interval distance and barrier potential**:
  - `Papers.arxiv_2405_14723.intervalDist` with `@[simp]` / monotonicity /
    Lipschitz API (`intervalDist_nonneg`, `intervalDist_eq_zero_iff`, `sub_le_intervalDist`,
    `sub_right_le_intervalDist`, `intervalDist_mono_interval`, `abs_intervalDist_sub_le`).
  - `Papers.arxiv_2405_14723.barSequence_potential`,
    `Papers.arxiv_2405_14723.exists_crossing_intPath`,
    `Papers.arxiv_2405_14723.discreteBarrier_potential`,
    `Papers.arxiv_2405_14723.realDiscreteBarrier_potential`.
- **Continuous comparison process**:
  - `Papers.arxiv_2405_14723.IsHVStep`, `hvSeg`, `IsHVPath`, `AvoidsSet`,
    `hvHorizLen`, `contLen`, `contPathLengths`, `contRedAt`, `contRedInit`, `contBlueBars`.
  - Continuous barrier theorem: `contBarrier_potential`, `contBarrier_length_ge`,
    `contBarrier_length_ge_mul`, `contRedAt_subset_le_height`,
    `fst_mem_Icc_of_mem_contRedAt`, `mem_contRedAt_zero_of_mem_Icc`,
    `exists_mem_contRedAt_of_gt`.
- **Blocking matrix, eigenvalue $\lambda > 1$, sequences $(f_\ell, g_\ell, h_\ell, S_\ell)$,
  and witnesses**:
  - `compMatrix`, `compLambda`, `compMatrix_det`, `compMatrix_mulVec_eigenvec_one`,
    `compMatrix_mulVec_eigenvec_lambda`, `one_lt_compLambda_iff`, `one_lt_compLambda`,
    `compConsistency_of_mulVec`.
  - `blockingF`, `blockingG`, `blockingH`, `blockingS` with positivity, consistency,
    telescoping, and geometric-sum identities, plus non-vacuity and `fig:comparison`
    witnesses.

## Source correspondence

Corresponds to `main.tex` (Section 3.1, lines 521-708,
and Figure `\label{fig:comparison}`):
- Continuous comparison paths, lengths, and $\red_t$, $\red_0$, $\blue$ (lines 521-540):
  `IsHVStep`, `hvSeg`, `IsHVPath`, `AvoidsSet`, `hvHorizLen`,
  `contLen`, `contPathLengths`, `contRedAt`, `contRedInit`, `contBlueBars`.
- Escape time $\alpha h$ and horizontal extent $[-h, f + h]$ (line 541):
  `contBarrier_length_ge`, `contBarrier_length_ge_mul`, `contRedAt_subset_le_height`,
  `fst_mem_Icc_of_mem_contRedAt`, `mem_contRedAt_zero_of_mem_Icc`,
  `exists_mem_contRedAt_of_gt`.
- Primed configuration and consistency equations (`\label{continuous_red_prime}`, lines 643-682):
  `compMatrix`, `compLambda`, `compMatrix_det`, `compMatrix_mulVec_eigenvec_one`,
  `compMatrix_mulVec_eigenvec_lambda`, `one_lt_compLambda`, `compConsistency_of_mulVec`.
- Geometric blocking sequences $(f_\ell, g_\ell, h_\ell, S_\ell)$ (lines 696-701):
  `blockingF`, `blockingG`, `blockingH`, `blockingS`.
- Illustration with $\alpha = 1$, $m = 3$, $\lambda = 5/4$ (`\label{fig:comparison}`,
  lines 543-638): `compLambda_one_three`, `not_mem_contRedAt_figComparison`,
  `exists_mem_contRedAt_figComparison`.

## Formalization Notes

In `main.tex` line 700, the shift sequence is written as
"$S_0 = 0$ and $S_{\ell+1} = S_\ell - h_\ell$ for $\ell \ge 1$". That lower bound
$\ell \ge 1$ is an off-by-one typo for $\ell \ge 0$, as required by Figure
`\label{fig:comparison}` (lines 584-596, showing $-h$ at layer $1$), line 707, and
line 764 (using $[S_1, S_1 + f_1] = [-h_0, f_1 - h_0]$). Here `blockingS` defines
`blockingS α m (ℓ + 1) = blockingS α m ℓ - blockingH α m ℓ` for all `ℓ ≥ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

section IntervalDistAndPotentials

/-- Distance from `x` to `[L, R]`, defined as `max 0 (max (L - x) (x - R))`. -/
def intervalDist (x L R : ℝ) : ℝ := max 0 (max (L - x) (x - R))

/-- Definitional expansion of `intervalDist`. -/
lemma intervalDist_def (x L R : ℝ) : intervalDist x L R = max 0 (max (L - x) (x - R)) := rfl

/-- `intervalDist x L R` is always nonnegative. -/
@[simp] lemma intervalDist_nonneg (x L R : ℝ) : 0 ≤ intervalDist x L R := le_max_left 0 _

/-- `intervalDist x L R = 0` holds iff `L ≤ x ∧ x ≤ R`. -/
@[simp] lemma intervalDist_eq_zero_iff (x L R : ℝ) :
    intervalDist x L R = 0 ↔ L ≤ x ∧ x ≤ R := by
  rw [intervalDist_def, max_eq_left_iff, max_le_iff, sub_nonpos, sub_nonpos]

/-- `intervalDist x L R = 0` whenever `L ≤ x` and `x ≤ R`. -/
@[simp] lemma intervalDist_of_mem {x L R : ℝ} (hL : L ≤ x) (hR : x ≤ R) :
    intervalDist x L R = 0 := (intervalDist_eq_zero_iff x L R).mpr ⟨hL, hR⟩

/-- Evaluation of `intervalDist x L R` to the left of `L ≤ R`. -/
@[simp] lemma intervalDist_of_le_left {x L R : ℝ} (hxL : x ≤ L) (hLR : L ≤ R) :
    intervalDist x L R = L - x := by
  rw [intervalDist_def, max_eq_left (by linarith : x - R ≤ L - x),
    max_eq_right (sub_nonneg.mpr hxL)]

/-- Evaluation of `intervalDist x L R` to the right of `L ≤ R`. -/
@[simp] lemma intervalDist_of_right_le {x L R : ℝ} (hRx : R ≤ x) (hLR : L ≤ R) :
    intervalDist x L R = x - R := by
  rw [intervalDist_def, max_eq_right (by linarith : L - x ≤ x - R),
    max_eq_right (sub_nonneg.mpr hRx)]

/-- Left linear lower bound `L - x ≤ intervalDist x L R`. -/
lemma sub_le_intervalDist (x L R : ℝ) : L - x ≤ intervalDist x L R :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Right linear lower bound `x - R ≤ intervalDist x L R`. -/
lemma sub_right_le_intervalDist (x L R : ℝ) : x - R ≤ intervalDist x L R :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Widening the interval decreases `intervalDist`. -/
lemma intervalDist_mono_interval {x L L' R R' : ℝ} (hL : L' ≤ L) (hR : R ≤ R') :
    intervalDist x L' R' ≤ intervalDist x L R := by
  rw [intervalDist_def, intervalDist_def]
  exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))

private lemma intervalDist_sub_le_abs_aux (x y L R : ℝ) :
    intervalDist x L R - intervalDist y L R ≤ |x - y| := by
  rw [intervalDist_def]
  refine sub_le_iff_le_add.mpr (max_le ?_ (max_le ?_ ?_))
  · linarith [intervalDist_nonneg y L R, abs_nonneg (x - y)]
  · linarith [sub_le_intervalDist y L R, neg_le_abs (x - y)]
  · linarith [sub_right_le_intervalDist y L R, le_abs_self (x - y)]

/-- `x ↦ intervalDist x L R` is `1`-Lipschitz. -/
lemma abs_intervalDist_sub_le (x y L R : ℝ) :
    |intervalDist x L R - intervalDist y L R| ≤ |x - y| :=
  abs_sub_le_iff.mpr ⟨intervalDist_sub_le_abs_aux x y L R,
    by simpa only [abs_sub_comm] using intervalDist_sub_le_abs_aux y x L R⟩

/-- Upper bound for `intervalDist` when `y ∈ [L, R]`. -/
lemma intervalDist_le_abs_sub {x y L R : ℝ} (hL : L ≤ y) (hR : y ≤ R) :
    intervalDist x L R ≤ |x - y| := by
  have h := abs_intervalDist_sub_le x y L R
  rw [intervalDist_of_mem hL hR, sub_zero, abs_of_nonneg (intervalDist_nonneg x L R)] at h
  exact h

private lemma abs_sub_le_sum_Ico (w : ℕ → ℝ) :
    ∀ a b : ℕ, a ≤ b → |w b - w a| ≤ ∑ k ∈ Finset.Ico a b, |w (k + 1) - w k|
  | a, 0, hab => by have ha : a = 0 := Nat.le_zero.mp hab; subst ha; simp
  | a, b + 1, hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      have ih := abs_sub_le_sum_Ico w a b hle
      rw [Finset.sum_Ico_succ_top hle]
      exact le_trans (abs_sub_le (w (b + 1)) (w b) (w a)) (by linarith)

private lemma exists_nat_jump (P : ℕ → Prop) :
    ∀ n : ℕ, P 0 → ¬ P n → ∃ k < n, P k ∧ ¬ P (k + 1)
  | 0, h0, hn => absurd h0 hn
  | n + 1, h0, hn => by
    by_cases hPn : P n
    · exact ⟨n, Nat.lt_succ_self n, hPn, hn⟩
    · obtain ⟨k, hk, hPk, hPk1⟩ := exists_nat_jump P n h0 hPn
      exact ⟨k, Nat.lt_succ_of_lt hk, hPk, hPk1⟩

private lemma exists_nat_least (P : ℕ → Prop) :
    ∀ n : ℕ, (∃ j ≤ n, P j) → ∃ i ≤ n, P i ∧ ∀ j < i, ¬ P j
  | 0, ⟨j, hj, hPj⟩ => by
    have hj0 : j = 0 := Nat.le_zero.mp hj; subst hj0
    exact ⟨0, le_rfl, hPj, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, ⟨j, hj, hPj⟩ => by
    by_cases hprev : ∃ k ≤ n, P k
    · obtain ⟨i, hi, hPi, hmin⟩ := exists_nat_least P n hprev
      exact ⟨i, Nat.le_succ_of_le hi, hPi, hmin⟩
    · have hjn : j = n + 1 :=
        by_contra fun hne ↦ hprev ⟨j, Nat.lt_succ_iff.mp (lt_of_le_of_ne hj hne), hPj⟩
      subst hjn
      exact ⟨n + 1, le_rfl, hPj, fun k hk hPk ↦ hprev ⟨k, Nat.lt_succ_iff.mp hk, hPk⟩⟩

private lemma barSequence_middle_step {L R L' R' hEff : ℝ} (x₀ u v xₙ : ℝ)
    (hh : 0 ≤ hEff) (hL : L' + hEff ≤ L) (hR : R ≤ R' - hEff) (huv : hEff ≤ u - v) :
    hEff + intervalDist xₙ L' R' ≤ intervalDist x₀ L R + (|u - x₀| + (u - v) + |xₙ - v|) := by
  rw [intervalDist_def xₙ L' R', add_max, add_max]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith [intervalDist_nonneg x₀ L R, abs_nonneg (u - x₀), abs_nonneg (xₙ - v)]
  · linarith [sub_le_intervalDist x₀ L R, neg_le_abs (u - x₀), neg_le_abs (xₙ - v)]
  · linarith [sub_right_le_intervalDist x₀ L R, le_abs_self (u - x₀), le_abs_self (xₙ - v)]

private lemma exists_bar_jump {m : ℕ} (hm : 0 < m) {a b w : Fin m → ℝ}
    (hw : ∀ k : Fin m, w k < a k ∨ b k < w k) (h0 : ¬ w ⟨0, hm⟩ < a ⟨0, hm⟩)
    (hlast : ¬ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    ∃ k : Fin (m - 1),
      b ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩ <
        w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩ ∧
      w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ < a ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
  let P : ℕ → Prop := fun j ↦ if hj : j < m then b ⟨j, hj⟩ < w ⟨j, hj⟩ else False
  have hP0 : P 0 := by simp only [P, hm, ↓reduceDIte]; exact (hw ⟨0, hm⟩).resolve_left h0
  have hnP : ¬ P (m - 1) := by
    simp only [P, Nat.sub_lt hm zero_lt_one, ↓reduceDIte]; exact hlast
  obtain ⟨k, hk, hPk, hPk1⟩ := exists_nat_jump P (m - 1) hP0 hnP
  have hk_m : k < m := Nat.lt_of_lt_of_le hk (Nat.sub_le m 1)
  have hk1_m : k + 1 < m := Nat.add_lt_of_lt_sub hk
  refine ⟨⟨k, hk⟩, by simpa only [P, hk_m, ↓reduceDIte] using hPk, ?_⟩
  exact (hw ⟨k + 1, hk1_m⟩).resolve_right (by simpa only [P, hk1_m, ↓reduceDIte] using hPk1)

/-- General 1D barrier potential inequality across `m` bars `[a k, b k]` with overlap `hEff`
and endpoint slacks `δ₀, δ₁`. -/
theorem barSequence_potential {m : ℕ} (hm : 0 < m)
    {L R L' R' hEff δ₀ δ₁ : ℝ}
    (hLR' : L' ≤ R') (hh : 0 ≤ hEff) (hL : L' + hEff ≤ L) (hR : R ≤ R' - hEff)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    {a b : Fin m → ℝ}
    (ha₀ : a ⟨0, hm⟩ ≤ L' + δ₀)
    (hb_last : R' - δ₁ ≤ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, hEff ≤ b k - a ⟨k.1 + 1, hk⟩)
    {x₀ xₙ : ℝ} {w : Fin m → ℝ}
    (hw : ∀ k : Fin m, w k < a k ∨ b k < w k) :
    hEff - 2 * max δ₀ δ₁ + intervalDist xₙ L' R' ≤
      intervalDist x₀ L R +
        (|w ⟨0, hm⟩ - x₀| +
          (∑ k : Fin (m - 1),
            |w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
              w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩|) +
          |xₙ - w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩|) := by
  let wNat : ℕ → ℝ := fun k ↦ if hk : k < m then w ⟨k, hk⟩ else 0
  have hwNat : ∀ (k : ℕ) (hk : k < m), wNat k = w ⟨k, hk⟩ := fun k hk ↦ by
    simp only [wNat, hk, ↓reduceDIte]
  have hsum_eq :
      (∑ k : Fin (m - 1),
        |w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
          w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩|) =
        ∑ k ∈ Finset.Ico 0 (m - 1), |wNat (k + 1) - wNat k| := by
    have h1 :
        (∑ k : Fin (m - 1),
          |w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
            w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩|) =
          ∑ k : Fin (m - 1), |wNat (k.1 + 1) - wNat k.1| :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hwNat (k.1 + 1) (Nat.add_lt_of_lt_sub k.2),
          hwNat k.1 (Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1))]
    rw [h1, Fin.sum_univ_eq_sum_range (f := fun k ↦ |wNat (k + 1) - wNat k|),
      Nat.Ico_zero_eq_range]
  rw [hsum_eq]
  by_cases hleft : w ⟨0, hm⟩ < a ⟨0, hm⟩
  · have hdist_w0 : intervalDist (w ⟨0, hm⟩) L' R' ≤ L' - w ⟨0, hm⟩ + 2 * δ₀ := by
      rw [intervalDist_def]; exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hdist_xn := abs_intervalDist_sub_le xₙ (w ⟨0, hm⟩) L' R'
    have htri := abs_sub_le_sum_Ico wNat 0 (m - 1) (Nat.zero_le _)
    rw [hwNat 0 hm, hwNat (m - 1) (Nat.sub_lt hm zero_lt_one)] at htri
    have hxn_w0 := abs_sub_le xₙ (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (w ⟨0, hm⟩)
    have hL_x0 := sub_le_intervalDist x₀ L R
    have hx0_w0 : x₀ - w ⟨0, hm⟩ ≤ |w ⟨0, hm⟩ - x₀| := by linarith [neg_le_abs (w ⟨0, hm⟩ - x₀)]
    have hmax : δ₀ ≤ max δ₀ δ₁ := le_max_left δ₀ δ₁
    linarith [le_abs_self (intervalDist xₙ L' R' - intervalDist (w ⟨0, hm⟩) L' R')]
  · by_cases hright :
        b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    · have hdist_wlast :
          intervalDist (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) L' R' ≤
            w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - R' + 2 * δ₁ := by
        rw [intervalDist_def]; exact max_le (by linarith) (max_le (by linarith) (by linarith))
      have hdist_xn :=
        abs_intervalDist_sub_le xₙ (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) L' R'
      have htri := abs_sub_le_sum_Ico wNat 0 (m - 1) (Nat.zero_le _)
      rw [hwNat 0 hm, hwNat (m - 1) (Nat.sub_lt hm zero_lt_one)] at htri
      have hwlast_x0 := abs_sub_le (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (w ⟨0, hm⟩) x₀
      have hR_x0 := sub_right_le_intervalDist x₀ L R
      have hwlast_x0' := le_abs_self (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - x₀)
      have hmax : δ₁ ≤ max δ₀ δ₁ := le_max_right δ₀ δ₁
      linarith [le_abs_self
        (intervalDist xₙ L' R' - intervalDist (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) L' R')]
    · obtain ⟨k, hk_b, hk_a⟩ := exists_bar_jump hm hw hleft hright
      have huv : hEff ≤
          w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩ -
            w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
        linarith [hgap ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩ (Nat.add_lt_of_lt_sub k.2)]
      have hmid := barSequence_middle_step x₀
        (w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩)
        (w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) xₙ hh hL hR huv
      have h1 := abs_sub_le_sum_Ico wNat 0 k.1 (Nat.zero_le _)
      rw [hwNat 0 hm, hwNat k.1 (Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1))] at h1
      have h2 := abs_sub_le_sum_Ico wNat (k.1 + 1) (m - 1) k.2
      rw [hwNat (k.1 + 1) (Nat.add_lt_of_lt_sub k.2),
        hwNat (m - 1) (Nat.sub_lt hm zero_lt_one)] at h2
      have hA := Finset.sum_Ico_consecutive (f := fun j ↦ |wNat (j + 1) - wNat j|)
        (Nat.zero_le k.1) (Nat.le_of_lt k.2)
      have hB := Finset.sum_Ico_consecutive (f := fun j ↦ |wNat (j + 1) - wNat j|)
        (Nat.le_succ k.1) k.2
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton,
        hwNat (k.1 + 1) (Nat.add_lt_of_lt_sub k.2),
        hwNat k.1 (Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1))] at hB
      have htri_left := abs_sub_le (w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩) (w ⟨0, hm⟩) x₀
      have htri_right := abs_sub_le xₙ (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
        (w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
      have huv_abs :
          w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩ -
              w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ ≤
            |w ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
              w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hmax_nn : 0 ≤ max δ₀ δ₁ := le_trans hδ₀ (le_max_left δ₀ δ₁)
      linarith

end IntervalDistAndPotentials

section ContinuousComparisonDefs

/-- Horizontal-or-vertical step relation between two points in `ℝ × ℝ`. -/
def IsHVStep (u v : ℝ × ℝ) : Prop := u.1 = v.1 ∨ u.2 = v.2

@[simp, grind =] lemma isHVStep_iff {u v : ℝ × ℝ} :
    IsHVStep u v ↔ u.1 = v.1 ∨ u.2 = v.2 := Iff.rfl

lemma isHVStep_refl (u : ℝ × ℝ) : IsHVStep u u := Or.inl rfl
lemma isHVStep_symm {u v : ℝ × ℝ} (h : IsHVStep u v) : IsHVStep v u := h.imp Eq.symm Eq.symm
lemma isHVStep_comm (u v : ℝ × ℝ) : IsHVStep u v ↔ IsHVStep v u := ⟨isHVStep_symm, isHVStep_symm⟩

/-- Positive and negative witnesses for `IsHVStep` on `ℝ × ℝ`. -/
theorem exists_isHVStep_and_not : ∃ u v w : ℝ × ℝ, IsHVStep u v ∧ ¬ IsHVStep u w :=
  ⟨(0, 0), (1, 0), (1, 1), Or.inr rfl, by norm_num⟩

/-- Closed line segment between `u` and `v` in `ℝ × ℝ`. -/
def hvSeg (u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | ∃ t ∈ Set.Icc (0 : ℝ) 1, w = ((1 - t) * u.1 + t * v.1, (1 - t) * u.2 + t * v.2)}

lemma hvSeg_def (u v : ℝ × ℝ) :
    hvSeg u v = {w | ∃ t ∈ Set.Icc (0 : ℝ) 1,
      w = ((1 - t) * u.1 + t * v.1, (1 - t) * u.2 + t * v.2)} := rfl

@[simp, grind =] lemma mem_hvSeg_iff {u v w : ℝ × ℝ} :
    w ∈ hvSeg u v ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      w = ((1 - t) * u.1 + t * v.1, (1 - t) * u.2 + t * v.2) := Iff.rfl

lemma left_mem_hvSeg (u v : ℝ × ℝ) : u ∈ hvSeg u v :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by ext <;> ring⟩

lemma right_mem_hvSeg (u v : ℝ × ℝ) : v ∈ hvSeg u v :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by ext <;> ring⟩

lemma hvSeg_symm (u v : ℝ × ℝ) : hvSeg u v = hvSeg v u := by
  ext w; constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ <;>
    exact ⟨1 - t, ⟨sub_nonneg.mpr ht1, sub_le_self 1 ht0⟩, by ext <;> ring⟩

@[simp] lemma hvSeg_self (u : ℝ × ℝ) : hvSeg u u = {u} := by
  ext w; constructor
  · rintro ⟨t, _, rfl⟩; simp only [Set.mem_singleton_iff]; ext <;> ring
  · intro hw; rw [Set.mem_singleton_iff] at hw; subst hw; exact left_mem_hvSeg w w

lemma fst_eq_of_mem_hvSeg {u v w : ℝ × ℝ} (huv : u.1 = v.1) (hw : w ∈ hvSeg u v) : w.1 = u.1 := by
  rcases hw with ⟨t, _, rfl⟩; dsimp only; rw [huv]; ring

lemma snd_eq_of_mem_hvSeg {u v w : ℝ × ℝ} (huv : u.2 = v.2) (hw : w ∈ hvSeg u v) : w.2 = u.2 := by
  rcases hw with ⟨t, _, rfl⟩; dsimp only; rw [huv]; ring

lemma mem_hvSeg_of_between_snd {u v : ℝ × ℝ} {y : ℝ} (hstep : IsHVStep u v)
    (huy : u.2 ≤ y) (hyv : y ≤ v.2) (huv : u.2 < v.2) : (u.1, y) ∈ hvSeg u v := by
  have hx : u.1 = v.1 := hstep.resolve_right (ne_of_lt huv)
  have hpos : 0 < v.2 - u.2 := sub_pos.mpr huv
  refine ⟨(y - u.2) / (v.2 - u.2),
    ⟨div_nonneg (sub_nonneg.mpr huy) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
  ext <;> dsimp only
  · rw [hx]; ring
  · field_simp [hpos.ne']; ring

/-- An HV-path is a nonempty list of points in `ℝ × ℝ` whose steps satisfy `IsHVStep`. -/
def IsHVPath (γ : List (ℝ × ℝ)) : Prop := γ ≠ [] ∧ List.IsChain IsHVStep γ

lemma isHVPath_def (γ : List (ℝ × ℝ)) : IsHVPath γ ↔ γ ≠ [] ∧ List.IsChain IsHVStep γ := Iff.rfl
@[simp] lemma isHVPath_nil : ¬ IsHVPath [] := fun h ↦ h.1 rfl
@[simp] lemma isHVPath_singleton (u : ℝ × ℝ) : IsHVPath [u] :=
  ⟨List.cons_ne_nil u [], List.isChain_singleton u⟩

@[simp] lemma isHVPath_cons_cons (u v : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    IsHVPath (u :: v :: rest) ↔ IsHVStep u v ∧ IsHVPath (v :: rest) := by
  simp only [isHVPath_def, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and,
    List.isChain_cons_cons]

lemma IsHVPath.nonempty {γ : List (ℝ × ℝ)} (h : IsHVPath γ) : γ ≠ [] := h.1
lemma IsHVPath.isChain {γ : List (ℝ × ℝ)} (h : IsHVPath γ) : List.IsChain IsHVStep γ := h.2

lemma IsHVPath.reverse {γ : List (ℝ × ℝ)} (h : IsHVPath γ) : IsHVPath γ.reverse :=
  ⟨List.reverse_ne_nil_iff.mpr h.1, List.isChain_reverse.mpr (h.2.imp fun _ _ ↦ isHVStep_symm)⟩

@[simp] lemma isHVPath_reverse_iff (γ : List (ℝ × ℝ)) : IsHVPath γ.reverse ↔ IsHVPath γ :=
  ⟨fun h ↦ by simpa only [List.reverse_reverse] using h.reverse, IsHVPath.reverse⟩

/-- Positive and negative witnesses for `IsHVPath`. -/
theorem exists_isHVPath_and_not : ∃ γ₁ γ₂ : List (ℝ × ℝ), IsHVPath γ₁ ∧ ¬ IsHVPath γ₂ :=
  ⟨[(0, 0), (1, 0), (1, 2)], [(0, 0), (1, 1)], by simp, by simp⟩

/-- A path `γ` avoids `B` if every vertex lies outside `B` and every adjacent segment
`hvSeg u v` is disjoint from `B`. -/
def AvoidsSet (γ : List (ℝ × ℝ)) (B : Set (ℝ × ℝ)) : Prop :=
  (∀ u ∈ γ, u ∉ B) ∧ List.IsChain (fun u v ↦ Disjoint (hvSeg u v) B) γ

lemma avoidsSet_def (γ : List (ℝ × ℝ)) (B : Set (ℝ × ℝ)) :
    AvoidsSet γ B ↔ (∀ u ∈ γ, u ∉ B) ∧ List.IsChain (fun u v ↦ Disjoint (hvSeg u v) B) γ :=
  Iff.rfl

@[simp] lemma avoidsSet_nil (B : Set (ℝ × ℝ)) : AvoidsSet [] B := by simp [avoidsSet_def]
@[simp] lemma avoidsSet_singleton (u : ℝ × ℝ) (B : Set (ℝ × ℝ)) :
    AvoidsSet [u] B ↔ u ∉ B := by simp [avoidsSet_def]

@[simp] lemma avoidsSet_cons_cons (u v : ℝ × ℝ) (rest : List (ℝ × ℝ)) (B : Set (ℝ × ℝ)) :
    AvoidsSet (u :: v :: rest) B ↔ Disjoint (hvSeg u v) B ∧ AvoidsSet (v :: rest) B := by
  simp only [avoidsSet_def, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  exact ⟨fun ⟨⟨_, hr⟩, hd, hc⟩ ↦ ⟨hd, hr, hc⟩,
    fun ⟨hd, hr, hc⟩ ↦ ⟨⟨Set.disjoint_left.mp hd (left_mem_hvSeg u v), hr⟩, hd, hc⟩⟩

lemma AvoidsSet.mono {γ : List (ℝ × ℝ)} {B₁ B₂ : Set (ℝ × ℝ)}
    (hsub : B₁ ⊆ B₂) (h : AvoidsSet γ B₂) : AvoidsSet γ B₁ :=
  ⟨fun u hu huB ↦ h.1 u hu (hsub huB), h.2.imp fun _ _ hdisj ↦ hdisj.mono_right hsub⟩

lemma AvoidsSet.reverse {γ : List (ℝ × ℝ)} {B : Set (ℝ × ℝ)} (h : AvoidsSet γ B) :
    AvoidsSet γ.reverse B :=
  ⟨fun u hu ↦ h.1 u (List.mem_reverse.mp hu),
    List.isChain_reverse.mpr (h.2.imp fun u v hd ↦ by simpa only [hvSeg_symm] using hd)⟩

@[simp] lemma avoidsSet_reverse_iff (γ : List (ℝ × ℝ)) (B : Set (ℝ × ℝ)) :
    AvoidsSet γ.reverse B ↔ AvoidsSet γ B :=
  ⟨fun h ↦ by simpa only [List.reverse_reverse] using h.reverse, AvoidsSet.reverse⟩

/-- Positive and negative witnesses for `AvoidsSet`. -/
theorem exists_avoidsSet_and_not :
    ∃ (γ : List (ℝ × ℝ)) (B₁ B₂ : Set (ℝ × ℝ)), AvoidsSet γ B₁ ∧ ¬ AvoidsSet γ B₂ :=
  ⟨[(0, 0), (1, 0)], {(2, 0)}, {(0, 0)},
    by
      rw [avoidsSet_cons_cons, avoidsSet_singleton]
      refine ⟨Set.disjoint_singleton_right.mpr ?_, by simp⟩
      rintro ⟨t, ⟨ht0, ht1⟩, h⟩
      have hx := congrArg Prod.fst h; dsimp only at hx; linarith,
    fun h ↦ h.1 (0, 0) (by simp) rfl⟩

/-- Total horizontal displacement along a polygonal path `γ : List (ℝ × ℝ)`. -/
def hvHorizLen : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => |v.1 - u.1| + hvHorizLen (v :: rest)

@[simp] lemma hvHorizLen_nil : hvHorizLen [] = 0 := rfl
@[simp] lemma hvHorizLen_singleton (u : ℝ × ℝ) : hvHorizLen [u] = 0 := rfl
@[simp] lemma hvHorizLen_cons_cons (u v : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    hvHorizLen (u :: v :: rest) = |v.1 - u.1| + hvHorizLen (v :: rest) := rfl

lemma hvHorizLen_nonneg : ∀ γ : List (ℝ × ℝ), 0 ≤ hvHorizLen γ
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: v :: rest => add_nonneg (abs_nonneg _) (hvHorizLen_nonneg (v :: rest))

lemma hvHorizLen_append :
    ∀ (γ₁ γ₂ : List (ℝ × ℝ)) (h₁ : γ₁ ≠ []) (h₂ : γ₂ ≠ []),
      hvHorizLen (γ₁ ++ γ₂) =
        hvHorizLen γ₁ + |(γ₂.head h₂).1 - (γ₁.getLast h₁).1| + hvHorizLen γ₂
  | [], _, h₁, _ => absurd rfl h₁
  | _, [], _, h₂ => absurd rfl h₂
  | [_], v :: _, _, _ => by simp
  | u :: v :: r, γ₂, _, h₂ => by
    have ih := hvHorizLen_append (v :: r) γ₂ (List.cons_ne_nil v r) h₂
    rw [List.cons_append, List.cons_append, hvHorizLen_cons_cons, ← List.cons_append, ih,
      hvHorizLen_cons_cons, List.getLast_cons (List.cons_ne_nil v r)]
    ring

lemma hvHorizLen_reverse : ∀ γ : List (ℝ × ℝ), hvHorizLen γ.reverse = hvHorizLen γ
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    have ih := hvHorizLen_reverse (v :: rest)
    rw [List.reverse_cons,
      hvHorizLen_append (v :: rest).reverse [u]
        (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil v rest)) (List.cons_ne_nil u [])]
    have hlast : ((v :: rest).reverse.getLast
        (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil v rest))) = v := by simp
    rw [ih, hlast, List.head_cons, hvHorizLen_singleton, add_zero, abs_sub_comm,
      hvHorizLen_cons_cons, add_comm]

lemma hvHorizLen_eq_sum_Ico :
    ∀ γ : List (ℝ × ℝ),
      hvHorizLen γ = ∑ i ∈ Finset.Ico 0 (γ.length - 1),
        |(γ[i + 1]?.getD (0, 0)).1 - (γ[i]?.getD (0, 0)).1|
  | [] => by simp
  | [_] => by simp
  | u :: v :: rest => by
    have ih := hvHorizLen_eq_sum_Ico (v :: rest)
    rw [hvHorizLen_cons_cons, ih]
    have hlen : (u :: v :: rest).length - 1 = rest.length + 1 := by simp
    have hlen2 : (v :: rest).length - 1 = rest.length := by simp
    rw [hlen, hlen2]
    have hconsec := Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos rest.length)
      (fun i ↦ |((u :: v :: rest)[i + 1]?.getD (0, 0)).1 -
        ((u :: v :: rest)[i]?.getD (0, 0)).1|)
    rw [Nat.succ_eq_add_one] at hconsec
    rw [hconsec]
    rw [← Finset.sum_Ico_add (f := fun i ↦
      |((u :: v :: rest)[i + 1]?.getD (0, 0)).1 -
        ((u :: v :: rest)[i]?.getD (0, 0)).1|) 0 rest.length 1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_comm 1 i, List.getElem?_cons_succ, List.getElem?_cons_succ]

lemma hvHorizLen_le_mul_of_isChain {c : ℝ} :
    ∀ {γ : List (ℝ × ℝ)}, List.IsChain (fun u v : ℝ × ℝ ↦ |v.1 - u.1| ≤ c) γ →
      hvHorizLen γ ≤ ((γ.length - 1 : ℕ) : ℝ) * c
  | [], _ => by simp
  | [_], _ => by simp
  | u :: v :: rest, h => by
    rw [List.isChain_cons_cons] at h
    have ih := hvHorizLen_le_mul_of_isChain h.2
    have hlen1 : ((u :: v :: rest).length - 1 : ℕ) = rest.length + 1 := by simp
    have hlen2 : ((v :: rest).length - 1 : ℕ) = rest.length := by simp
    rw [hvHorizLen_cons_cons, hlen1]; rw [hlen2] at ih; push_cast; linarith [h.1]

/-- Continuous comparison path length `contLen α γ = α * hvHorizLen γ`. -/
def contLen (α : ℝ) (γ : List (ℝ × ℝ)) : ℝ := α * hvHorizLen γ

lemma contLen_def (α : ℝ) (γ : List (ℝ × ℝ)) : contLen α γ = α * hvHorizLen γ := rfl
@[simp, grind =] lemma contLen_apply (α : ℝ) (γ : List (ℝ × ℝ)) :
    contLen α γ = α * hvHorizLen γ := rfl

lemma contLen_nonneg {α : ℝ} (hα : 0 ≤ α) (γ : List (ℝ × ℝ)) : 0 ≤ contLen α γ :=
  mul_nonneg hα (hvHorizLen_nonneg γ)

lemma contLen_append (α : ℝ) (γ₁ γ₂ : List (ℝ × ℝ)) (h₁ : γ₁ ≠ []) (h₂ : γ₂ ≠ []) :
    contLen α (γ₁ ++ γ₂) =
      contLen α γ₁ + α * |(γ₂.head h₂).1 - (γ₁.getLast h₁).1| + contLen α γ₂ := by
  rw [contLen_def, hvHorizLen_append γ₁ γ₂ h₁ h₂]; simp only [contLen_apply]; ring

lemma contLen_reverse (α : ℝ) (γ : List (ℝ × ℝ)) : contLen α γ.reverse = contLen α γ := by
  simp only [contLen_apply, hvHorizLen_reverse]

/-- Set of lengths of avoiding HV-paths starting in `red₀` and ending at `z`. -/
def contPathLengths (α : ℝ) (red₀ blue : Set (ℝ × ℝ)) (z : ℝ × ℝ) : Set ℝ :=
  {r | ∃ γ : List (ℝ × ℝ), ∃ hγ : IsHVPath γ,
    γ.head hγ.nonempty ∈ red₀ ∧ γ.getLast hγ.nonempty = z ∧
    AvoidsSet γ blue ∧ contLen α γ = r}

lemma contPathLengths_def (α : ℝ) (red₀ blue : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    contPathLengths α red₀ blue z =
      {r | ∃ γ : List (ℝ × ℝ), ∃ hγ : IsHVPath γ,
        γ.head hγ.nonempty ∈ red₀ ∧ γ.getLast hγ.nonempty = z ∧
        AvoidsSet γ blue ∧ contLen α γ = r} := rfl

@[simp, grind =] lemma mem_contPathLengths_iff {α : ℝ} {red₀ blue : Set (ℝ × ℝ)}
    {z : ℝ × ℝ} {r : ℝ} :
    r ∈ contPathLengths α red₀ blue z ↔
      ∃ γ : List (ℝ × ℝ), ∃ hγ : IsHVPath γ,
        γ.head hγ.nonempty ∈ red₀ ∧ γ.getLast hγ.nonempty = z ∧
        AvoidsSet γ blue ∧ contLen α γ = r := Iff.rfl

lemma bddBelow_contPathLengths {α : ℝ} (hα : 0 ≤ α) (red₀ blue : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    BddBelow (contPathLengths α red₀ blue z) := by
  refine ⟨0, fun r hr ↦ ?_⟩; rcases hr with ⟨γ, _, _, _, _, rfl⟩; exact contLen_nonneg hα γ

lemma mem_contPathLengths_reverse_iff {α : ℝ} {red₀ blue : Set (ℝ × ℝ)} {z : ℝ × ℝ} {r : ℝ} :
    r ∈ contPathLengths α red₀ blue z ↔
      ∃ γ : List (ℝ × ℝ), ∃ hγ : IsHVPath γ,
        γ.head hγ.nonempty = z ∧ γ.getLast hγ.nonempty ∈ red₀ ∧
        AvoidsSet γ blue ∧ contLen α γ = r := by
  constructor <;> rintro ⟨γ, hγ, hhead, hlast, hav, hlen⟩ <;>
    exact ⟨γ.reverse, hγ.reverse, by simpa [List.head_reverse] using hlast,
      by simpa [List.getLast_reverse] using hhead, hav.reverse,
      by simpa only [contLen_reverse] using hlen⟩

/-- Set of red points at time `t` in the continuous comparison process, guarding `sInf ∅ = 0`
via explicit nonemptiness of `contPathLengths`. -/
def contRedAt (α : ℝ) (red₀ blue : Set (ℝ × ℝ)) (t : ℝ) : Set (ℝ × ℝ) :=
  {z | (contPathLengths α red₀ blue z).Nonempty ∧ sInf (contPathLengths α red₀ blue z) ≤ t}

lemma contRedAt_def (α : ℝ) (red₀ blue : Set (ℝ × ℝ)) (t : ℝ) :
    contRedAt α red₀ blue t =
      {z | (contPathLengths α red₀ blue z).Nonempty ∧
        sInf (contPathLengths α red₀ blue z) ≤ t} := rfl

@[simp, grind =] lemma mem_contRedAt_iff {α : ℝ} {red₀ blue : Set (ℝ × ℝ)} {t : ℝ}
    {z : ℝ × ℝ} :
    z ∈ contRedAt α red₀ blue t ↔
      (contPathLengths α red₀ blue z).Nonempty ∧
        sInf (contPathLengths α red₀ blue z) ≤ t := Iff.rfl

lemma mem_contRedAt_of_le {α : ℝ} (hα : 0 ≤ α) {red₀ blue : Set (ℝ × ℝ)} {t : ℝ}
    {z : ℝ × ℝ} {γ : List (ℝ × ℝ)} (hγ : IsHVPath γ) (hhead : γ.head hγ.nonempty ∈ red₀)
    (hlast : γ.getLast hγ.nonempty = z) (hav : AvoidsSet γ blue) (hlen : contLen α γ ≤ t) :
    z ∈ contRedAt α red₀ blue t := by
  have hmem : contLen α γ ∈ contPathLengths α red₀ blue z := ⟨γ, hγ, hhead, hlast, hav, rfl⟩
  exact ⟨⟨contLen α γ, hmem⟩,
    le_trans (csInf_le (bddBelow_contPathLengths hα red₀ blue z) hmem) hlen⟩

lemma contRedInit_subset_contRedAt {α : ℝ} (hα : 0 ≤ α) (red₀ blue : Set (ℝ × ℝ))
    {t : ℝ} (ht : 0 ≤ t) : red₀ \ blue ⊆ contRedAt α red₀ blue t := by
  rintro z ⟨hz₀, hzB⟩
  exact mem_contRedAt_of_le hα (isHVPath_singleton z) hz₀ rfl
    ((avoidsSet_singleton z blue).mpr hzB) (by simpa using ht)

lemma contRedAt_mono_time {α : ℝ} {red₀ blue : Set (ℝ × ℝ)} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    contRedAt α red₀ blue t₁ ⊆ contRedAt α red₀ blue t₂ :=
  fun _ ⟨hne, hle⟩ ↦ ⟨hne, le_trans hle ht⟩

lemma contRedAt_mono_init {α : ℝ} (hα : 0 ≤ α) {red₀ red₀' blue : Set (ℝ × ℝ)}
    (hsub : red₀ ⊆ red₀') (t : ℝ) :
    contRedAt α red₀ blue t ⊆ contRedAt α red₀' blue t := by
  rintro z ⟨⟨r, hr⟩, hle⟩; rcases hr with ⟨γ, hγ, hhead, hlast, hav, hr⟩
  refine ⟨⟨r, γ, hγ, hsub hhead, hlast, hav, hr⟩, le_trans ?_ hle⟩
  exact le_csInf ⟨r, γ, hγ, hhead, hlast, hav, hr⟩ fun r' hr' ↦ by
    rcases hr' with ⟨γ', hγ', h1, h2, h3, h4⟩
    exact csInf_le (bddBelow_contPathLengths hα red₀' blue z) ⟨γ', hγ', hsub h1, h2, h3, h4⟩

lemma contRedAt_antitone_blue {α : ℝ} (hα : 0 ≤ α) {red₀ blue₁ blue₂ : Set (ℝ × ℝ)}
    (hsub : blue₁ ⊆ blue₂) (t : ℝ) :
    contRedAt α red₀ blue₂ t ⊆ contRedAt α red₀ blue₁ t := by
  rintro z ⟨⟨r, hr⟩, hle⟩; rcases hr with ⟨γ, hγ, hhead, hlast, hav, hr⟩
  refine ⟨⟨r, γ, hγ, hhead, hlast, hav.mono hsub, hr⟩, le_trans ?_ hle⟩
  exact le_csInf ⟨r, γ, hγ, hhead, hlast, hav, hr⟩ fun r' hr' ↦ by
    rcases hr' with ⟨γ', hγ', h1, h2, h3, h4⟩
    exact csInf_le (bddBelow_contPathLengths hα red₀ blue₁ z) ⟨γ', hγ', h1, h2, h3.mono hsub, h4⟩

lemma exists_path_lt_of_mem_contRedAt {α : ℝ} (hα : 0 ≤ α) {red₀ blue : Set (ℝ × ℝ)}
    {t t' : ℝ} {z : ℝ × ℝ} (hz : z ∈ contRedAt α red₀ blue t) (htt' : t < t') :
    ∃ γ : List (ℝ × ℝ), ∃ hγ : IsHVPath γ,
      γ.head hγ.nonempty ∈ red₀ ∧ γ.getLast hγ.nonempty = z ∧
      AvoidsSet γ blue ∧ contLen α γ < t' := by
  rcases hz with ⟨hne, hsInf⟩
  obtain ⟨r, ⟨γ, hγ, hhead, hlast, hav, rfl⟩, hr⟩ :=
    (csInf_lt_iff (bddBelow_contPathLengths hα red₀ blue z) hne).mp (lt_of_le_of_lt hsInf htt')
  exact ⟨γ, hγ, hhead, hlast, hav, hr⟩

/-- Initial red horizontal interval `[0, f] × {0}`. -/
def contRedInit (f : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 f ×ˢ ({0} : Set ℝ)

lemma contRedInit_def (f : ℝ) : contRedInit f = Set.Icc 0 f ×ˢ ({0} : Set ℝ) := rfl
@[simp, grind =] lemma mem_contRedInit_iff {f : ℝ} {z : ℝ × ℝ} :
    z ∈ contRedInit f ↔ (0 ≤ z.1 ∧ z.1 ≤ f) ∧ z.2 = 0 := by simp [contRedInit_def]

/-- Static blue horizontal bars at heights `1, ..., m`. -/
def contBlueBars (g h : ℝ) (m : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k : Fin m,
    Set.Icc ((k.1 : ℝ) * g - (k.1 + 1 : ℝ) * h)
      (((k.1 : ℝ) + 1) * g - (k.1 + 1 : ℝ) * h) ×ˢ ({(k.1 + 1 : ℝ)} : Set ℝ)

lemma contBlueBars_def (g h : ℝ) (m : ℕ) :
    contBlueBars g h m =
      ⋃ k : Fin m,
        Set.Icc ((k.1 : ℝ) * g - (k.1 + 1 : ℝ) * h)
          (((k.1 : ℝ) + 1) * g - (k.1 + 1 : ℝ) * h) ×ˢ ({(k.1 + 1 : ℝ)} : Set ℝ) := rfl

@[simp, grind =] lemma mem_contBlueBars_iff {g h : ℝ} {m : ℕ} {z : ℝ × ℝ} :
    z ∈ contBlueBars g h m ↔
      ∃ k : Fin m,
        (k.1 : ℝ) * g - (k.1 + 1 : ℝ) * h ≤ z.1 ∧
        z.1 ≤ ((k.1 : ℝ) + 1) * g - (k.1 + 1 : ℝ) * h ∧
        z.2 = (k.1 + 1 : ℝ) := by
  simp only [contBlueBars_def, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc,
    Set.mem_singleton_iff, and_assoc]

end ContinuousComparisonDefs

section CrossingAndBarriers

private lemma exists_monotone_least_ge {α : Type*} (yCoord : α → ℝ) {m : ℕ} (hm : 0 < m)
    (yLo : Fin m → ℝ) (hy_mono : Monotone yLo) {γ : List α} (hγ : γ ≠ [])
    (hstart : yCoord (γ.head hγ) < yLo ⟨0, hm⟩)
    (hend : yLo ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ yCoord (γ.getLast hγ)) :
    ∃ idx : Fin m → Fin γ.length,
      Monotone idx ∧ (∀ k : Fin m, 0 < (idx k).1) ∧
      (∀ k : Fin m, ∀ hk : (idx k).1 - 1 < γ.length, yCoord (γ[(idx k).1 - 1]'hk) < yLo k) ∧
      (∀ k : Fin m, yLo k ≤ yCoord (γ[idx k])) := by
  have hlen_pos : 0 < γ.length := List.length_pos_iff_ne_nil.mpr hγ
  have hleast : ∀ k : Fin m, ∃ i : Fin γ.length, yLo k ≤ yCoord (γ[i]) ∧
      ∀ j : ℕ, j < i.1 → ∀ hj : j < γ.length, yCoord (γ[j]'hj) < yLo k := by
    intro k
    let P : ℕ → Prop := fun i ↦ if hi : i < γ.length then yLo k ≤ yCoord (γ[i]'hi) else False
    have hlast_mem : ∃ j ≤ γ.length - 1, P j := by
      refine ⟨γ.length - 1, le_rfl, ?_⟩
      simp only [P, Nat.sub_lt hlen_pos zero_lt_one, ↓reduceDIte]
      have hlast_eq : γ[γ.length - 1]'(Nat.sub_lt hlen_pos zero_lt_one) = γ.getLast hγ :=
        (List.getLast_eq_getElem hγ).symm
      rw [hlast_eq]; exact le_trans (hy_mono (Nat.le_pred_of_lt k.2)) hend
    obtain ⟨i, hi_le, hPi, hmin⟩ := exists_nat_least P (γ.length - 1) hlast_mem
    have hi_lt : i < γ.length := Nat.lt_of_le_of_lt hi_le (Nat.sub_lt hlen_pos zero_lt_one)
    refine ⟨⟨i, hi_lt⟩, ?_, fun j hj hj_len ↦ by_contra fun hnot ↦ hmin j hj ?_⟩
    · dsimp only [P] at hPi; split_ifs at hPi; exact hPi
    · simp only [P, hj_len, ↓reduceDIte]; exact le_of_not_gt hnot
  choose idx hidx_ge hidx_min using hleast
  have hpos : ∀ k : Fin m, 0 < (idx k).1 := by
    intro k; by_contra h0
    have hi0 : (idx k).1 = 0 := Nat.eq_zero_of_not_pos h0
    have hhead : yCoord (γ[(idx k).1]'(idx k).2) = yCoord (γ.head hγ) := by
      simp only [hi0, List.head_eq_getElem hγ]
    have hge_k := hidx_ge k; change yLo k ≤ yCoord (γ[(idx k).1]'(idx k).2) at hge_k
    linarith [hy_mono (show (⟨0, hm⟩ : Fin m) ≤ k from Nat.zero_le k.1)]
  refine ⟨idx, ?_, hpos,
    fun k hk ↦ hidx_min k ((idx k).1 - 1) (Nat.sub_lt (hpos k) zero_lt_one) hk, hidx_ge⟩
  intro k₁ k₂ h12; by_contra hgt
  have hk₁_lt := hidx_min k₁ (idx k₂).1 (lt_of_not_ge hgt) (idx k₂).2
  have hge₂ := hidx_ge k₂; change yLo k₂ ≤ yCoord (γ[(idx k₂).1]'(idx k₂).2) at hge₂
  linarith [hy_mono h12]

private lemma monotone_of_sep {m : ℕ} (yLo yHi : Fin m → ℝ)
    (hy_le : ∀ k : Fin m, yLo k ≤ yHi k)
    (hy_sep : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, yHi k ≤ yLo ⟨k.1 + 1, hk⟩) : Monotone yLo := by
  intro k₁ k₂ h12
  have aux : ∀ n : ℕ, ∀ hn : n < m, ∀ j : ℕ, ∀ hj : j ≤ n,
      yLo ⟨j, lt_of_le_of_lt hj hn⟩ ≤ yLo ⟨n, hn⟩ := by
    intro n; induction n with
    | zero => intro hn j hj; have hj0 : j = 0 := Nat.le_zero.mp hj; subst hj0; exact le_rfl
    | succ n ih =>
      intro hn j hj; rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · have hn' : n < m := Nat.lt_of_succ_lt hn
        exact le_trans (ih hn' j (Nat.lt_succ_iff.mp hlt))
          (le_trans (hy_le ⟨n, hn'⟩) (hy_sep ⟨n, hn'⟩ hn))
  exact aux k₂.1 k₂.2 k₁.1 h12

private lemma exists_monotone_crossing_idx {α : Type*} (yCoord : α → ℝ) {m : ℕ} (hm : 0 < m)
    (yLo yHi : Fin m → ℝ) (hy_le : ∀ k : Fin m, yLo k ≤ yHi k)
    (hy_sep : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, yHi k ≤ yLo ⟨k.1 + 1, hk⟩)
    {γ : List α} (hγ : γ ≠ [])
    (hchain : List.IsChain (fun u v ↦ ∀ k : Fin m, yCoord u < yLo k → yCoord v ≤ yHi k) γ)
    (hstart : yCoord (γ.head hγ) < yLo ⟨0, hm⟩)
    (hend : yLo ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ yCoord (γ.getLast hγ)) :
    ∃ idx : Fin m → Fin γ.length,
      Monotone idx ∧ ∀ k : Fin m, yLo k ≤ yCoord (γ[idx k]) ∧ yCoord (γ[idx k]) ≤ yHi k := by
  obtain ⟨idx, hmono, hpos, hprev, hge⟩ :=
    exists_monotone_least_ge yCoord hm yLo (monotone_of_sep yLo yHi hy_le hy_sep) hγ hstart hend
  refine ⟨idx, hmono, fun k ↦ ⟨hge k, ?_⟩⟩
  have hk_lt := (idx k).2; have hk_pos := hpos k
  have hp_lt : (idx k).1 - 1 < γ.length := Nat.lt_trans (Nat.sub_lt hk_pos zero_lt_one) hk_lt
  have hchain_get := List.isChain_iff_getElem.mp hchain ((idx k).1 - 1) (by omega)
  have hid : (idx k).1 - 1 + 1 = (idx k).1 := Nat.sub_add_cancel hk_pos
  simp only [hid] at hchain_get
  exact hchain_get k (hprev k hp_lt)

private lemma monotone_idx_sum_le_hvHorizLen {γ : List (ℝ × ℝ)} (hγ : γ ≠ [])
    {m : ℕ} (hm : 0 < m) (idx : Fin m → Fin γ.length) (hidx : Monotone idx) :
    |(γ[idx ⟨0, hm⟩]).1 - (γ.head hγ).1| +
      (∑ k : Fin (m - 1),
        |(γ[idx ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩]).1 -
          (γ[idx ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩]).1|) +
      |(γ.getLast hγ).1 - (γ[idx ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩]).1| ≤ hvHorizLen γ := by
  let xNat : ℕ → ℝ := fun i ↦ (γ[i]?.getD (0, 0)).1
  have hxNat : ∀ (i : ℕ) (hi : i < γ.length), xNat i = (γ[i]'hi).1 := fun i hi ↦ by
    simp [xNat, List.getElem?_eq_getElem hi]
  have hprefix : ∀ n : ℕ, ∀ hn : n < m,
      |xNat (idx ⟨0, hm⟩).1 - xNat 0| +
        (∑ k ∈ Finset.range n,
          |if hk : k + 1 < m then
            xNat (idx ⟨k + 1, hk⟩).1 - xNat (idx ⟨k, Nat.lt_of_succ_lt hk⟩).1 else 0|) ≤
        ∑ i ∈ Finset.Ico 0 (idx ⟨n, hn⟩).1, |xNat (i + 1) - xNat i| := by
    intro n; induction n with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact abs_sub_le_sum_Ico xNat 0 (idx ⟨0, hm⟩).1 (Nat.zero_le _)
    | succ n ih =>
      intro hn; have hn' : n < m := Nat.lt_of_succ_lt hn; have hih := ih hn'
      rw [Finset.sum_range_succ]; simp only [hn, ↓reduceDIte]
      have hle_idx : (idx ⟨n, hn'⟩).1 ≤ (idx ⟨n + 1, hn⟩).1 :=
        hidx (show (⟨n, hn'⟩ : Fin m) ≤ ⟨n + 1, hn⟩ from Nat.le_succ n)
      have hseg := abs_sub_le_sum_Ico xNat (idx ⟨n, hn'⟩).1 (idx ⟨n + 1, hn⟩).1 hle_idx
      have hcomb := Finset.sum_Ico_consecutive (f := fun i ↦ |xNat (i + 1) - xNat i|)
        (Nat.zero_le (idx ⟨n, hn'⟩).1) hle_idx
      linarith
  have hm_sub : m - 1 < m := Nat.sub_lt hm zero_lt_one
  have hp := hprefix (m - 1) hm_sub
  have hlen_pos : 0 < γ.length := List.length_pos_iff_ne_nil.mpr hγ
  have hlast_le : (idx ⟨m - 1, hm_sub⟩).1 ≤ γ.length - 1 := Nat.le_pred_of_lt (idx _).2
  have htail := abs_sub_le_sum_Ico xNat (idx ⟨m - 1, hm_sub⟩).1 (γ.length - 1) hlast_le
  have hcomb_all := Finset.sum_Ico_consecutive (f := fun i ↦ |xNat (i + 1) - xNat i|)
    (Nat.zero_le (idx ⟨m - 1, hm_sub⟩).1) hlast_le
  have hsum_convert :
      (∑ k : Fin (m - 1),
        |(γ[idx ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩]).1 -
          (γ[idx ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩]).1|) =
        ∑ k ∈ Finset.range (m - 1),
          |if hk : k + 1 < m then
            xNat (idx ⟨k + 1, hk⟩).1 - xNat (idx ⟨k, Nat.lt_of_succ_lt hk⟩).1 else 0| := by
    have h1 :
        (∑ k : Fin (m - 1),
          |(γ[idx ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩]).1 -
            (γ[idx ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)⟩]).1|) =
          ∑ k : Fin (m - 1), |if hk : k.1 + 1 < m then
            xNat (idx ⟨k.1 + 1, hk⟩).1 - xNat (idx ⟨k.1, Nat.lt_of_succ_lt hk⟩).1 else 0| :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk1 : k.1 + 1 < m := Nat.add_lt_of_lt_sub k.2
        simp only [hk1, ↓reduceDIte]
        rw [hxNat (idx ⟨k.1 + 1, hk1⟩).1 (idx _).2,
          hxNat (idx ⟨k.1, Nat.lt_of_succ_lt hk1⟩).1 (idx _).2]; rfl
    rw [h1, Fin.sum_univ_eq_sum_range (f := fun k ↦ |if hk : k + 1 < m then
      xNat (idx ⟨k + 1, hk⟩).1 - xNat (idx ⟨k, Nat.lt_of_succ_lt hk⟩).1 else 0|)]
  rw [hsum_convert, hvHorizLen_eq_sum_Ico]
  have hhead_eq : xNat 0 = (γ.head hγ).1 := by rw [hxNat 0 hlen_pos, ← List.head_eq_getElem hγ]
  have hlast_eq : xNat (γ.length - 1) = (γ.getLast hγ).1 := by
    rw [hxNat (γ.length - 1) (Nat.sub_lt hlen_pos zero_lt_one), ← List.getLast_eq_getElem hγ]
  have h0_eq : xNat (idx ⟨0, hm⟩).1 = (γ[idx ⟨0, hm⟩]).1 := hxNat _ (idx _).2
  have hm_eq : xNat (idx ⟨m - 1, hm_sub⟩).1 = (γ[idx ⟨m - 1, hm_sub⟩]).1 := hxNat _ (idx _).2
  rw [← h0_eq, ← hhead_eq, ← hlast_eq, ← hm_eq]; linarith

/-- Extraction of a strictly monotone sequence of crossing vertices of a lattice path
`γ : List (ℤ × ℤ)` with vertical step bound `|v.2 - u.2| ≤ ρ` across `m` disjoint height
strips `[y k, y k + ρ - 1]`. -/
theorem exists_crossing_intPath {m ρ : ℕ} (hm : 0 < m) (hρ : 1 ≤ ρ) {y : Fin m → ℤ}
    (hy : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, y k + (ρ : ℤ) ≤ y ⟨k.1 + 1, hk⟩)
    {γ : List (ℤ × ℤ)} (hγ : γ ≠ [])
    (hchain : List.IsChain (fun u v : ℤ × ℤ ↦ |v.2 - u.2| ≤ (ρ : ℤ)) γ)
    (hstart : (γ.head hγ).2 < y ⟨0, hm⟩)
    (hend : y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ (γ.getLast hγ).2) :
    ∃ idx : Fin m → Fin γ.length, StrictMono idx ∧
      ∀ k : Fin m, y k ≤ (γ[idx k]).2 ∧ (γ[idx k]).2 ≤ y k + (ρ : ℤ) - 1 := by
  let yCoord : ℤ × ℤ → ℝ := fun z ↦ (z.2 : ℝ)
  let yLo : Fin m → ℝ := fun k ↦ (y k : ℝ)
  let yHi : Fin m → ℝ := fun k ↦ (y k : ℝ) + (ρ : ℝ) - 1
  have hy_le : ∀ k : Fin m, yLo k ≤ yHi k := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    dsimp only [yLo, yHi]; linarith
  have hy_sep : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, yHi k ≤ yLo ⟨k.1 + 1, hk⟩ := fun k hk ↦ by
    have hs : (y k : ℝ) + (ρ : ℝ) ≤ (y ⟨k.1 + 1, hk⟩ : ℝ) := by exact_mod_cast hy k hk
    dsimp only [yLo, yHi]; linarith
  have hchain' : List.IsChain (fun u v : ℤ × ℤ ↦ ∀ k : Fin m, yCoord u < yLo k → yCoord v ≤ yHi k)
      γ := hchain.imp fun u v huv k hu ↦ by
    have huv' : v.2 - u.2 ≤ (ρ : ℤ) := le_trans (le_abs_self _) huv
    dsimp only [yCoord, yLo, yHi] at hu ⊢
    have hu_int : u.2 < y k := by exact_mod_cast hu
    have hv_int : v.2 ≤ y k + (ρ : ℤ) - 1 := by omega
    exact_mod_cast hv_int
  have hstart' : yCoord (γ.head hγ) < yLo ⟨0, hm⟩ := by
    dsimp only [yCoord, yLo]; exact_mod_cast hstart
  have hend' : yLo ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ yCoord (γ.getLast hγ) := by
    dsimp only [yCoord, yLo]; exact_mod_cast hend
  obtain ⟨idx, hmono, hbounds⟩ :=
    exists_monotone_crossing_idx yCoord hm yLo yHi hy_le hy_sep hγ hchain' hstart' hend'
  refine ⟨idx, ?_, fun k ↦ ?_⟩
  · intro k₁ k₂ h12; refine lt_of_le_of_ne (hmono (le_of_lt h12)) fun heq ↦ ?_
    have aux : ∀ b : ℕ, ∀ hb : b < m, ∀ a : ℕ, ∀ hab : a < b,
        y ⟨a, lt_trans hab hb⟩ + (ρ : ℤ) ≤ y ⟨b, hb⟩ := by
      intro b; induction b with
      | zero => intro _ a hab; exact absurd hab (Nat.not_lt_zero _)
      | succ b ih =>
        intro hb a hab; rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
        · have hb' : b < m := Nat.lt_of_succ_lt hb
          exact le_trans (ih hb' a hlt) (le_trans (by omega) (hy ⟨b, hb'⟩ hb))
        · exact hy ⟨a, Nat.lt_of_succ_lt hb⟩ hb
    have hintR : (y k₁ : ℝ) + (ρ : ℝ) ≤ (y k₂ : ℝ) := by
      exact_mod_cast aux k₂.1 k₂.2 k₁.1 h12
    have hyeq : yCoord (γ[idx k₁]) = yCoord (γ[idx k₂]) := congrArg (fun j ↦ yCoord (γ[j])) heq
    have h1 := (hbounds k₁).2; have h2 := (hbounds k₂).1
    dsimp only [yHi, yLo] at h1 h2; linarith
  · have hb1 := (hbounds k).1; have hb2 := (hbounds k).2
    dsimp only [yCoord, yLo, yHi] at hb1 hb2
    exact ⟨by exact_mod_cast hb1, by exact_mod_cast hb2⟩

/-- Reusable discrete vertical-crossing barrier inequality for lattice paths `γ : List (ℤ × ℤ)`
with vertical steps `|v.2 - u.2| ≤ ρ` avoiding bars `[a k, b k] × [y k, y k + ρ - 1]`. -/
theorem discreteBarrier_potential {m ρ : ℕ} (hm : 0 < m) (hρ : 1 ≤ ρ)
    {L R L' R' hEff δ₀ δ₁ : ℝ}
    (hLR' : L' ≤ R') (hh : 0 ≤ hEff) (hL : L' + hEff ≤ L) (hR : R ≤ R' - hEff)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁) {a b : Fin m → ℝ} {y : Fin m → ℤ}
    (ha₀ : a ⟨0, hm⟩ ≤ L' + δ₀) (hb_last : R' - δ₁ ≤ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, hEff ≤ b k - a ⟨k.1 + 1, hk⟩)
    (hy : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, y k + (ρ : ℤ) ≤ y ⟨k.1 + 1, hk⟩)
    {γ : List (ℤ × ℤ)} (hγ : γ ≠ [])
    (hchain : List.IsChain (fun u v : ℤ × ℤ ↦ |v.2 - u.2| ≤ (ρ : ℤ)) γ)
    (hstart : (γ.head hγ).2 < y ⟨0, hm⟩)
    (hend : y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ (γ.getLast hγ).2)
    (havoid : ∀ z ∈ γ, ∀ k : Fin m,
      ((z.1 : ℝ), (z.2 : ℝ)) ∉
        Set.Icc (a k) (b k) ×ˢ Set.Icc (y k : ℝ) ((y k : ℝ) + (ρ : ℝ) - 1)) :
    hEff - 2 * max δ₀ δ₁ + intervalDist ((γ.getLast hγ).1 : ℝ) L' R' ≤
      intervalDist ((γ.head hγ).1 : ℝ) L R +
        hvHorizLen (γ.map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))) := by
  obtain ⟨idx, hstrict, hybounds⟩ := exists_crossing_intPath hm hρ hy hγ hchain hstart hend
  let γR : List (ℝ × ℝ) := γ.map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))
  have hγR : γR ≠ [] := by simpa [γR] using hγ
  let idxR : Fin m → Fin γR.length := fun k ↦ ⟨(idx k).1, by simp [γR]⟩
  let w : Fin m → ℝ := fun k ↦ (γR[idxR k]).1
  have hw_av : ∀ k : Fin m, w k < a k ∨ b k < w k := fun k ↦ by
    have hnot := havoid (γ[idx k]) (List.getElem_mem (idx k).2) k
    have hy1 : (y k : ℝ) ≤ ((γ[idx k]).2 : ℝ) := by exact_mod_cast (hybounds k).1
    have hy2 : ((γ[idx k]).2 : ℝ) ≤ (y k : ℝ) + (ρ : ℝ) - 1 := by exact_mod_cast (hybounds k).2
    have hxnot : ¬ (a k ≤ ((γ[idx k]).1 : ℝ) ∧ ((γ[idx k]).1 : ℝ) ≤ b k) :=
      fun hx ↦ hnot ⟨hx, hy1, hy2⟩
    have hw_eq : w k = ((γ[idx k]).1 : ℝ) := by simp [w, γR, idxR]
    rw [hw_eq]
    rcases lt_or_ge ((γ[idx k]).1 : ℝ) (a k) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (lt_of_not_ge fun hle ↦ hxnot ⟨hge, hle⟩)
  have hbar := barSequence_potential hm hLR' hh hL hR hδ₀ hδ₁ ha₀ hb_last hgap
    (x₀ := (γR.head hγR).1) (xₙ := (γR.getLast hγR).1) hw_av
  have hsum := monotone_idx_sum_le_hvHorizLen hγR hm idxR (fun _ _ h ↦ hstrict.monotone h)
  have hhead : (γR.head hγR).1 = ((γ.head hγ).1 : ℝ) := by simp [γR, List.head_map]
  have hlast : (γR.getLast hγR).1 = ((γ.getLast hγ).1 : ℝ) := by simp [γR, List.getLast_map]
  rw [hhead, hlast] at hbar hsum; exact le_trans hbar (by linarith)

/-- Real-coordinate discrete vertical-crossing barrier theorem for polygonal paths
`γ : List (ℝ × ℝ)` with vertical step bound `|v.2 - u.2| ≤ s` across `m` bars
`[a k, b k] × [yLo k, yHi k]` of thickness `yHi k - yLo k ≥ s`. -/
theorem realDiscreteBarrier_potential {m : ℕ} (hm : 0 < m)
    {s L R L' R' hEff δ₀ δ₁ : ℝ}
    (hs : 0 ≤ s) (hLR' : L' ≤ R') (hh : 0 ≤ hEff) (hL : L' + hEff ≤ L) (hR : R ≤ R' - hEff)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁) {a b yLo yHi : Fin m → ℝ}
    (ha₀ : a ⟨0, hm⟩ ≤ L' + δ₀) (hb_last : R' - δ₁ ≤ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, hEff ≤ b k - a ⟨k.1 + 1, hk⟩)
    (hy_thick : ∀ k : Fin m, yLo k + s ≤ yHi k)
    (hy_sep : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, yHi k ≤ yLo ⟨k.1 + 1, hk⟩)
    {γ : List (ℝ × ℝ)} (hγ : γ ≠ [])
    (hchain : List.IsChain (fun u v : ℝ × ℝ ↦ |v.2 - u.2| ≤ s) γ)
    (hstart : (γ.head hγ).2 < yLo ⟨0, hm⟩)
    (hend : yLo ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ (γ.getLast hγ).2)
    (havoid : ∀ z ∈ γ, ∀ k : Fin m, z ∉ Set.Icc (a k) (b k) ×ˢ Set.Icc (yLo k) (yHi k)) :
    hEff - 2 * max δ₀ δ₁ + intervalDist (γ.getLast hγ).1 L' R' ≤
      intervalDist (γ.head hγ).1 L R + hvHorizLen γ := by
  have hy_le : ∀ k : Fin m, yLo k ≤ yHi k := fun k ↦ by linarith [hy_thick k]
  have hchain' : List.IsChain (fun u v : ℝ × ℝ ↦ ∀ k : Fin m, u.2 < yLo k → v.2 ≤ yHi k) γ :=
    hchain.imp fun u v huv k hu ↦ by linarith [le_trans (le_abs_self _) huv, hy_thick k]
  obtain ⟨idx, hmono, hbounds⟩ :=
    exists_monotone_crossing_idx Prod.snd hm yLo yHi hy_le hy_sep hγ hchain' hstart hend
  let w : Fin m → ℝ := fun k ↦ (γ[idx k]).1
  have hw_av : ∀ k : Fin m, w k < a k ∨ b k < w k := fun k ↦ by
    have hnot := havoid (γ[idx k]) (List.getElem_mem (idx k).2) k
    rcases lt_or_ge (γ[idx k]).1 (a k) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (lt_of_not_ge fun hle ↦ hnot ⟨⟨hge, hle⟩, hbounds k⟩)
  have hbar := barSequence_potential hm hLR' hh hL hR hδ₀ hδ₁ ha₀ hb_last hgap
    (x₀ := (γ.head hγ).1) (xₙ := (γ.getLast hγ).1) hw_av
  exact le_trans hbar (by linarith [monotone_idx_sum_le_hvHorizLen hγ hm idx hmono])

/-- General horizontal displacement barrier inequality for avoiding HV-paths crossing horizontal
bars `[a k, b k] × {y k}`. -/
theorem contBarrier_potential {m : ℕ} (hm : 0 < m)
    {L R L' R' hEff δ₀ δ₁ : ℝ}
    (hLR' : L' ≤ R') (hh : 0 ≤ hEff) (hL : L' + hEff ≤ L) (hR : R ≤ R' - hEff)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁) {a b y : Fin m → ℝ}
    (ha₀ : a ⟨0, hm⟩ ≤ L' + δ₀) (hb_last : R' - δ₁ ≤ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, hEff ≤ b k - a ⟨k.1 + 1, hk⟩)
    (hy : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, y k ≤ y ⟨k.1 + 1, hk⟩)
    {γ : List (ℝ × ℝ)} {blue : Set (ℝ × ℝ)} (hγ : IsHVPath γ) (hav : AvoidsSet γ blue)
    (hbars : ∀ k : Fin m, Set.Icc (a k) (b k) ×ˢ ({y k} : Set ℝ) ⊆ blue)
    (hstart : (γ.head hγ.nonempty).2 < y ⟨0, hm⟩)
    (hend : y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ (γ.getLast hγ.nonempty).2) :
    hEff - 2 * max δ₀ δ₁ + intervalDist (γ.getLast hγ.nonempty).1 L' R' ≤
      intervalDist (γ.head hγ.nonempty).1 L R + hvHorizLen γ := by
  obtain ⟨idx, hmono, hpos, hprev, hge⟩ :=
    exists_monotone_least_ge Prod.snd hm y (monotone_of_sep y y (fun _ ↦ le_rfl) hy)
      hγ.nonempty hstart hend
  let j : Fin m → Fin γ.length := fun k ↦
    ⟨(idx k).1 - 1, Nat.lt_trans (Nat.sub_lt (hpos k) zero_lt_one) (idx k).2⟩
  let w : Fin m → ℝ := fun k ↦ (γ[j k]).1
  have hw_av : ∀ k : Fin m, w k < a k ∨ b k < w k := fun k ↦ by
    have hk_pos := hpos k; have hk_lt := (idx k).2
    have hlt_y : (γ[j k]).2 < y k := hprev k (j k).2
    have hy_le : y k ≤ (γ[idx k]).2 := hge k
    have hid : (j k).1 + 1 = (idx k).1 := Nat.sub_add_cancel hk_pos
    have hbd : (j k).1 + 1 < γ.length := hid ▸ hk_lt
    have hstep := List.isChain_iff_getElem.mp hγ.isChain (j k).1 hbd
    have hdisj := List.isChain_iff_getElem.mp hav.2 (j k).1 hbd
    have heq_elem : γ[(j k).1 + 1]'hbd = γ[idx k] := by simp only [Fin.getElem_fin]; congr 1
    rw [heq_elem] at hstep hdisj
    have hmem_seg := mem_hvSeg_of_between_snd hstep (le_of_lt hlt_y) hy_le
      (lt_of_lt_of_le hlt_y hy_le)
    have hnot_bar : ¬ (a k ≤ w k ∧ w k ≤ b k) :=
      fun hx ↦ Set.disjoint_left.mp hdisj hmem_seg (hbars k ⟨hx, rfl⟩)
    rcases lt_or_ge (w k) (a k) with hlt | hge_a
    · exact Or.inl hlt
    · exact Or.inr (lt_of_not_ge fun hle ↦ hnot_bar ⟨hge_a, hle⟩)
  have hbar := barSequence_potential hm hLR' hh hL hR hδ₀ hδ₁ ha₀ hb_last hgap
    (x₀ := (γ.head hγ.nonempty).1) (xₙ := (γ.getLast hγ.nonempty).1) hw_av
  have hsum := monotone_idx_sum_le_hvHorizLen hγ.nonempty hm j
    (fun _ _ h12 ↦ Nat.sub_le_sub_right (hmono h12) 1)
  exact le_trans hbar (by linarith)

/-- Continuous barrier length lower bound (`main.tex` line 541): any avoiding HV-path from
`contRedInit f` to a point at height `≥ m` has length at least
`α * (h + intervalDist (γ.getLast _).1 (-h) (f + h))`. -/
theorem contBarrier_length_ge {α f g h : ℝ} {m : ℕ}
    (hα : 0 ≤ α) (hh : 0 ≤ h) (hm : 1 ≤ m) (hcons : (m : ℝ) * (g - h) = f + h)
    {γ : List (ℝ × ℝ)} (hγ : IsHVPath γ) (hhead : γ.head hγ.nonempty ∈ contRedInit f)
    (hav : AvoidsSet γ (contBlueBars g h m)) (hend : (m : ℝ) ≤ (γ.getLast hγ.nonempty).2) :
    α * (h + intervalDist (γ.getLast hγ.nonempty).1 (-h) (f + h)) ≤ contLen α γ := by
  rw [mem_contRedInit_iff] at hhead
  have hf : 0 ≤ f := le_trans hhead.1.1 hhead.1.2
  let a : Fin m → ℝ := fun k ↦ (k.1 : ℝ) * g - (k.1 + 1 : ℝ) * h
  let b : Fin m → ℝ := fun k ↦ ((k.1 : ℝ) + 1) * g - (k.1 + 1 : ℝ) * h
  let y : Fin m → ℝ := fun k ↦ (k.1 + 1 : ℝ)
  have hm_cast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  have hb_last : f + h - 0 ≤ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
    dsimp only [b]; rw [hm_cast]; linarith
  have hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, h ≤ b k - a ⟨k.1 + 1, hk⟩ := by
    intro k hk; dsimp only [a, b]; push_cast; ring_nf; exact le_rfl
  have hy : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, y k ≤ y ⟨k.1 + 1, hk⟩ := by
    intro k hk; dsimp only [y]; push_cast; linarith
  have hbars : ∀ k : Fin m, Set.Icc (a k) (b k) ×ˢ ({y k} : Set ℝ) ⊆ contBlueBars g h m := by
    intro k z hz; rw [mem_contBlueBars_iff]; exact ⟨k, hz.1.1, hz.1.2, hz.2⟩
  have hstart : (γ.head hγ.nonempty).2 < y ⟨0, hm⟩ := by dsimp only [y]; rw [hhead.2]; norm_num
  have hend' : y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ (γ.getLast hγ.nonempty).2 := by
    dsimp only [y]; rwa [hm_cast]
  have hpot := contBarrier_potential hm (L := 0) (R := f) (L' := -h) (R' := f + h)
    (hEff := h) (δ₀ := 0) (δ₁ := 0) (by linarith) hh (by linarith) (by linarith)
    le_rfl le_rfl (by simp [a]) hb_last hgap hy hγ hav hbars hstart hend'
  rw [intervalDist_of_mem hhead.1.1 hhead.1.2, max_self, mul_zero, sub_zero, zero_add] at hpot
  rw [contLen_apply]
  exact mul_le_mul_of_nonneg_left hpot hα

/-- Simplified lower bound `α * h ≤ contLen α γ` for escaping HV-paths. -/
theorem contBarrier_length_ge_mul {α f g h : ℝ} {m : ℕ}
    (hα : 0 ≤ α) (hh : 0 ≤ h) (hm : 1 ≤ m) (hcons : (m : ℝ) * (g - h) = f + h)
    {γ : List (ℝ × ℝ)} (hγ : IsHVPath γ) (hhead : γ.head hγ.nonempty ∈ contRedInit f)
    (hav : AvoidsSet γ (contBlueBars g h m)) (hend : (m : ℝ) ≤ (γ.getLast hγ.nonempty).2) :
    α * h ≤ contLen α γ :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (intervalDist_nonneg _ _ _)) hα)
    (contBarrier_length_ge hα hh hm hcons hγ hhead hav hend)

/-- Before time `α * h`, no point with second coordinate `≥ m` is reachable. -/
theorem contRedAt_subset_le_height {α f g h t : ℝ} {m : ℕ}
    (hα : 0 ≤ α) (hh : 0 ≤ h) (hm : 1 ≤ m) (hcons : (m : ℝ) * (g - h) = f + h)
    (ht : t < α * h) :
    ∀ z ∈ contRedAt α (contRedInit f) (contBlueBars g h m) t, z.2 ≤ (m : ℝ) := by
  intro z hz; by_contra hgt
  obtain ⟨γ, hγ, hhead, hlast, hav, hlen⟩ := exists_path_lt_of_mem_contRedAt hα hz ht
  linarith [contBarrier_length_ge_mul hα hh hm hcons hγ hhead hav
    (hlast.symm ▸ le_of_lt (lt_of_not_ge hgt))]

/-- Horizontal extent at `t = α * h`: every point in `contRedAt α (contRedInit f) blue (α * h)`
satisfies `z.1 ∈ Set.Icc (-h) (f + h)`. -/
theorem fst_mem_Icc_of_mem_contRedAt {α f h : ℝ} {blue : Set (ℝ × ℝ)}
    (hα : 0 < α) {z : ℝ × ℝ} (hz : z ∈ contRedAt α (contRedInit f) blue (α * h)) :
    z.1 ∈ Set.Icc (-h) (f + h) := by
  have hdist_le : intervalDist z.1 0 f ≤ h := by
    refine (mul_le_mul_iff_right₀ hα).mp (le_trans (le_csInf hz.1 ?_) hz.2)
    rintro r ⟨γ, hγ, hhead, hlast, hav, rfl⟩
    rw [contLen_apply]; refine mul_le_mul_of_nonneg_left ?_ hα.le
    rw [mem_contRedInit_iff] at hhead
    let idx : Fin 1 → Fin γ.length := fun _ ↦ ⟨0, List.length_pos_iff_ne_nil.mpr hγ.nonempty⟩
    have hsum := monotone_idx_sum_le_hvHorizLen hγ.nonempty zero_lt_one idx (fun _ _ _ ↦ le_rfl)
    have hsum0 : (∑ k : Fin (1 - 1), |(γ[idx ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩]).1 -
        (γ[idx ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le 1 1)⟩]).1|) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (k.cast (by decide))
    rw [hsum0, add_zero] at hsum
    have h0 : γ[idx ⟨0, zero_lt_one⟩] = γ.head hγ.nonempty := by
      simp [idx, ← List.head_eq_getElem hγ.nonempty]
    rw [h0, sub_self, abs_zero, zero_add, hlast] at hsum
    exact le_trans (intervalDist_le_abs_sub hhead.1.1 hhead.1.2) hsum
  exact ⟨by linarith [sub_le_intervalDist z.1 0 f], by linarith [sub_right_le_intervalDist z.1 0 f]⟩

private lemma disjoint_zero_seg_contBlueBars (g h : ℝ) (m : ℕ) {u v : ℝ × ℝ}
    (hu : u.2 = 0) (hv : v.2 = 0) : Disjoint (hvSeg u v) (contBlueBars g h m) := by
  rw [Set.disjoint_left]; intro w hw hblue
  have hw2 := snd_eq_of_mem_hvSeg (hu.trans hv.symm) hw
  rw [mem_contBlueBars_iff] at hblue; rcases hblue with ⟨k, _, _, hk2⟩
  have hpos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
  linarith

private lemma zero_snd_notMem_contBlueBars (g h : ℝ) (m : ℕ) (x₀ : ℝ) :
    (x₀, (0 : ℝ)) ∉ contBlueBars g h m := by
  intro hblue; rw [mem_contBlueBars_iff] at hblue; rcases hblue with ⟨k, _, _, hk2⟩
  dsimp only at hk2
  have hpos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
  linarith

/-- Every point `(x, 0)` with `x ∈ Set.Icc (-h) (f + h)` belongs to
`contRedAt α (contRedInit f) (contBlueBars g h m) (α * h)`. -/
theorem mem_contRedAt_zero_of_mem_Icc {α f g h : ℝ} {m : ℕ}
    (hα : 0 ≤ α) (hf : 0 ≤ f) (hh : 0 ≤ h) {x : ℝ} (hx : x ∈ Set.Icc (-h) (f + h)) :
    (x, 0) ∈ contRedAt α (contRedInit f) (contBlueBars g h m) (α * h) := by
  by_cases hx0 : x < 0
  · refine mem_contRedAt_of_le hα (γ := [(0, 0), (x, 0)]) (by simp) (by simp [hf]) (by simp) ?_ ?_
    · rw [avoidsSet_cons_cons, avoidsSet_singleton]
      exact ⟨disjoint_zero_seg_contBlueBars g h m rfl rfl, zero_snd_notMem_contBlueBars g h m x⟩
    · simp only [contLen_apply, hvHorizLen_cons_cons, hvHorizLen_singleton, add_zero, sub_zero,
        abs_of_neg hx0]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) hα
  · by_cases hxf : f < x
    · refine mem_contRedAt_of_le hα (γ := [(f, 0), (x, 0)]) (by simp) (by simp [hf]) (by simp) ?_ ?_
      · rw [avoidsSet_cons_cons, avoidsSet_singleton]
        exact ⟨disjoint_zero_seg_contBlueBars g h m rfl rfl, zero_snd_notMem_contBlueBars g h m x⟩
      · simp only [contLen_apply, hvHorizLen_cons_cons, hvHorizLen_singleton, add_zero,
          abs_of_pos (sub_pos.mpr hxf)]
        exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) hα
    · refine mem_contRedAt_of_le hα (γ := [(x, 0)]) (by simp)
        (by simp [le_of_not_gt hx0, le_of_not_gt hxf]) (by simp)
        ((avoidsSet_singleton _ _).mpr (zero_snd_notMem_contBlueBars g h m x)) ?_
      simp only [contLen_apply, hvHorizLen_singleton, mul_zero]; exact mul_nonneg hα hh

/-- Escape after `α * h`: for every `t > α * h` and `y : ℝ`, there exists `x : ℝ` with
`(x, y) ∈ contRedAt α (contRedInit f) (contBlueBars g h m) t`. -/
theorem exists_mem_contRedAt_of_gt {α f g h t : ℝ} {m : ℕ}
    (hα : 0 < α) (hf : 0 ≤ f) (hh : 0 ≤ h) (hm : 1 ≤ m)
    (hcons : (m : ℝ) * (g - h) = f + h) (ht : α * h < t) (y : ℝ) :
    ∃ x : ℝ, (x, y) ∈ contRedAt α (contRedInit f) (contBlueBars g h m) t := by
  let ε : ℝ := (t - α * h) / (2 * α)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let x : ℝ := -h - ε; refine ⟨x, ?_⟩
  have hgh_nn : 0 ≤ g - h :=
    nonneg_of_mul_nonneg_right (by linarith) (by positivity : (0 : ℝ) < (m : ℝ))
  have hx_lt_bars : ∀ k : Fin m, x < (k.1 : ℝ) * g - (k.1 + 1 : ℝ) * h := fun k ↦ by
    have hcalc : (k.1 : ℝ) * g - (k.1 + 1 : ℝ) * h = (k.1 : ℝ) * (g - h) - h := by ring
    rw [hcalc]; nlinarith [mul_nonneg (Nat.cast_nonneg k.1) hgh_nn]
  have hav : AvoidsSet [(0, 0), (x, 0), (x, y)] (contBlueBars g h m) := by
    rw [avoidsSet_cons_cons, avoidsSet_cons_cons, avoidsSet_singleton]
    refine ⟨disjoint_zero_seg_contBlueBars g h m rfl rfl, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro w hw hblue
      have hw1 := fst_eq_of_mem_hvSeg (u := (x, 0)) (v := (x, y)) rfl hw
      rw [mem_contBlueBars_iff] at hblue
      rcases hblue with ⟨k, hk1, _, _⟩; dsimp only at hw1; linarith [hx_lt_bars k]
    · intro hblue; rw [mem_contBlueBars_iff] at hblue
      rcases hblue with ⟨k, hk1, _, _⟩; linarith [hx_lt_bars k]
  refine mem_contRedAt_of_le hα.le (γ := [(0, 0), (x, 0), (x, y)]) (by simp)
    (by simp [hf]) (by simp) hav ?_
  have hneg : x - 0 < 0 := by linarith
  simp only [contLen_apply, hvHorizLen_cons_cons, hvHorizLen_singleton, add_zero, sub_self,
    abs_zero, abs_of_neg hneg]
  have hcalc : α * -(x - 0) = α * (h + ε) := by dsimp only [x]; ring
  have hε_eq : α * ε = (t - α * h) / 2 := by dsimp only [ε]; field_simp [hα.ne']
  rw [hcalc]; linarith

end CrossingAndBarriers

section MatrixAndSequences

open Matrix

/-- Transition matrix `A` from `\label{eq:consistency}` (`main.tex` line 665). -/
noncomputable def compMatrix (α : ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - 2 / ((m : ℝ) + 1)
    | 0, 1 => 2 * (m : ℝ) / ((m : ℝ) + 1)
    | 1, 0 => -α / ((m : ℝ) + 1)
    | 1, 1 => ((m : ℝ) + α * (m : ℝ) + 1) / ((m : ℝ) + 1)

lemma compMatrix_def (α : ℝ) (m : ℕ) :
    compMatrix α m = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 - 2 / ((m : ℝ) + 1)
      | 0, 1 => 2 * (m : ℝ) / ((m : ℝ) + 1)
      | 1, 0 => -α / ((m : ℝ) + 1)
      | 1, 1 => ((m : ℝ) + α * (m : ℝ) + 1) / ((m : ℝ) + 1) := rfl

@[simp] lemma compMatrix_zero_zero (α : ℝ) (m : ℕ) :
    compMatrix α m 0 0 = 1 - 2 / ((m : ℝ) + 1) := rfl
@[simp] lemma compMatrix_zero_one (α : ℝ) (m : ℕ) :
    compMatrix α m 0 1 = 2 * (m : ℝ) / ((m : ℝ) + 1) := rfl
@[simp] lemma compMatrix_one_zero (α : ℝ) (m : ℕ) :
    compMatrix α m 1 0 = -α / ((m : ℝ) + 1) := rfl
@[simp] lemma compMatrix_one_one (α : ℝ) (m : ℕ) :
    compMatrix α m 1 1 = ((m : ℝ) + α * (m : ℝ) + 1) / ((m : ℝ) + 1) := rfl

/-- Eigenvalue `λ = (m + α * m - 1) / (m + 1)` of `compMatrix α m`. -/
noncomputable def compLambda (α : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + α * (m : ℝ) - 1) / ((m : ℝ) + 1)

lemma compLambda_def (α : ℝ) (m : ℕ) :
    compLambda α m = ((m : ℝ) + α * (m : ℝ) - 1) / ((m : ℝ) + 1) := rfl

private lemma cast_add_one_ne_zero (m : ℕ) : ((m : ℝ) + 1) ≠ 0 := by positivity

/-- Determinant of `compMatrix α m` equals `compLambda α m`. -/
theorem compMatrix_det (α : ℝ) (m : ℕ) : (compMatrix α m).det = compLambda α m := by
  rw [Matrix.det_fin_two, compMatrix_zero_zero, compMatrix_zero_one,
    compMatrix_one_zero, compMatrix_one_one, compLambda_def]
  field_simp [cast_add_one_ne_zero m]; ring

/-- `![(m : ℝ), 1]` is an eigenvector of `compMatrix α m` with eigenvalue `1`. -/
theorem compMatrix_mulVec_eigenvec_one (α : ℝ) (m : ℕ) :
    compMatrix α m *ᵥ ![(m : ℝ), 1] = ![(m : ℝ), 1] := by
  have hm1 := cast_add_one_ne_zero m
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    · field_simp [hm1]; ring

/-- `![1, α / 2]` is an eigenvector of `compMatrix α m` with eigenvalue `compLambda α m`. -/
theorem compMatrix_mulVec_eigenvec_lambda (α : ℝ) (m : ℕ) :
    compMatrix α m *ᵥ ![1, α / 2] = compLambda α m • ![1, α / 2] := by
  have hm1 := cast_add_one_ne_zero m
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, compLambda_def] <;>
    · field_simp [hm1]; ring

/-- Characterization `1 < compLambda α m ↔ 2 < α * m`. -/
theorem one_lt_compLambda_iff (α : ℝ) (m : ℕ) : 1 < compLambda α m ↔ 2 < α * (m : ℝ) := by
  rw [compLambda_def, lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  constructor <;> intro h <;> linarith

/-- Eigenvalue `compLambda α m > 1` whenever `0 < α` and `2 / α < m`. -/
theorem one_lt_compLambda {α : ℝ} {m : ℕ} (hα : 0 < α) (hm : 2 / α < (m : ℝ)) :
    1 < compLambda α m :=
  (one_lt_compLambda_iff α m).mpr ((div_lt_iff₀' hα).mp hm)

/-- Consistency relations `\label{eq:consistency}` derived from `v' = compMatrix α m *ᵥ ![f, g]`. -/
theorem compConsistency_of_mulVec (α : ℝ) (m : ℕ) (f g : ℝ) :
    let v' := compMatrix α m *ᵥ ![f, g]
    let h := ((m : ℝ) * g - f) / ((m : ℝ) + 1)
    let h' := ((m : ℝ) * v' 1 - v' 0) / ((m : ℝ) + 1)
    (m : ℝ) * (g - h) = f + h ∧ (m : ℝ) * (v' 1 - h') = v' 0 + h' ∧
    v' 0 = f + 2 * h ∧ v' 1 = g + α * h := by
  have hm1 := cast_add_one_ne_zero m
  refine ⟨by field_simp [hm1]; ring, by field_simp [hm1]; ring, ?_, ?_⟩ <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, compMatrix_zero_zero, compMatrix_zero_one,
      compMatrix_one_zero, compMatrix_one_one]
    field_simp [hm1]; ring

/-- Geometric sequence `f_ℓ = λ ^ ℓ` of initial red interval widths (`main.tex` line 697). -/
noncomputable def blockingF (α : ℝ) (m ℓ : ℕ) : ℝ := (compLambda α m) ^ ℓ
lemma blockingF_def (α : ℝ) (m ℓ : ℕ) : blockingF α m ℓ = (compLambda α m) ^ ℓ := rfl
@[simp] lemma blockingF_zero (α : ℝ) (m : ℕ) : blockingF α m 0 = 1 := pow_zero _
@[simp] lemma blockingF_succ (α : ℝ) (m ℓ : ℕ) :
    blockingF α m (ℓ + 1) = compLambda α m * blockingF α m ℓ := pow_succ' _ _

/-- Geometric sequence `g_ℓ = (α / 2) * λ ^ ℓ` of bar widths (`main.tex` line 697). -/
noncomputable def blockingG (α : ℝ) (m ℓ : ℕ) : ℝ := (α / 2) * (compLambda α m) ^ ℓ
lemma blockingG_def (α : ℝ) (m ℓ : ℕ) : blockingG α m ℓ = (α / 2) * (compLambda α m) ^ ℓ := rfl
@[simp] lemma blockingG_zero (α : ℝ) (m : ℕ) : blockingG α m 0 = α / 2 := by simp [blockingG_def]
@[simp] lemma blockingG_succ (α : ℝ) (m ℓ : ℕ) :
    blockingG α m (ℓ + 1) = compLambda α m * blockingG α m ℓ := by
  simp only [blockingG_def, pow_succ']; ring

/-- Geometric sequence `h_ℓ = ((m * α / 2 - 1) / (m + 1)) * λ ^ ℓ` of bar overlaps
(`main.tex` line 697). -/
noncomputable def blockingH (α : ℝ) (m ℓ : ℕ) : ℝ :=
  (((m : ℝ) * α / 2 - 1) / ((m : ℝ) + 1)) * (compLambda α m) ^ ℓ
lemma blockingH_def (α : ℝ) (m ℓ : ℕ) :
    blockingH α m ℓ = (((m : ℝ) * α / 2 - 1) / ((m : ℝ) + 1)) * (compLambda α m) ^ ℓ := rfl
@[simp] lemma blockingH_zero (α : ℝ) (m : ℕ) :
    blockingH α m 0 = ((m : ℝ) * α / 2 - 1) / ((m : ℝ) + 1) := by simp [blockingH_def]
@[simp] lemma blockingH_succ (α : ℝ) (m ℓ : ℕ) :
    blockingH α m (ℓ + 1) = compLambda α m * blockingH α m ℓ := by
  simp only [blockingH_def, pow_succ']; ring

/-- Cumulative horizontal shift sequence `S_ℓ`, defined by `S_0 = 0` and
`S_{ℓ+1} = S_ℓ - h_ℓ` for all `ℓ ≥ 0` (fixing the `ℓ ≥ 1` typo in `main.tex` line 700). -/
noncomputable def blockingS (α : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | ℓ + 1 => blockingS α m ℓ - blockingH α m ℓ
lemma blockingS_def (α : ℝ) (m : ℕ) :
    blockingS α m 0 = 0 ∧ ∀ ℓ : ℕ, blockingS α m (ℓ + 1) = blockingS α m ℓ - blockingH α m ℓ :=
  ⟨rfl, fun _ ↦ rfl⟩
@[simp] lemma blockingS_zero (α : ℝ) (m : ℕ) : blockingS α m 0 = 0 := rfl
@[simp] lemma blockingS_succ (α : ℝ) (m ℓ : ℕ) :
    blockingS α m (ℓ + 1) = blockingS α m ℓ - blockingH α m ℓ := rfl

lemma blockingF_pos {α : ℝ} {m : ℕ} (hm : 2 < α * (m : ℝ)) (ℓ : ℕ) : 0 < blockingF α m ℓ := by
  have hlam : 1 < compLambda α m := (one_lt_compLambda_iff α m).mpr hm
  rw [blockingF_def]; positivity

lemma blockingG_pos {α : ℝ} {m : ℕ} (hm : 2 < α * (m : ℝ)) (ℓ : ℕ) : 0 < blockingG α m ℓ := by
  have hlam : 1 < compLambda α m := (one_lt_compLambda_iff α m).mpr hm
  have hα : 0 < α := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [blockingG_def]; positivity

lemma blockingH_pos {α : ℝ} {m : ℕ} (hm : 2 < α * (m : ℝ)) (ℓ : ℕ) : 0 < blockingH α m ℓ := by
  have hlam : 1 < compLambda α m := (one_lt_compLambda_iff α m).mpr hm
  have hnum : 0 < (m : ℝ) * α / 2 - 1 := by linarith
  have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [blockingH_def]; positivity

/-- Exact consistency relation `m * (g_ℓ - h_ℓ) = f_ℓ + h_ℓ` for every layer `ℓ`. -/
theorem blocking_consistency (α : ℝ) (m ℓ : ℕ) :
    (m : ℝ) * (blockingG α m ℓ - blockingH α m ℓ) = blockingF α m ℓ + blockingH α m ℓ := by
  rw [blockingF_def, blockingG_def, blockingH_def]; field_simp [cast_add_one_ne_zero m]; ring

/-- Width recurrence `f_{ℓ+1} = f_ℓ + 2 h_ℓ`. -/
theorem blockingF_succ_eq (α : ℝ) (m ℓ : ℕ) :
    blockingF α m (ℓ + 1) = blockingF α m ℓ + 2 * blockingH α m ℓ := by
  rw [blockingF_succ, blockingF_def, blockingH_def, compLambda_def]
  field_simp [cast_add_one_ne_zero m]; ring

/-- Bar-width recurrence `g_{ℓ+1} = g_ℓ + α h_ℓ`. -/
theorem blockingG_succ_eq (α : ℝ) (m ℓ : ℕ) :
    blockingG α m (ℓ + 1) = blockingG α m ℓ + α * blockingH α m ℓ := by
  rw [blockingG_succ, blockingG_def, blockingH_def, compLambda_def]
  field_simp [cast_add_one_ne_zero m]; ring

lemma blockingG_eq_half_mul_blockingF (α : ℝ) (m ℓ : ℕ) :
    blockingG α m ℓ = (α / 2) * blockingF α m ℓ := by rw [blockingG_def, blockingF_def]

lemma blockingH_eq_const_mul_blockingF (α : ℝ) (m ℓ : ℕ) :
    blockingH α m ℓ = blockingH α m 0 * blockingF α m ℓ := by
  rw [blockingH_def, blockingH_zero, blockingF_def]

/-- Closed-sum expression `S_ℓ = - ∑ j < ℓ, h_j`. -/
theorem blockingS_eq_neg_sum (α : ℝ) (m : ℕ) :
    ∀ ℓ : ℕ, blockingS α m ℓ = - ∑ j ∈ Finset.range ℓ, blockingH α m j
  | 0 => by simp
  | ℓ + 1 => by rw [blockingS_succ, blockingS_eq_neg_sum α m ℓ, Finset.sum_range_succ]; ring

/-- Right-endpoint telescoping `S_{ℓ+1} + f_{ℓ+1} = S_ℓ + f_ℓ + h_ℓ`. -/
theorem blockingS_add_blockingF_succ (α : ℝ) (m ℓ : ℕ) :
    blockingS α m (ℓ + 1) + blockingF α m (ℓ + 1) =
      blockingS α m ℓ + blockingF α m ℓ + blockingH α m ℓ := by
  rw [blockingS_succ, blockingF_succ_eq]; ring

/-- Geometric-sum identity `(λ - 1) * S_ℓ = - h_0 * (λ ^ ℓ - 1)`. -/
theorem blockingS_geom_eq (α : ℝ) (m : ℕ) :
    ∀ ℓ : ℕ, (compLambda α m - 1) * blockingS α m ℓ =
      - blockingH α m 0 * ((compLambda α m) ^ ℓ - 1)
  | 0 => by simp
  | ℓ + 1 => by
    have ih := blockingS_geom_eq α m ℓ
    rw [blockingS_succ, mul_sub, ih, blockingH_eq_const_mul_blockingF α m ℓ, blockingF_def,
      pow_succ']
    ring

/-- Explicit closed form for `S_ℓ` when `2 < α * m`. -/
theorem blockingS_eq_div {α : ℝ} {m : ℕ} (hm : 2 < α * (m : ℝ)) (ℓ : ℕ) :
    blockingS α m ℓ =
      - blockingH α m 0 * (((compLambda α m) ^ ℓ - 1) / (compLambda α m - 1)) := by
  have hlam : 1 < compLambda α m := (one_lt_compLambda_iff α m).mpr hm
  have hne : compLambda α m - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam)
  have hgeom := blockingS_geom_eq α m ℓ; field_simp [hne]; linarith

lemma blocking_bar_zero_left (α : ℝ) (m ℓ : ℕ) :
    (0 : ℝ) * blockingG α m ℓ - (0 + 1 : ℝ) * blockingH α m ℓ + blockingS α m ℓ =
      blockingS α m (ℓ + 1) := by rw [blockingS_succ]; ring

lemma blocking_bar_last_right (α : ℝ) {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    (((m - 1 : ℕ) : ℝ) + 1) * blockingG α m ℓ - (((m - 1 : ℕ) : ℝ) + 1) * blockingH α m ℓ +
        blockingS α m ℓ =
      blockingS α m (ℓ + 1) + blockingF α m (ℓ + 1) := by
  have hm_cast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [hm_cast, blockingS_add_blockingF_succ]; linarith [blocking_consistency α m ℓ]

lemma blocking_bar_overlap (α : ℝ) (m ℓ k : ℕ) :
    (((k : ℝ) + 1) * blockingG α m ℓ - ((k : ℝ) + 1) * blockingH α m ℓ + blockingS α m ℓ) -
      (((k : ℝ) + 1) * blockingG α m ℓ - ((k : ℝ) + 2) * blockingH α m ℓ + blockingS α m ℓ) =
      blockingH α m ℓ := by ring

end MatrixAndSequences

section Witnesses

/-- Figure `\label{fig:comparison}` parameter check: for `α = 1, m = 3`, `λ = 5/4 > 1`. -/
theorem compLambda_one_three : compLambda 1 3 = 5 / 4 := by rw [compLambda_def]; norm_num

/-- Figure `\label{fig:comparison}` constraint check (`f = 4, g = 2, h = 1/2, m = 3`). -/
theorem figComparison_consistency : (3 : ℝ) * (2 - 1 / 2) = 4 + 1 / 2 := by norm_num

/-- Non-escape witness in Figure `\label{fig:comparison}`: at `t = 1/4 < α * h = 1/2`,
every reachable point has second coordinate `≤ 3`, so `(0, 4)` is not reached. -/
theorem not_mem_contRedAt_figComparison :
    (0, 4) ∉ contRedAt 1 (contRedInit 4) (contBlueBars 2 (1 / 2) 3) (1 / 4) := by
  intro hmem
  have hle := contRedAt_subset_le_height zero_le_one (by norm_num) (by decide : 1 ≤ 3)
    figComparison_consistency (by norm_num) (0, 4) hmem
  norm_num at hle

/-- Escape witness in Figure `\label{fig:comparison}`: for any `t > 1/2` and `y : ℝ`,
red reaches height `y`. -/
theorem exists_mem_contRedAt_figComparison (y : ℝ) {t : ℝ} (ht : 1 / 2 < t) :
    ∃ x : ℝ, (x, y) ∈ contRedAt 1 (contRedInit 4) (contBlueBars 2 (1 / 2) 3) t :=
  exists_mem_contRedAt_of_gt zero_lt_one (by norm_num) (by norm_num) (by decide : 1 ≤ 3)
    figComparison_consistency (by linarith) y

/-- Concrete non-vacuity and separation witness for `contRedAt` (`fig:comparison`). -/
theorem exists_contRedAt_and_not :
    (-3 / 4, 4) ∈ contRedAt 1 (contRedInit 4) (contBlueBars 2 (1 / 2) 3) (3 / 4) ∧
    (0, 4) ∉ contRedAt 1 (contRedInit 4) (contBlueBars 2 (1 / 2) 3) (1 / 4) := by
  refine ⟨?_, not_mem_contRedAt_figComparison⟩
  have hav : AvoidsSet [(0, 0), (-3 / 4, 0), (-3 / 4, 4)] (contBlueBars 2 (1 / 2) 3) := by
    rw [avoidsSet_cons_cons, avoidsSet_cons_cons, avoidsSet_singleton]
    refine ⟨disjoint_zero_seg_contBlueBars 2 (1 / 2) 3 rfl rfl, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro w hw hblue
      have hw1 := fst_eq_of_mem_hvSeg (u := (-3 / 4, 0)) (v := (-3 / 4, 4)) rfl hw
      rw [mem_contBlueBars_iff] at hblue
      rcases hblue with ⟨k, hk1, _, _⟩; dsimp only at hw1
      nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
    · intro hblue; rw [mem_contBlueBars_iff] at hblue
      rcases hblue with ⟨k, hk1, _, _⟩; nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
  refine mem_contRedAt_of_le zero_le_one (γ := [(0, 0), (-3 / 4, 0), (-3 / 4, 4)])
    (by simp) (by simp) (by simp) hav ?_
  simp only [contLen_apply, hvHorizLen_cons_cons, hvHorizLen_singleton, add_zero, sub_self,
    abs_zero]
  norm_num

end Witnesses

end Papers.arxiv_2405_14723
