module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Jorge Neves, Eliseo
   Sarmiento, "The minimum distance of a parameterized code over an even cycle",
   arXiv:2403.05445, https://arxiv.org/abs/2403.05445. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05445.ZeroCounts
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum Distance of a Parameterized Code over an Even Cycle

Formalizes Theorem 3.1 (`thm: the result`), the `k = 2` ($\mathcal{C}_4$) specialization example,
concrete intended-domain non-vacuity witnesses over $\mathbb{F}_3$ and $\mathbb{F}_4$, and
compiling counterexamples for the two minor statement discrepancies recorded in
`README.md#formalization-notes` from *The minimum distance of a parameterized code over an
even cycle* (`arXiv:2403.05445`).

## Main declarations

* `Papers.«arxiv-2403.05445».evenCycleDelta`,
  `Papers.«arxiv-2403.05445».evenCycleDelta_def`,
  `Papers.«arxiv-2403.05445».evenCycleDelta_pos_iff`:
  the comparison quantity $\Delta(k, q) = (q - 1)^{2k - 2} - q^k (q - 2)$ and its positivity
  characterization `(k = 4 ∧ 3 < q) ∨ 5 ≤ k` for `2 ≤ k` and `2 < q`.
* `Papers.«arxiv-2403.05445».evenCycleDistNumer_dvd`,
  `Papers.«arxiv-2403.05445».evenCycleDistNumer_pos`,
  `Papers.«arxiv-2403.05445».completeLinear_max_zeroSet_compare`:
  divisibility and zero-count comparison between incomplete and complete linear forms.
* `Papers.«arxiv-2403.05445».hammingMinDist_evenCycleCode_of_large`,
  `Papers.«arxiv-2403.05445».hammingMinDist_evenCycleCode_of_small`,
  `Papers.«arxiv-2403.05445».hammingMinDist_evenCycleCode`,
  `Papers.«arxiv-2403.05445».hammingMinDist_graphToricSubset_cycleGraph_even`:
  main minimum-distance theorem for `evenCycleCode` and `InformationTheory.graphToricSubset` of
  `SimpleGraph.cycleGraph (2 * k)`.
* `Papers.«arxiv-2403.05445».hammingMinDist_evenCycleCode_two`:
  the $k = 2$ ($\mathcal{C}_4$) example giving $(q - 2)^2$.
* `Papers.«arxiv-2403.05445».erratum_eq_length_cycleGraph_four_zmod_three`,
  `Papers.«arxiv-2403.05445».erratum_delta_k_eq_five_zmod_three`:
  compiling counterexamples for the two minor formula slips in the source preprint.

## Source correspondence

* `main.tex` (`arXiv:2403.05445`):
  * §3, `\label{thm: the result}`: `evenCycleDelta`, `evenCycleDelta_pos_iff`,
    `hammingMinDist_evenCycleCode_of_large`, `hammingMinDist_evenCycleCode_of_small`,
    `hammingMinDist_evenCycleCode`, `hammingMinDist_graphToricSubset_cycleGraph_even`.
  * §3, `\mathcal{C}_4` example: `hammingMinDist_evenCycleCode_two`.
-/

public section

namespace Papers.arxiv_2403_05445

/-! ### 1. Arithmetic comparison `evenCycleDelta` and numerator divisibility -/

section Comparison

/-- The comparison quantity $\Delta(k, q) = (q - 1)^{2k - 2} - q^k (q - 2)$. -/
def evenCycleDelta (k q : ℕ) : ℤ :=
  (q - 1 : ℤ) ^ (2 * k - 2) - (q : ℤ) ^ k * (q - 2 : ℤ)

/-- Definitional formula for `evenCycleDelta`. -/
theorem evenCycleDelta_def (k q : ℕ) :
    evenCycleDelta k q = (q - 1 : ℤ) ^ (2 * k - 2) - (q : ℤ) ^ k * (q - 2 : ℤ) :=
  (rfl)

private lemma evenCycleDelta_step {k q : ℕ} (hk : 2 ≤ k) :
    evenCycleDelta (k + 1) q =
      (q - 1 : ℤ) ^ 2 * evenCycleDelta k q +
        ((q : ℤ) ^ 2 - 3 * (q : ℤ) + 1) * (q : ℤ) ^ k * (q - 2 : ℤ) := by
  simp only [evenCycleDelta_def]
  have hexp : 2 * (k + 1) - 2 = (2 * k - 2) + 2 := by omega
  rw [hexp, pow_add, pow_succ]
  ring

private lemma evenCycleDelta_two_nonpos {q : ℕ} (hq : 2 < q) : evenCycleDelta 2 q ≤ 0 := by
  rw [evenCycleDelta_def]
  let r : ℤ := (q : ℤ) - 3
  have hr : 0 ≤ r := by omega
  have hid : ((q : ℤ) - 1) ^ (2 * 2 - 2) - (q : ℤ) ^ 2 * ((q : ℤ) - 2) =
      -(r ^ 3 + 6 * r ^ 2 + 11 * r + 5) := by
    dsimp only [r]
    ring
  rw [hid]
  have hpos : 0 ≤ r ^ 3 + 6 * r ^ 2 + 11 * r + 5 := by positivity
  linarith

private lemma evenCycleDelta_three_neg {q : ℕ} (hq : 2 < q) : evenCycleDelta 3 q < 0 := by
  rw [evenCycleDelta_def]
  let r : ℤ := (q : ℤ) - 3
  have hr : 0 ≤ r := by omega
  have hid : ((q : ℤ) - 1) ^ (2 * 3 - 2) - (q : ℤ) ^ 3 * ((q : ℤ) - 2) =
      -(2 * r ^ 3 + 12 * r ^ 2 + 22 * r + 11) := by
    dsimp only [r]
    ring
  rw [hid]
  have hpos : 0 < 2 * r ^ 3 + 12 * r ^ 2 + 22 * r + 11 := by positivity
  linarith

private lemma evenCycleDelta_four_three : evenCycleDelta 4 3 < 0 := by
  rw [evenCycleDelta_def]
  norm_num

private lemma evenCycleDelta_four_pos {q : ℕ} (hq : 3 < q) : 0 < evenCycleDelta 4 q := by
  rw [evenCycleDelta_def]
  let r : ℤ := (q : ℤ) - 4
  have hr : 0 ≤ r := by omega
  have hid : ((q : ℤ) - 1) ^ (2 * 4 - 2) - (q : ℤ) ^ 4 * ((q : ℤ) - 2) =
      r ^ 6 + 17 * r ^ 5 + 117 * r ^ 4 + 412 * r ^ 3 + 767 * r ^ 2 + 690 * r + 217 := by
    dsimp only [r]
    ring
  rw [hid]
  positivity

private lemma evenCycleDelta_five_three : 0 < evenCycleDelta 5 3 := by
  rw [evenCycleDelta_def]
  norm_num

private lemma evenCycleDelta_mono {k q : ℕ} (hk : 2 ≤ k) (hq : 2 < q)
    (hpos : 0 < evenCycleDelta k q) : 0 < evenCycleDelta (k + 1) q := by
  rw [evenCycleDelta_step hk]
  have h1 : (0 : ℤ) < (q - 1 : ℤ) ^ 2 := pow_pos (by omega) 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
  have h2 : (0 : ℤ) < (q : ℤ) ^ 2 - 3 * (q : ℤ) + 1 := by
    have : (q : ℤ) ^ 2 - 3 * (q : ℤ) + 1 = (q : ℤ) * ((q : ℤ) - 3) + 1 := by ring
    nlinarith
  have h3 : (0 : ℤ) < (q : ℤ) ^ k := pow_pos (by omega) k
  have h4 : (0 : ℤ) < (q - 2 : ℤ) := by omega
  exact add_pos (mul_pos h1 hpos) (mul_pos (mul_pos h2 h3) h4)

/-- Characterization of when $\Delta(k, q) > 0$ for `2 ≤ k` and `2 < q`:
$\Delta(k, q) > 0 \iff (k = 4 \land q > 3) \lor k \ge 5$. -/
theorem evenCycleDelta_pos_iff {k q : ℕ} (hk : 2 ≤ k) (hq : 2 < q) :
    0 < evenCycleDelta k q ↔ (k = 4 ∧ 3 < q) ∨ 5 ≤ k := by
  constructor
  · intro hpos
    by_contra hneg
    push Not at hneg
    rcases hneg with ⟨hk4, hk5⟩
    have hle4 : k ≤ 4 := by omega
    interval_cases k
    · exact absurd hpos (not_lt.mpr (evenCycleDelta_two_nonpos hq))
    · exact absurd hpos (not_lt.mpr (le_of_lt (evenCycleDelta_three_neg hq)))
    · have hq3 : q = 3 := by omega
      subst hq3
      exact absurd hpos (not_lt.mpr (le_of_lt evenCycleDelta_four_three))
  · rintro (⟨rfl, hq3⟩ | hk5)
    · exact evenCycleDelta_four_pos hq3
    · have hind : ∀ n : ℕ, 5 ≤ n → 0 < evenCycleDelta n q := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          rcases Nat.eq_or_lt_of_le hn with hm5 | hm5
          · have hm4 : m = 4 := by omega
            subst hm4
            rcases Nat.eq_or_lt_of_le hq with hq3 | hq3
            · have : q = 3 := by omega
              subst this
              exact evenCycleDelta_five_three
            · exact evenCycleDelta_mono (by omega) hq (evenCycleDelta_four_pos hq3)
          · exact evenCycleDelta_mono (by omega) hq (ih (by omega))
      exact hind k hk5

private lemma pow_sub_two_le_pred_pow_two_mul {q k : ℕ} (hq : 2 < q) (hk : 1 ≤ k) :
    (q : ℤ) ^ k * ((q : ℤ) - 2) + 1 ≤ ((q : ℤ) - 1) ^ (2 * k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with hm0 | hm1
    · have hm : m = 0 := by omega
      subst hm
      rw [show (0 + 1 : ℕ) = 1 by omega, pow_one, show 2 * 1 = 2 by omega]
      linarith [show ((q : ℤ) - 1) ^ 2 = (q : ℤ) * ((q : ℤ) - 2) + 1 by ring]
    · have ihm := ih (by omega)
      have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hsq : (q : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := by
        have h : ((q : ℤ) - 1) ^ 2 - (q : ℤ) = (q : ℤ) * ((q : ℤ) - 3) + 1 := by ring
        have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
        have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
        nlinarith
      have hq0 : (0 : ℤ) ≤ (q : ℤ) ^ m * ((q : ℤ) - 2) :=
        mul_nonneg (pow_nonneg (by omega) m) (by omega)
      have h1 : (q : ℤ) ^ (m + 1) * ((q : ℤ) - 2) + 1 ≤
          ((q : ℤ) - 1) ^ 2 * ((q : ℤ) ^ m * ((q : ℤ) - 2) + 1) := by
        have hlt : (q : ℤ) * ((q : ℤ) ^ m * ((q : ℤ) - 2)) ≤
            ((q : ℤ) - 1) ^ 2 * ((q : ℤ) ^ m * ((q : ℤ) - 2)) :=
          mul_le_mul_of_nonneg_right hsq hq0
        have hsq1 : (1 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := one_le_pow₀ hq1
        rw [pow_succ']
        linarith
      have h2 : ((q : ℤ) - 1) ^ 2 * ((q : ℤ) ^ m * ((q : ℤ) - 2) + 1) ≤
          ((q : ℤ) - 1) ^ (2 * (m + 1)) := by
        have hexp : 2 * (m + 1) = 2 + 2 * m := by omega
        rw [hexp, pow_add]
        exact mul_le_mul_of_nonneg_left ihm (sq_nonneg _)
      exact le_trans h1 h2

private lemma evenCycleDistNumer_int_dvd (q k : ℕ) (hq : 2 < q) (hk : 1 ≤ k) :
    ((q : ℤ) * ((q : ℤ) - 1)) ∣ (((q : ℤ) - 1) ^ (2 * k) - (q : ℤ) ^ k * ((q : ℤ) - 2) - 1) := by
  have hdvd := completeLinearNumer_dvd q k (by omega) hk
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hdvd_z :
      ((q : ℤ) * ((q : ℤ) - 1)) ∣
        (((q : ℤ) - 1) ^ (2 * k - 1) + (q : ℤ) ^ k * ((q : ℤ) - 2) + 1) := by
    exact_mod_cast hdvd
  let m : ℕ := 2 * k - 2
  have hexp1 : 2 * k = m + 2 := by omega
  have hexp2 : 2 * k - 1 = m + 1 := by omega
  have hid :
      ((q : ℤ) - 1) ^ (2 * k) - (q : ℤ) ^ k * ((q : ℤ) - 2) - 1 =
        ((q : ℤ) - 1) ^ m * ((q : ℤ) * ((q : ℤ) - 1)) -
          (((q : ℤ) - 1) ^ (2 * k - 1) + (q : ℤ) ^ k * ((q : ℤ) - 2) + 1) := by
    rw [hexp2, hexp1, pow_add, pow_add, pow_one]
    ring
  rw [hid]
  exact dvd_sub (dvd_mul_left _ _) hdvd_z

/-- Exact divisibility of `(q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1` by `q * (q - 1)` when `2 < q`
and `1 ≤ k`. -/
theorem evenCycleDistNumer_dvd (q k : ℕ) (hq : 2 < q) (hk : 1 ≤ k) :
    q * (q - 1) ∣ (q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1 := by
  have hz := evenCycleDistNumer_int_dvd q k hq hk
  have hge := pow_sub_two_le_pred_pow_two_mul hq hk
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hge_nat : q ^ k * (q - 2) + 1 ≤ (q - 1) ^ (2 * k) := by
    zify [hq1, hq2]
    linarith
  have hle1 : q ^ k * (q - 2) ≤ (q - 1) ^ (2 * k) := by omega
  have hsub1 : 1 ≤ (q - 1) ^ (2 * k) - q ^ k * (q - 2) := by omega
  have hcast_eq :
      ((((q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1 : ℕ) : ℤ)) =
        ((q : ℤ) - 1) ^ (2 * k) - (q : ℤ) ^ k * ((q : ℤ) - 2) - 1 := by
    zify [hq1, hq2, hle1, hsub1]
  have hden_eq : (((q * (q - 1) : ℕ) : ℤ)) = (q : ℤ) * ((q : ℤ) - 1) := by
    zify [hq1]
  have hcast :
      (((q * (q - 1) : ℕ) : ℤ)) ∣
        ((((q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1 : ℕ) : ℤ)) := by
    rw [hden_eq, hcast_eq]
    exact hz
  exact Int.ofNat_dvd.mp hcast

private lemma evenCycleDistNumer_strict_lt {q k : ℕ} (hq : 2 < q) (hk : 2 ≤ k) :
    (q : ℤ) ^ k * ((q : ℤ) - 2) + 1 < ((q : ℤ) - 1) ^ (2 * k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with hm1 | hm2
    · have hm : m = 1 := by omega
      subst hm
      have hdiff : ((q : ℤ) - 1) ^ 4 - ((q : ℤ) ^ 2 * ((q : ℤ) - 2) + 1) =
          (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) ^ 2 := by ring
      have hpos : (0 : ℤ) < (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) ^ 2 := by
        have hq0 : (0 : ℤ) < (q : ℤ) := by omega
        have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
        have hq2 : (0 : ℤ) < ((q : ℤ) - 2) ^ 2 := sq_pos_of_pos (by omega)
        exact mul_pos (mul_pos hq0 hq1) hq2
      rw [show 2 * (1 + 1) = 4 by omega, show (1 + 1 : ℕ) = 2 by omega]
      linarith
    · have ihm := ih (by omega)
      have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hsq : (q : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := by
        have h : ((q : ℤ) - 1) ^ 2 - (q : ℤ) = (q : ℤ) * ((q : ℤ) - 3) + 1 := by ring
        have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
        have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
        nlinarith
      have hq0 : (0 : ℤ) ≤ (q : ℤ) ^ m * ((q : ℤ) - 2) :=
        mul_nonneg (pow_nonneg (by omega) m) (by omega)
      have h1 : (q : ℤ) ^ (m + 1) * ((q : ℤ) - 2) + 1 ≤
          ((q : ℤ) - 1) ^ 2 * ((q : ℤ) ^ m * ((q : ℤ) - 2) + 1) := by
        have hlt : (q : ℤ) * ((q : ℤ) ^ m * ((q : ℤ) - 2)) ≤
            ((q : ℤ) - 1) ^ 2 * ((q : ℤ) ^ m * ((q : ℤ) - 2)) :=
          mul_le_mul_of_nonneg_right hsq hq0
        have hsq1 : (1 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := one_le_pow₀ hq1
        rw [pow_succ']
        linarith
      have hsq_pos : (0 : ℤ) < ((q : ℤ) - 1) ^ 2 := sq_pos_of_pos (by omega)
      have h2 : ((q : ℤ) - 1) ^ 2 * ((q : ℤ) ^ m * ((q : ℤ) - 2) + 1) <
          ((q : ℤ) - 1) ^ (2 * (m + 1)) := by
        have hexp : 2 * (m + 1) = 2 + 2 * m := by omega
        rw [hexp, pow_add]
        exact mul_lt_mul_of_pos_left ihm hsq_pos
      exact lt_of_le_of_lt h1 h2

/-- For `2 ≤ k` and `2 < q`, the small-cycle numerator `(q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1`
is strictly positive. -/
theorem evenCycleDistNumer_pos (q k : ℕ) (hq : 2 < q) (hk : 2 ≤ k) :
    0 < (q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1 := by
  have hz := evenCycleDistNumer_strict_lt hq hk
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hz_nat : q ^ k * (q - 2) + 1 < (q - 1) ^ (2 * k) := by
    zify [hq1, hq2]
    exact hz
  omega

/-- Comparison between `(q - 1) ^ (2 * k - 3)` and the complete-linear zero bound
`((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1))`, together with the exact
complement identity for the small-cycle minimum distance numerator. -/
theorem completeLinear_max_zeroSet_compare {q k : ℕ} (hq : 2 < q) (hk : 2 ≤ k) :
    (((k = 4 ∧ 3 < q) ∨ 5 ≤ k) →
      ((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1)) ≤
        (q - 1) ^ (2 * k - 3)) ∧
    (¬ ((k = 4 ∧ 3 < q) ∨ 5 ≤ k) →
      (q - 1) ^ (2 * k - 3) ≤
        ((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1))) ∧
    ((q - 1) ^ (2 * k - 2) -
        ((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1)) =
      ((q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1) / (q * (q - 1))) ∧
    ((q - 1) ^ (2 * k - 2) - (q - 1) ^ (2 * k - 3) = (q - 1) ^ (2 * k - 3) * (q - 2)) := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hdvdM := completeLinearNumer_dvd q k hq2 (by omega)
  let M : ℕ := ((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1))
  have hM_mul : q * (q - 1) * M = (q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1 :=
    Nat.mul_div_cancel' hdvdM
  have hM_int :
      (q : ℤ) * ((q : ℤ) - 1) * (M : ℤ) =
        ((q : ℤ) - 1) ^ (2 * k - 1) + (q : ℤ) ^ k * ((q : ℤ) - 2) + 1 := by
    exact_mod_cast hM_mul
  have hdiff_id :
      (q : ℤ) * ((q : ℤ) - 1) * (((q - 1 : ℤ) ^ (2 * k - 3)) - (M : ℤ)) =
        evenCycleDelta k q - 1 := by
    rw [evenCycleDelta_def, mul_sub, hM_int]
    have hexp1 : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    have hexp2 : 2 * k - 1 = (2 * k - 3) + 2 := by omega
    rw [hexp1, pow_add, pow_one, hexp2, pow_add]
    ring
  have hden_pos : (0 : ℤ) < (q : ℤ) * ((q : ℤ) - 1) := mul_pos (by omega) (by omega)
  have hlarge : ((k = 4 ∧ 3 < q) ∨ 5 ≤ k) → M ≤ (q - 1) ^ (2 * k - 3) := by
    intro hcond
    have hdelta : 0 < evenCycleDelta k q := (evenCycleDelta_pos_iff hk hq).mpr hcond
    have hnonneg : (0 : ℤ) ≤ evenCycleDelta k q - 1 := by omega
    rw [← hdiff_id] at hnonneg
    have hsub : (0 : ℤ) ≤ ((q - 1 : ℤ) ^ (2 * k - 3)) - (M : ℤ) :=
      le_of_mul_le_mul_left (by simpa [mul_zero] using hnonneg) hden_pos
    have hle_z : (M : ℤ) ≤ (q - 1 : ℤ) ^ (2 * k - 3) := sub_nonneg.mp hsub
    zify [hq1]
    exact hle_z
  have hsmall : ¬ ((k = 4 ∧ 3 < q) ∨ 5 ≤ k) → (q - 1) ^ (2 * k - 3) ≤ M := by
    intro hcond
    have hdelta : evenCycleDelta k q ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact hcond ((evenCycleDelta_pos_iff hk hq).mp hgt)
    have hneg : evenCycleDelta k q - 1 ≤ 0 := by omega
    rw [← hdiff_id] at hneg
    have hsub : ((q - 1 : ℤ) ^ (2 * k - 3)) - (M : ℤ) ≤ 0 :=
      le_of_mul_le_mul_left (by simpa [mul_zero] using hneg) hden_pos
    have hle_z : (q - 1 : ℤ) ^ (2 * k - 3) ≤ (M : ℤ) := sub_nonpos.mp hsub
    zify [hq1]
    exact hle_z
  have hcomp_eq : (q - 1) ^ (2 * k - 2) - M =
      ((q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1) / (q * (q - 1)) := by
    have hdvdD := evenCycleDistNumer_dvd q k hq (by omega)
    let D : ℕ := ((q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1) / (q * (q - 1))
    have hD_mul : q * (q - 1) * D = (q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1 :=
      Nat.mul_div_cancel' hdvdD
    have hpow : q ^ k * (q - 2) + 1 ≤ (q - 1) ^ (2 * k) := by
      have hpos := evenCycleDistNumer_pos q k hq hk
      omega
    have hle1 : q ^ k * (q - 2) ≤ (q - 1) ^ (2 * k) := by omega
    have hsub1 : 1 ≤ (q - 1) ^ (2 * k) - q ^ k * (q - 2) := by omega
    have hD_int :
        (q : ℤ) * ((q : ℤ) - 1) * (D : ℤ) =
          ((q : ℤ) - 1) ^ (2 * k) - (q : ℤ) ^ k * ((q : ℤ) - 2) - 1 := by
      have hc := congrArg (Nat.cast (R := ℤ)) hD_mul
      zify [hq1, hq2, hle1, hsub1] at hc
      linarith
    let m : ℕ := 2 * k - 2
    have hexp1 : 2 * k = m + 2 := by omega
    have hexp2 : 2 * k - 1 = m + 1 := by omega
    have hsum_int : (q : ℤ) * ((q : ℤ) - 1) * ((M : ℤ) + (D : ℤ)) =
        (q : ℤ) * ((q : ℤ) - 1) * ((q - 1 : ℤ) ^ m) := by
      rw [mul_add, hM_int, hD_int, hexp2, hexp1, pow_add, pow_add, pow_one]
      ring
    have hsum_eq : M + D = (q - 1) ^ (2 * k - 2) := by
      have hz := mul_left_cancel₀ hden_pos.ne' hsum_int
      have hznat : ((M + D : ℕ) : ℤ) = (((q - 1) ^ (2 * k - 2) : ℕ) : ℤ) := by
        simpa [m, Nat.cast_sub hq1] using hz
      exact Int.ofNat.inj hznat
    exact Nat.sub_eq_of_eq_add (hsum_eq.symm.trans (add_comm M D))
  have hcomp_large : (q - 1) ^ (2 * k - 2) - (q - 1) ^ (2 * k - 3) =
      (q - 1) ^ (2 * k - 3) * (q - 2) := by
    have hsub_eq : (q - 1) - 1 = q - 2 := by omega
    have hexp : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    rw [hexp, pow_succ]
    calc (q - 1) ^ (2 * k - 3) * (q - 1) - (q - 1) ^ (2 * k - 3)
        = (q - 1) ^ (2 * k - 3) * (q - 1) - (q - 1) ^ (2 * k - 3) * 1 := by rw [mul_one]
      _ = (q - 1) ^ (2 * k - 3) * ((q - 1) - 1) := by rw [← Nat.mul_sub_left_distrib]
      _ = (q - 1) ^ (2 * k - 3) * (q - 2) := by rw [hsub_eq]
  exact ⟨hlarge, hsmall, hcomp_eq, hcomp_large⟩

end Comparison

/-! ### 2. Main theorem: minimum distance of the even-cycle parameterized code -/

section MainTheorem

private lemma eval_witness_incomplete (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : 2 < Fintype.card Fq) {k : ℕ} (hk : 2 ≤ k) [Fintype ↥(evenCycleToricSet Fq k hk)]
    (i₀ : Fin (2 * k)) :
    let F₀ : MvPolynomial.homogeneousSubmodule (Fin (2 * k)) Fq 1 :=
      ⟨MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.X ⟨1, by omega⟩,
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
          ((MvPolynomial.isHomogeneous_X Fq _).sub (MvPolynomial.isHomogeneous_X Fq _))⟩
    let w₀ := InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 F₀
    w₀ ∈ evenCycleCode Fq k hk i₀ ∧ w₀ ≠ 0 ∧
      hammingNorm w₀ = (Fintype.card Fq - 1) ^ (2 * k - 3) * (Fintype.card Fq - 2) := by
  intro F₀ w₀
  have hmem : w₀ ∈ evenCycleCode Fq k hk i₀ := by
    rw [evenCycleCode_def]
    exact InformationTheory.mem_projEvalCode_iff.mpr ⟨F₀, rfl⟩
  have hzero := (card_zeroSet_X_zero_sub_X_one Fq hk).2
  have hsum := hammingNorm_projEvalLinearMap_evenCycleToricSet Fq hk i₀ F₀
  change hammingNorm w₀ +
      Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F₀.1 = 0} =
    (Fintype.card Fq - 1) ^ (2 * k - 2) at hsum
  rw [hzero] at hsum
  have hcmp := (completeLinear_max_zeroSet_compare hq hk).2.2.2
  have hnorm : hammingNorm w₀ = (Fintype.card Fq - 1) ^ (2 * k - 3) * (Fintype.card Fq - 2) := by
    omega
  have hpos : 0 < hammingNorm w₀ := by
    rw [hnorm]
    exact mul_pos (pow_pos (by omega) _) (by omega)
  have hne : w₀ ≠ 0 := fun h ↦ by
    rw [h, hammingNorm_zero] at hpos
    omega
  exact ⟨hmem, hne, hnorm⟩

private lemma eval_witness_complete (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : 2 < Fintype.card Fq) {k : ℕ} (hk : 2 ≤ k) [Fintype ↥(evenCycleToricSet Fq k hk)]
    (i₀ : Fin (2 * k)) :
    let α₁ : Fin (2 * k) → Fq :=
      if Even k then fun _ ↦ 1 else fun i ↦ if i.1 = 0 then -1 else 1
    let F₁ : MvPolynomial.homogeneousSubmodule (Fin (2 * k)) Fq 1 :=
      ⟨∑ i : Fin (2 * k), α₁ i • MvPolynomial.X i,
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
          (MvPolynomial.IsHomogeneous.sum Finset.univ
            (fun i ↦ α₁ i • MvPolynomial.X i) 1 fun i _ ↦ by
              rw [MvPolynomial.smul_eq_C_mul]
              exact (MvPolynomial.isHomogeneous_X Fq i).C_mul (α₁ i))⟩
    let w₁ := InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 F₁
    w₁ ∈ evenCycleCode Fq k hk i₀ ∧ w₁ ≠ 0 ∧
      hammingNorm w₁ =
        ((Fintype.card Fq - 1) ^ (2 * k) - Fintype.card Fq ^ k * (Fintype.card Fq - 2) - 1) /
          (Fintype.card Fq * (Fintype.card Fq - 1)) := by
  intro α₁ F₁ w₁
  have hα₁ : ∀ i, α₁ i ≠ 0 := fun i ↦ by
    dsimp only [α₁]
    by_cases hk_even : Even k
    · simp [hk_even]
    · simp only [hk_even, ↓reduceIte]
      split_ifs
      · exact neg_ne_zero.mpr one_ne_zero
      · exact one_ne_zero
  have heq_prod :
      ∏ j : Fin k, α₁ ⟨2 * j.1, by omega⟩ =
        (-1 : Fq) ^ k * ∏ j : Fin k, α₁ ⟨2 * j.1 + 1, by omega⟩ := by
    by_cases hk_even : Even k
    · have he : ∀ i, α₁ i = 1 := fun i ↦ by simp [α₁, hk_even]
      simp [he, hk_even.neg_one_pow]
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
      have hα_def : ∀ i, α₁ i = if i.1 = 0 then -1 else 1 := fun i ↦ by simp [α₁, hk_even]
      have hodd_prod : ∏ j : Fin k, α₁ ⟨2 * j.1 + 1, by omega⟩ = 1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        rw [hα_def]
        simp
      have heven_prod : ∏ j : Fin k, α₁ ⟨2 * j.1, by omega⟩ = -1 := by
        let j₀ : Fin k := ⟨0, by omega⟩
        rw [Finset.prod_eq_single j₀]
        · rw [hα_def]
          simp [j₀]
        · intro j _ hj
          rw [hα_def]
          have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          have h2j : 2 * j.1 ≠ 0 := by omega
          simp [h2j]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      rw [heven_prod, hodd_prod, mul_one, hk_odd.neg_one_pow]
  have hmem : w₁ ∈ evenCycleCode Fq k hk i₀ := by
    rw [evenCycleCode_def]
    exact InformationTheory.mem_projEvalCode_iff.mpr ⟨F₁, rfl⟩
  have hzero := ((card_zeroSet_completeLinearForm_le_and_eq_iff Fq hk α₁ hα₁).2).mpr heq_prod
  have hsum := hammingNorm_projEvalLinearMap_evenCycleToricSet Fq hk i₀ F₁
  change hammingNorm w₁ +
      Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F₁.1 = 0} =
    (Fintype.card Fq - 1) ^ (2 * k - 2) at hsum
  rw [hzero] at hsum
  have hcmp := (completeLinear_max_zeroSet_compare hq hk).2.2.1
  have hnorm :
      hammingNorm w₁ =
        ((Fintype.card Fq - 1) ^ (2 * k) - Fintype.card Fq ^ k * (Fintype.card Fq - 2) - 1) /
          (Fintype.card Fq * (Fintype.card Fq - 1)) := by
    omega
  have hdvd := evenCycleDistNumer_dvd (Fintype.card Fq) k hq (by omega)
  have hnum_pos := evenCycleDistNumer_pos (Fintype.card Fq) k hq hk
  have hmul :
      Fintype.card Fq * (Fintype.card Fq - 1) * hammingNorm w₁ =
        (Fintype.card Fq - 1) ^ (2 * k) - Fintype.card Fq ^ k * (Fintype.card Fq - 2) - 1 := by
    rw [hnorm]
    exact Nat.mul_div_cancel' hdvd
  have hpos : 0 < hammingNorm w₁ := by
    by_contra h0
    have hz : hammingNorm w₁ = 0 := by omega
    rw [hz, mul_zero] at hmul
    omega
  have hne : w₁ ≠ 0 := fun h ↦ by
    rw [h, hammingNorm_zero] at hpos
    omega
  exact ⟨hmem, hne, hnorm⟩

private lemma zeroSet_card_of_nonzero_codeword (Fq : Type*) [Field Fq] [Fintype Fq]
    (hq : 2 < Fintype.card Fq) {k : ℕ} (hk : 2 ≤ k)
    {f : MvPolynomial.homogeneousSubmodule (Fin (2 * k)) Fq 1} (hf : f ≠ 0) :
    (((k = 4 ∧ 3 < Fintype.card Fq) ∨ 5 ≤ k) →
      Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep f.1 = 0} ≤
        (Fintype.card Fq - 1) ^ (2 * k - 3)) ∧
    (¬ ((k = 4 ∧ 3 < Fintype.card Fq) ∨ 5 ≤ k) →
      Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep f.1 = 0} ≤
        ((Fintype.card Fq - 1) ^ (2 * k - 1) +
            Fintype.card Fq ^ k * (Fintype.card Fq - 2) + 1) /
          (Fintype.card Fq * (Fintype.card Fq - 1))) := by
  have hf_mem :
      f.1 ∈ Submodule.span Fq
        (Set.range (MvPolynomial.X : Fin (2 * k) → MvPolynomial (Fin (2 * k)) Fq)) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact f.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hf_mem
  obtain ⟨α, hα_eq⟩ := hf_mem
  have hα_sum : f.1 = ∑ i : Fin (2 * k), α i • MvPolynomial.X i := hα_eq.symm
  have hne : ∃ i, α i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hf
    apply Subtype.ext
    rw [hα_sum]
    simp [hzero]
  have hcmp := completeLinear_max_zeroSet_compare hq hk
  by_cases hz : ∃ i, α i = 0
  · have hbound := card_zeroSet_incompleteLinearForm_le Fq hk α hne hz
    rw [← hα_sum] at hbound
    exact ⟨fun _ ↦ hbound, fun hsmall ↦ hbound.trans (hcmp.2.1 hsmall)⟩
  · push Not at hz
    have hbound := (card_zeroSet_completeLinearForm_le_and_eq_iff Fq hk α hz).1
    rw [← hα_sum] at hbound
    exact ⟨fun hlarge ↦ hbound.trans (hcmp.1 hlarge), fun _ ↦ hbound⟩

/-- When `(k = 4 ∧ 3 < q) ∨ 5 ≤ k` and `2 < q`, the minimum Hamming distance of
`evenCycleCode Fq k hk i₀` is `(q - 1) ^ (2 * k - 3) * (q - 2)`. -/
theorem hammingMinDist_evenCycleCode_of_large (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : 2 < Fintype.card Fq) (k : ℕ) (hk : 2 ≤ k) [Fintype ↥(evenCycleToricSet Fq k hk)]
    (i₀ : Fin (2 * k)) (hlarge : (k = 4 ∧ 3 < Fintype.card Fq) ∨ 5 ≤ k) :
    (evenCycleCode Fq k hk i₀ : Set (↥(evenCycleToricSet Fq k hk) → Fq)).hammingMinDist =
      (Fintype.card Fq - 1) ^ (2 * k - 3) * (Fintype.card Fq - 2) := by
  let F₀ : MvPolynomial.homogeneousSubmodule (Fin (2 * k)) Fq 1 :=
    ⟨MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.X ⟨1, by omega⟩,
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
        ((MvPolynomial.isHomogeneous_X Fq _).sub (MvPolynomial.isHomogeneous_X Fq _))⟩
  let w₀ := InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 F₀
  obtain ⟨hw₀_mem, hw₀_ne, hw₀_norm⟩ := eval_witness_incomplete Fq hq hk i₀
  have hbot : (evenCycleCode Fq k hk i₀).toAddSubgroup ≠ ⊥ := fun h ↦ by
    have : w₀ ∈ (⊥ : AddSubgroup (↥(evenCycleToricSet Fq k hk) → Fq)) := h ▸ hw₀_mem
    exact hw₀_ne (AddSubgroup.mem_bot.mp this)
  apply le_antisymm
  · rw [← hw₀_norm]
    exact Set.hammingMinDist_le_hammingNorm (evenCycleCode Fq k hk i₀).zero_mem hw₀_mem hw₀_ne
  · rw [← Submodule.coe_toAddSubgroup (evenCycleCode Fq k hk i₀),
      Set.le_hammingMinDist_iff_hammingNorm hbot]
    intro w hw hw_ne
    have hw_mem : w ∈ evenCycleCode Fq k hk i₀ := hw
    rw [evenCycleCode_def, InformationTheory.projEvalCode_def, LinearMap.mem_range] at hw_mem
    obtain ⟨f, hf⟩ := hw_mem
    have hf_ne : f ≠ 0 := fun h ↦ hw_ne (by rw [← hf, h, map_zero])
    have hzero_le := (zeroSet_card_of_nonzero_codeword Fq hq hk hf_ne).1 hlarge
    have hsum := hammingNorm_projEvalLinearMap_evenCycleToricSet Fq hk i₀ f
    rw [hf] at hsum
    have hcmp := (completeLinear_max_zeroSet_compare hq hk).2.2.2
    omega

/-- When `k = 2 ∨ k = 3 ∨ (k = 4 ∧ q = 3)` and `2 < q`, the minimum Hamming distance of
`evenCycleCode Fq k hk i₀` is
`((q - 1) ^ (2 * k) - q ^ k * (q - 2) - 1) / (q * (q - 1))`. -/
theorem hammingMinDist_evenCycleCode_of_small (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : 2 < Fintype.card Fq) (k : ℕ) (hk : 2 ≤ k) [Fintype ↥(evenCycleToricSet Fq k hk)]
    (i₀ : Fin (2 * k)) (hsmall : k = 2 ∨ k = 3 ∨ (k = 4 ∧ Fintype.card Fq = 3)) :
    (evenCycleCode Fq k hk i₀ : Set (↥(evenCycleToricSet Fq k hk) → Fq)).hammingMinDist =
      ((Fintype.card Fq - 1) ^ (2 * k) - Fintype.card Fq ^ k * (Fintype.card Fq - 2) - 1) /
        (Fintype.card Fq * (Fintype.card Fq - 1)) := by
  let α₁ : Fin (2 * k) → Fq :=
    if Even k then fun _ ↦ 1 else fun i ↦ if i.1 = 0 then -1 else 1
  let F₁ : MvPolynomial.homogeneousSubmodule (Fin (2 * k)) Fq 1 :=
    ⟨∑ i : Fin (2 * k), α₁ i • MvPolynomial.X i,
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
        (MvPolynomial.IsHomogeneous.sum Finset.univ
          (fun i ↦ α₁ i • MvPolynomial.X i) 1 fun i _ ↦ by
            rw [MvPolynomial.smul_eq_C_mul]
            exact (MvPolynomial.isHomogeneous_X Fq i).C_mul (α₁ i))⟩
  let w₁ := InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 F₁
  obtain ⟨hw₁_mem, hw₁_ne, hw₁_norm⟩ := eval_witness_complete Fq hq hk i₀
  have hbot : (evenCycleCode Fq k hk i₀).toAddSubgroup ≠ ⊥ := fun h ↦ by
    have : w₁ ∈ (⊥ : AddSubgroup (↥(evenCycleToricSet Fq k hk) → Fq)) := h ▸ hw₁_mem
    exact hw₁_ne (AddSubgroup.mem_bot.mp this)
  have hnot_large : ¬ ((k = 4 ∧ 3 < Fintype.card Fq) ∨ 5 ≤ k) := by omega
  apply le_antisymm
  · rw [← hw₁_norm]
    exact Set.hammingMinDist_le_hammingNorm (evenCycleCode Fq k hk i₀).zero_mem hw₁_mem hw₁_ne
  · rw [← Submodule.coe_toAddSubgroup (evenCycleCode Fq k hk i₀),
      Set.le_hammingMinDist_iff_hammingNorm hbot]
    intro w hw hw_ne
    have hw_mem : w ∈ evenCycleCode Fq k hk i₀ := hw
    rw [evenCycleCode_def, InformationTheory.projEvalCode_def, LinearMap.mem_range] at hw_mem
    obtain ⟨f, hf⟩ := hw_mem
    have hf_ne : f ≠ 0 := fun h ↦ hw_ne (by rw [← hf, h, map_zero])
    have hzero_le := (zeroSet_card_of_nonzero_codeword Fq hq hk hf_ne).2 hnot_large
    have hsum := hammingNorm_projEvalLinearMap_evenCycleToricSet Fq hk i₀ f
    rw [hf] at hsum
    have hcmp := (completeLinear_max_zeroSet_compare hq hk).2.2.1
    omega

/-- Unified minimum Hamming distance formula for the degree-`1` parameterized code
`evenCycleCode Fq k hk i₀` over an even cycle of length `2 * k ≥ 4` and a finite field with
`q > 2` elements. -/
theorem hammingMinDist_evenCycleCode (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : 2 < Fintype.card Fq) (k : ℕ) (hk : 2 ≤ k) [Fintype ↥(evenCycleToricSet Fq k hk)]
    (i₀ : Fin (2 * k)) :
    (evenCycleCode Fq k hk i₀ : Set (↥(evenCycleToricSet Fq k hk) → Fq)).hammingMinDist =
      if (k = 4 ∧ 3 < Fintype.card Fq) ∨ 5 ≤ k then
        (Fintype.card Fq - 1) ^ (2 * k - 3) * (Fintype.card Fq - 2)
      else
        ((Fintype.card Fq - 1) ^ (2 * k) - Fintype.card Fq ^ k * (Fintype.card Fq - 2) - 1) /
          (Fintype.card Fq * (Fintype.card Fq - 1)) := by
  split_ifs with hcond
  · exact hammingMinDist_evenCycleCode_of_large Fq hq k hk i₀ hcond
  · have hsmall : k = 2 ∨ k = 3 ∨ (k = 4 ∧ Fintype.card Fq = 3) := by omega
    exact hammingMinDist_evenCycleCode_of_small Fq hq k hk i₀ hsmall

/-- Graph-toric formulation of the minimum Hamming distance formula for
`InformationTheory.projEvalCode` on
`InformationTheory.graphToricSubset Fq (SimpleGraph.cycleGraph (2 * k))` (`2 ≤ k`, `2 < q`). -/
theorem hammingMinDist_graphToricSubset_cycleGraph_even (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hq : 2 < Fintype.card Fq) (k : ℕ) (hk : 2 ≤ k)
    [Fintype ↥(InformationTheory.graphToricSubset Fq (SimpleGraph.cycleGraph (2 * k)))]
    (e₀ : (SimpleGraph.cycleGraph (2 * k)).edgeSet) :
    (InformationTheory.projEvalCode Fq
        (InformationTheory.graphToricSubset Fq (SimpleGraph.cycleGraph (2 * k))) e₀ 1 :
        Set (↥(InformationTheory.graphToricSubset Fq (SimpleGraph.cycleGraph (2 * k))) →
          Fq)).hammingMinDist =
      if (k = 4 ∧ 3 < Fintype.card Fq) ∨ 5 ≤ k then
        (Fintype.card Fq - 1) ^ (2 * k - 3) * (Fintype.card Fq - 2)
      else
        ((Fintype.card Fq - 1) ^ (2 * k) - Fintype.card Fq ^ k * (Fintype.card Fq - 2) - 1) /
          (Fintype.card Fq * (Fintype.card Fq - 1)) := by
  let _ : Fintype ↥(evenCycleToricSet Fq k hk) := Fintype.ofFinite _
  have hequiv := isMonomialEquivalent_evenCycleCode_graphToricSubset Fq k hk ⟨0, by omega⟩ e₀
  rw [hequiv.hammingMinDist_eq]
  exact hammingMinDist_evenCycleCode Fq hq k hk ⟨0, by omega⟩

/-- The `k = 2` ($\mathcal{C}_4$) specialization: for $q > 2$, the minimum Hamming distance of
`evenCycleCode Fq 2 hk i₀` equals $(q - 2)^2$. -/
theorem hammingMinDist_evenCycleCode_two (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : 2 < Fintype.card Fq) (hk : 2 ≤ 2) [Fintype ↥(evenCycleToricSet Fq 2 hk)]
    (i₀ : Fin (2 * 2)) :
    (evenCycleCode Fq 2 hk i₀ : Set (↥(evenCycleToricSet Fq 2 hk) → Fq)).hammingMinDist =
      (Fintype.card Fq - 2) ^ 2 := by
  rw [hammingMinDist_evenCycleCode_of_small Fq hq 2 hk i₀ (Or.inl rfl)]
  let q := Fintype.card Fq
  change ((q - 1) ^ (2 * 2) - q ^ 2 * (q - 2) - 1) / (q * (q - 1)) = (q - 2) ^ 2
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hden : 0 < q * (q - 1) := mul_pos (by omega) (by omega)
  have hpow : q ^ 2 * (q - 2) + 1 ≤ (q - 1) ^ (2 * 2) := by
    have hpos := evenCycleDistNumer_pos q 2 hq (by omega)
    omega
  have hle1 : q ^ 2 * (q - 2) ≤ (q - 1) ^ (2 * 2) := by omega
  have hsub1 : 1 ≤ (q - 1) ^ (2 * 2) - q ^ 2 * (q - 2) := by omega
  have hid_z :
      ((q : ℤ) - 1) ^ (2 * 2) - (q : ℤ) ^ 2 * ((q : ℤ) - 2) - 1 =
        ((q : ℤ) * ((q : ℤ) - 1)) * ((q : ℤ) - 2) ^ 2 := by ring
  have hid_nat : (q - 1) ^ (2 * 2) - q ^ 2 * (q - 2) - 1 = (q * (q - 1)) * (q - 2) ^ 2 := by
    zify [hq1, hq2, hle1, hsub1]
    linarith [hid_z]
  rw [hid_nat, Nat.mul_div_cancel_left _ hden]

end MainTheorem

/-! ### 3. Concrete intended-domain non-vacuity witnesses -/

section Witnesses

/-- Concrete small-cycle witness (`k = 2`, $q = 3$): over $\mathbb{F}_3$, the code over
$\mathcal{C}_4$ has length `4`, dimension `4`, and minimum distance `1`. -/
theorem evenCycleCode_witness_two_zmod_three :
    let hk : 2 ≤ 2 := by omega
    let _ : Fintype ↥(evenCycleToricSet (ZMod 3) 2 hk) := Fintype.ofFinite _
    Nat.card ↥(evenCycleToricSet (ZMod 3) 2 hk) = 4 ∧
      Module.finrank (ZMod 3) (evenCycleCode (ZMod 3) 2 hk 0) = 4 ∧
      (evenCycleCode (ZMod 3) 2 hk 0 :
        Set (↥(evenCycleToricSet (ZMod 3) 2 hk) → ZMod 3)).hammingMinDist = 1 := by
  intro hk _
  have hq : 2 < Fintype.card (ZMod 3) := by rw [ZMod.card]; norm_num
  have hlen := natCard_evenCycleToricSet (ZMod 3) 2 hk
  have hdim := finrank_evenCycleCode (ZMod 3) hq 2 hk 0
  have hdist := hammingMinDist_evenCycleCode_two (ZMod 3) hq hk 0
  rw [ZMod.card] at hlen hdist
  norm_num at hlen hdim hdist
  exact ⟨hlen, hdim, hdist⟩

/-- Concrete boundary small-cycle witness (`k = 4`, $q = 3$): over $\mathbb{F}_3$, the code over
$\mathcal{C}_8$ has length `64`, dimension `8`, and minimum distance `29`. -/
theorem evenCycleCode_witness_four_zmod_three :
    let hk : 2 ≤ 4 := by omega
    let _ : Fintype ↥(evenCycleToricSet (ZMod 3) 4 hk) := Fintype.ofFinite _
    Nat.card ↥(evenCycleToricSet (ZMod 3) 4 hk) = 64 ∧
      Module.finrank (ZMod 3) (evenCycleCode (ZMod 3) 4 hk 0) = 8 ∧
      (evenCycleCode (ZMod 3) 4 hk 0 :
        Set (↥(evenCycleToricSet (ZMod 3) 4 hk) → ZMod 3)).hammingMinDist = 29 := by
  intro hk _
  have hq : 2 < Fintype.card (ZMod 3) := by rw [ZMod.card]; norm_num
  have hlen := natCard_evenCycleToricSet (ZMod 3) 4 hk
  have hdim := finrank_evenCycleCode (ZMod 3) hq 4 hk 0
  have hdist := hammingMinDist_evenCycleCode (ZMod 3) hq 4 hk 0
  rw [ZMod.card] at hlen hdist
  norm_num at hlen hdim hdist
  exact ⟨hlen, hdim, hdist⟩

/-- Concrete large-cycle witness (`k = 5`, $q = 3$): over $\mathbb{F}_3$, the code over
$\mathcal{C}_{10}$ has length `256`, dimension `10`, and minimum distance `128`. -/
theorem evenCycleCode_witness_five_zmod_three :
    let hk : 2 ≤ 5 := by omega
    let _ : Fintype ↥(evenCycleToricSet (ZMod 3) 5 hk) := Fintype.ofFinite _
    Nat.card ↥(evenCycleToricSet (ZMod 3) 5 hk) = 256 ∧
      Module.finrank (ZMod 3) (evenCycleCode (ZMod 3) 5 hk 0) = 10 ∧
      (evenCycleCode (ZMod 3) 5 hk 0 :
        Set (↥(evenCycleToricSet (ZMod 3) 5 hk) → ZMod 3)).hammingMinDist = 128 := by
  intro hk _
  have hq : 2 < Fintype.card (ZMod 3) := by rw [ZMod.card]; norm_num
  have hlen := natCard_evenCycleToricSet (ZMod 3) 5 hk
  have hdim := finrank_evenCycleCode (ZMod 3) hq 5 hk 0
  have hdist := hammingMinDist_evenCycleCode (ZMod 3) hq 5 hk 0
  rw [ZMod.card] at hlen hdist
  norm_num at hlen hdim hdist
  exact ⟨hlen, hdim, hdist⟩

/-- Concrete non-prime field boundary witness (`k = 4`, $q = 4$): over $\mathbb{F}_4$
(`GaloisField 2 2`), the code over $\mathcal{C}_8$ has length `729`, dimension `8`, and minimum
distance `486`. -/
theorem evenCycleCode_witness_four_galoisField_two_two :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    let hk : 2 ≤ 4 := by omega
    let _ : Fintype ↥(evenCycleToricSet (GaloisField 2 2) 4 hk) := Fintype.ofFinite _
    Nat.card (GaloisField 2 2) = 4 ∧
      Nat.card ↥(evenCycleToricSet (GaloisField 2 2) 4 hk) = 729 ∧
      Module.finrank (GaloisField 2 2) (evenCycleCode (GaloisField 2 2) 4 hk 0) = 8 ∧
      (evenCycleCode (GaloisField 2 2) 4 hk 0 :
        Set (↥(evenCycleToricSet (GaloisField 2 2) 4 hk) → GaloisField 2 2)).hammingMinDist =
        486 := by
  intro _ _ hk _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hq : 2 < Fintype.card (GaloisField 2 2) := by rw [hcard]; norm_num
  have hlen := natCard_evenCycleToricSet (GaloisField 2 2) 4 hk
  have hdim := finrank_evenCycleCode (GaloisField 2 2) hq 4 hk 0
  have hdist := hammingMinDist_evenCycleCode (GaloisField 2 2) hq 4 hk 0
  rw [hcard] at hlen hdist
  norm_num at hlen hdim hdist
  exact ⟨by rw [Nat.card_eq_fintype_card, hcard], hlen, hdim, hdist⟩

/-- Concrete graph-toric witness for `SimpleGraph.cycleGraph 8` over $\mathbb{F}_3$: length `64`,
dimension `8`, and minimum distance `29`. -/
theorem graphToricSubset_witness_cycleGraph_eight_zmod_three :
    let G := SimpleGraph.cycleGraph (2 * 4)
    let e₀ : G.edgeSet := evenCycleEdgeEquiv 4 (by omega) 0
    let _ : Fintype ↥(InformationTheory.graphToricSubset (ZMod 3) G) := Fintype.ofFinite _
    Nat.card ↥(InformationTheory.graphToricSubset (ZMod 3) G) = 64 ∧
      Module.finrank (ZMod 3)
        (InformationTheory.projEvalCode (ZMod 3)
          (InformationTheory.graphToricSubset (ZMod 3) G) e₀ 1) = 8 ∧
      (InformationTheory.projEvalCode (ZMod 3)
          (InformationTheory.graphToricSubset (ZMod 3) G) e₀ 1 :
        Set (↥(InformationTheory.graphToricSubset (ZMod 3) G) → ZMod 3)).hammingMinDist = 29 := by
  intro G e₀ _
  have hq : 2 < Fintype.card (ZMod 3) := by rw [ZMod.card]; norm_num
  have hk : 2 ≤ 4 := by omega
  have hlen := natCard_graphToricSubset_cycleGraph_even (ZMod 3) hk
  have hdim := finrank_graphToricSubset_cycleGraph_even_code (ZMod 3) hq 4 hk e₀
  have hdist := hammingMinDist_graphToricSubset_cycleGraph_even (ZMod 3) hq 4 hk e₀
  rw [ZMod.card] at hlen hdist
  norm_num at hlen hdim hdist
  exact ⟨hlen, hdim, hdist⟩

end Witnesses

/-! ### 4. Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Counterexample on genuine carriers (`SimpleGraph.cycleGraph 4` over `ZMod 3`) showing that
the literal exponent `(q - 1)^{n - m - 1}` (with `m = |X|`) gives `1 / 2 ≠ 4 = m`, whereas the
repaired exponent `(q - 1)^{n - b₀ - 1}` yields `4`. -/
theorem erratum_eq_length_cycleGraph_four_zmod_three :
    let G := SimpleGraph.cycleGraph 4
    let q := Fintype.card (ZMod 3)
    let n := Fintype.card (Fin 4)
    let b₀ := Nat.card G.ConnectedComponent
    let γ := InformationTheory.nonBipartiteComponentCount G
    let m := Nat.card ↥(InformationTheory.graphToricSubset (ZMod 3) G)
    2 < q ∧ γ = 0 ∧ m = (q - 1) ^ (n - b₀ - 1) ∧
      ((q : ℚ) - 1) ^ ((n : ℤ) - (m : ℤ) - 1) ≠ (m : ℚ) := by
  intro G q n b₀ γ m
  have hk : 2 ≤ 2 := by omega
  have hq : q = 3 := ZMod.card 3
  have hn : n = 4 := Fintype.card_fin 4
  have hb₀ : b₀ = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr (connected_cycleGraph_even hk)
  have hγ : γ = 0 := nonBipartiteComponentCount_cycleGraph_even hk
  have hm : m = 4 := by
    simpa [m, G] using natCard_graphToricSubset_cycleGraph_even (ZMod 3) hk
  refine ⟨by omega, hγ, ?_, ?_⟩
  · rw [hq, hn, hb₀, hm]
    norm_num
  · rw [hq, hn, hm]
    norm_num

/-- Counterexample showing that `evenCycleDelta 5 3 = 13 > 0`, refuting the strict inequality
`k > 5` whereas `evenCycleDelta_pos_iff` holds for `k ≥ 5`. -/
theorem erratum_delta_k_eq_five_zmod_three :
    2 ≤ 5 ∧ 2 < 3 ∧ 0 < evenCycleDelta 5 3 ∧ ¬ ((5 > 5 ∧ 3 > 2) ∨ (5 = 4 ∧ 3 > 3)) := by
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [evenCycleDelta_def]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2403_05445
