module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irena Hrastnik Ladinek, "Optimal
   $L(2,1)$-labeling of certain strong graph bundles cycles over cycles", arXiv:2411.18992,
   https://arxiv.org/abs/2411.18992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Ring

/-!
# Modular Arithmetic for Strong Cycle-Bundle Labelings

This module formalizes the modular arithmetic claims and finite residue bounds used to establish
the $L(2,1)$-labeling conditions on strong graph bundles of cycles over cycles, verified under
standard Lean axioms.

## Main declarations

* `claim_one`: modular difference identity for `|a % n - b % n|`.
* `corollary_one_sufficient`, `corollary_one_forward_counterexample`,
  `corollary_one_repaired_lee`, `corollary_one_repaired_two_sided`: sound sufficient direction,
  counterexample to the converse, and repaired equivalences for modular label separation.
* `corollary_two`, `abs_linear_eleven_sub_mod_eq`: remainder of `|a * n - b|` modulo `n` and
  its specialization to modulus `11`.
* `emod_eleven_eq_of_dvd`, `exists_shift_rep_of_mod`, `natAbs_sub_toNat_mod_eleven_ge`: shift
  reparametrization and `ℕ`-valued label-separation helpers for multiples of `11`.
* `step1_adj_diff_mem`, `step1_adj_diff_bounds`, `step1_dist2_diff_bounds`,
  `step1_dist2_outer_diff_ne_seven`, `step2_seam_adj_f_bounds`, `step2_seam_adj_g_bounds`,
  `step2_seam_dist2_same_f_bounds`, `step2_seam_dist2_same_g_bounds`,
  `step2_seam_dist2_cross_f_bounds`, `step2_seam_dist2_cross_g_bounds`,
  `int_neg_one_pow_f_identity`, `int_neg_one_pow_g_identity`, and seam difference bounds:
  finite residue calculations and algebraic identities for the labelings `f_a` and `g_a`.
* `step2_prose_typo_counterexample`: refutation of the misprinted expression in Step 2(b)(i).

## Source correspondence

* Section 2: `claim_one`,
  `corollary_one_sufficient`, `corollary_one_forward_counterexample`, `corollary_one_repaired_*`,
  `corollary_two`.
* Section 3 (Step 1 and Step 2 arithmetic checks, `main.tex` lines 200, 217, 225, 234--240,
  248, 256--258, 274--283): modulus-11 helpers, finite residue lemmas, and seam bounds.

## Formalization Notes

1. Section 2: the forward implication of `|a % n - b % n| ≥ p ↔
   p ≤ |a - b| % n ≤ n - p` fails (witnessed at `(a, b, n, p) = (10, 0, 11, 2)` by
   `corollary_one_forward_counterexample`). The proof of Theorem 3.1 only invokes the valid
   backward implication (`corollary_one_sufficient`), and two-sided / Lee-distance repairs hold
   (`corollary_one_repaired_lee`, `corollary_one_repaired_two_sided`).
2. Section 3, Step 2(b)(i): in the justification for `g_a` at distance `2` in the seam fiber
   `0`, the second bracketed term prints `11 - [(2 + (4 + a) * j') mod 11] ∈ {1, 2, 9, 10}`
   instead of `11 - [(4 + a + 2 * j') mod 11]`; at `a = 1, j' = -2`, the printed expression
   evaluates to `8 ∉ {1, 2, 9, 10}` (`step2_prose_typo_counterexample`), while the intended
   expression for `g_a` holds (`step2_seam_dist2_same_g_bounds`).
-/

public section

namespace Papers.arxiv_2411_18992

/-! ### General modular-difference claims -/

private lemma claim_one_lt {a b n : ℤ} (hn : 1 ≤ n) (hlt : a % n < b % n) :
    |a % n - b % n| = |a - b| % n ∨ |a % n - b % n| = n - |a - b| % n := by
  have hn0 : 0 < n := by omega
  have ha_lo : 0 ≤ a % n := Int.emod_nonneg a (by omega)
  have hb_hi : b % n < n := Int.emod_lt_of_pos b hn0
  have h1 : (b - a) % n = b % n - a % n := by
    rw [Int.sub_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (a - b) % n = n - (b % n - a % n) := by
    rw [Int.sub_emod, Int.emod_eq_add_self_emod]
    have hadd : a % n - b % n + n = n - (b % n - a % n) := by omega
    rw [hadd]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rcases le_total 0 (a - b) with hab | hab
  · right; rw [abs_of_neg (by omega), neg_sub, abs_of_nonneg hab, h2]; omega
  · left; rw [abs_of_neg (by omega), neg_sub, abs_of_nonpos hab, neg_sub, h1]

/-- Exact relation between `|a % n - b % n|` and `|a - b| % n` for positive modulus `n`. -/
theorem claim_one (a b n : ℤ) (hn : 1 ≤ n) :
    |a % n - b % n| = |a - b| % n ∨ |a % n - b % n| = n - |a - b| % n := by
  by_cases hmod : a % n = b % n
  · have hzero1 : (a - b) % n = 0 := by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have hzero2 : (b - a) % n = 0 := by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
    left
    rcases le_total 0 (a - b) with hab | hab
    · rw [abs_of_nonneg hab, hzero1, hmod, sub_self, abs_zero]
    · rw [abs_of_nonpos hab, neg_sub, hzero2, hmod, sub_self, abs_zero]
  · rcases lt_or_gt_of_ne hmod with hlt | hlt
    · exact claim_one_lt hn hlt
    · rw [abs_sub_comm (a % n), abs_sub_comm a]
      exact claim_one_lt hn hlt

/-- Sufficient modular separation condition ensuring `p ≤ |a % n - b % n|`. -/
theorem corollary_one_sufficient (a b n p : ℤ) (hn : 1 ≤ n) (_hp : 1 ≤ p)
    (hlo : p ≤ |a - b| % n) (hhi : |a - b| % n ≤ n - p) :
    p ≤ |a % n - b % n| := by
  rcases claim_one a b n hn with h | h <;> omega

/-- Counterexample showing the forward implication of `p ≤ |a % n - b % n| ↔ p ≤ |a - b| % n ≤
n - p` fails for `(a, b, n, p) = (10, 0, 11, 2)`. -/
theorem corollary_one_forward_counterexample :
    ∃ a b n p : ℤ, 1 ≤ n ∧ 1 ≤ p ∧ p ≤ |a % n - b % n| ∧
      ¬ (p ≤ |a - b| % n ∧ |a - b| % n ≤ n - p) := by
  refine ⟨10, 0, 11, 2, by omega, by omega, ?_, ?_⟩ <;> decide

/-- Repaired equivalence via the cyclic Lee distance `min (|a - b| % n) (n - |a - b| % n)`. -/
theorem corollary_one_repaired_lee (a b n p : ℤ) (_hn : 1 ≤ n) (_hp : 1 ≤ p) :
    p ≤ min (|a - b| % n) (n - |a - b| % n) ↔
      p ≤ |a - b| % n ∧ |a - b| % n ≤ n - p := by
  omega

/-- Repaired two-sided equivalence matching the modular interval `[p, n - p]`. -/
theorem corollary_one_repaired_two_sided (a b n p : ℤ) (hn : 1 ≤ n) (_hp : 1 ≤ p) :
    p ≤ |a % n - b % n| ∧ |a % n - b % n| ≤ n - p ↔
      p ≤ |a - b| % n ∧ |a - b| % n ≤ n - p := by
  rcases claim_one a b n hn with h | h <;> omega

/-- Remainder of `|a * n - b|` modulo a positive integer `n`. -/
theorem corollary_two (a b n : ℤ) (hn : 1 ≤ n) :
    |a * n - b| % n = b % n ∨ |a * n - b| % n = n - b % n := by
  have hb_lo : 0 ≤ b % n := Int.emod_nonneg b (by omega)
  have hb_hi : b % n < n := Int.emod_lt_of_pos b (by omega)
  rcases le_total 0 (a * n - b) with h | h
  · rw [abs_of_nonneg h]
    have hrewrite : a * n - b = -b + n * a := by ring
    rw [hrewrite, Int.add_mul_emod_self_left]
    by_cases hbz : b % n = 0
    · left
      rw [hbz, Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero hbz))]
    · right
      have hneg : -b = (n - b % n) + n * (-(b / n) - 1) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod b n]
        ring
      rw [hneg, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  · left
    rw [abs_of_nonpos h]
    have hrewrite : -(a * n - b) = b + n * (-a) := by ring
    rw [hrewrite, Int.add_mul_emod_self_left]

/-! ### Modulus 11 reduction and shift-parameter lemmas -/

/-- Reducing modulo `n` preserves residues modulo `11` whenever `11 ∣ n`. -/
theorem emod_eleven_eq_of_dvd {n : ℕ} (hn_dvd : 11 ∣ n) (x : ℤ) :
    (x % (n : ℤ)) % 11 = x % 11 :=
  Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr hn_dvd)

/-- Any cyclic shift `ℓ = (11 * k + c) % n` with `11 ∣ n` admits an integer shift `11 * k' + c`. -/
theorem exists_shift_rep_of_mod {n : ℕ} (hn_dvd : 11 ∣ n) {ℓ c : ℤ} (k : ℤ)
    (hℓ : ℓ = (11 * k + c) % (n : ℤ)) : ∃ k' : ℤ, ℓ = 11 * k' + c := by
  rcases hn_dvd with ⟨q, hq⟩
  have hqn : (n : ℤ) = 11 * (q : ℤ) := by exact_mod_cast hq
  refine ⟨k - (q : ℤ) * ((11 * k + c) / (n : ℤ)), ?_⟩
  have hdiv := Int.mul_ediv_add_emod (11 * k + c) (n : ℤ)
  have hlin : 11 * (k - (q : ℤ) * ((11 * k + c) / (n : ℤ))) + c =
      11 * k + c - (n : ℤ) * ((11 * k + c) / (n : ℤ)) := by
    rw [hqn]; ring
  rw [hℓ, hlin]
  exact eq_sub_of_add_eq' hdiv

/-- Specialization of the linear remainder identity to modulus `11`. -/
theorem abs_linear_eleven_sub_mod_eq (q b : ℤ) :
    |q * 11 - b| % 11 = b % 11 ∨ |q * 11 - b| % 11 = 11 - b % 11 :=
  corollary_two q b 11 (by omega)

/-- Lower bound on the `ℕ`-valued label distance `(x % 11).toNat` vs `(y % 11).toNat`. -/
theorem natAbs_sub_toNat_mod_eleven_ge (p : ℕ) (hp : 1 ≤ p) {x y : ℤ}
    (hlo : (p : ℤ) ≤ |x - y| % 11) (hhi : |x - y| % 11 ≤ 11 - (p : ℤ)) :
    p ≤ (((x % 11).toNat : ℤ) - ((y % 11).toNat : ℤ)).natAbs := by
  have hx : 0 ≤ x % 11 := Int.emod_nonneg x (by omega)
  have hy : 0 ≤ y % 11 := Int.emod_nonneg y (by omega)
  have hcor := corollary_one_sufficient x y 11 p (by omega) (by exact_mod_cast hp) hlo hhi
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  rcases le_total 0 (x % 11 - y % 11) with h | h
  · rw [abs_of_nonneg h] at hcor; omega
  · rw [abs_of_nonpos h] at hcor; omega

/-! ### Finite residue checks for Step 1 and Step 2 -/

private lemma int_mem_Icc_two {x : ℤ} (hx : -2 ≤ x ∧ x ≤ 2) :
    x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by
  omega

/-- Step 1 adjacency differences for `f_a` lie in `{2, 3, 4, 5, 6, 7, 8}` modulo `11`. -/
theorem step1_adj_diff_mem {a : ℕ} (ha : a = 1 ∨ a = 2) {i' j' : ℤ}
    (hi' : i' = -1 ∨ i' = 0 ∨ i' = 1) (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hne : ¬ (i' = 0 ∧ j' = 0)) :
    |2 * i' + (4 + (a : ℤ)) * j'| % 11 ∈ ({2, 3, 4, 5, 6, 7, 8} : Set ℤ) := by
  rcases ha with rfl | rfl <;>
    rcases hi' with rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hne
    | (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Step 1 adjacency differences for `f_a` satisfy `2 ≤ ... ≤ 9` modulo `11`. -/
theorem step1_adj_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {i' j' : ℤ}
    (hi' : i' = -1 ∨ i' = 0 ∨ i' = 1) (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hne : ¬ (i' = 0 ∧ j' = 0)) :
    2 ≤ |2 * i' + (4 + (a : ℤ)) * j'| % 11 ∧
      |2 * i' + (4 + (a : ℤ)) * j'| % 11 ≤ 9 := by
  have hmem := step1_adj_diff_mem ha hi' hj' hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-- Step 1 adjacency differences for `g_a` lie in `{2, 3, 4, 5, 6, 7, 8}` modulo `11`. -/
theorem step1_adj_diff_g_mem {a : ℕ} (ha : a = 1 ∨ a = 2) {i' j' : ℤ}
    (hi' : i' = -1 ∨ i' = 0 ∨ i' = 1) (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hne : ¬ (i' = 0 ∧ j' = 0)) :
    |(4 + (a : ℤ)) * i' + 2 * j'| % 11 ∈ ({2, 3, 4, 5, 6, 7, 8} : Set ℤ) := by
  rw [add_comm]
  exact step1_adj_diff_mem ha hj' hi' (fun ⟨hj0, hi0⟩ => hne ⟨hi0, hj0⟩)

/-- Step 1 adjacency differences for `g_a` satisfy `2 ≤ ... ≤ 9` modulo `11`. -/
theorem step1_adj_diff_g_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {i' j' : ℤ}
    (hi' : i' = -1 ∨ i' = 0 ∨ i' = 1) (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hne : ¬ (i' = 0 ∧ j' = 0)) :
    2 ≤ |(4 + (a : ℤ)) * i' + 2 * j'| % 11 ∧
      |(4 + (a : ℤ)) * i' + 2 * j'| % 11 ≤ 9 := by
  rw [add_comm]
  exact step1_adj_diff_bounds ha hj' hi' (fun ⟨hj0, hi0⟩ => hne ⟨hi0, hj0⟩)

/-- Step 1 distance-2 differences for `f_a` satisfy `1 ≤ ... ≤ 10` modulo `11`. -/
theorem step1_dist2_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {i'' j'' : ℤ}
    (hi'' : -2 ≤ i'' ∧ i'' ≤ 2) (hj'' : -2 ≤ j'' ∧ j'' ≤ 2)
    (hne : ¬ (i'' = 0 ∧ j'' = 0)) :
    1 ≤ |2 * i'' + (4 + (a : ℤ)) * j''| % 11 ∧
      |2 * i'' + (4 + (a : ℤ)) * j''| % 11 ≤ 10 := by
  rcases ha with rfl | rfl <;>
    rcases int_mem_Icc_two hi'' with rfl | rfl | rfl | rfl | rfl <;>
    rcases int_mem_Icc_two hj'' with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd ⟨rfl, rfl⟩ hne | decide

/-- Outer distance-2 differences (`|i''| = 2 ∨ |j''| = 2`) for `f_a` avoid `0` and `7` mod `11`. -/
theorem step1_dist2_outer_diff_ne_seven {a : ℕ} (ha : a = 1 ∨ a = 2) {i'' j'' : ℤ}
    (hi'' : -2 ≤ i'' ∧ i'' ≤ 2) (hj'' : -2 ≤ j'' ∧ j'' ≤ 2)
    (houter : |i''| = 2 ∨ |j''| = 2) :
    |2 * i'' + (4 + (a : ℤ)) * j''| % 11 ∈
      ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Set ℤ) \ {7} := by
  rcases ha with rfl | rfl <;>
    rcases int_mem_Icc_two hi'' with rfl | rfl | rfl | rfl | rfl <;>
    rcases int_mem_Icc_two hj'' with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd houter (by decide)
    | (simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Step 1 distance-2 differences for `g_a` satisfy `1 ≤ ... ≤ 10` modulo `11`. -/
theorem step1_dist2_diff_g_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {i'' j'' : ℤ}
    (hi'' : -2 ≤ i'' ∧ i'' ≤ 2) (hj'' : -2 ≤ j'' ∧ j'' ≤ 2)
    (hne : ¬ (i'' = 0 ∧ j'' = 0)) :
    1 ≤ |(4 + (a : ℤ)) * i'' + 2 * j''| % 11 ∧
      |(4 + (a : ℤ)) * i'' + 2 * j''| % 11 ≤ 10 := by
  rw [add_comm]
  exact step1_dist2_diff_bounds ha hj'' hi'' (fun ⟨hj0, hi0⟩ => hne ⟨hi0, hj0⟩)

/-- Outer distance-2 differences (`|i''| = 2 ∨ |j''| = 2`) for `g_a` avoid `0` and `7` mod `11`. -/
theorem step1_dist2_outer_diff_g_ne_seven {a : ℕ} (ha : a = 1 ∨ a = 2) {i'' j'' : ℤ}
    (hi'' : -2 ≤ i'' ∧ i'' ≤ 2) (hj'' : -2 ≤ j'' ∧ j'' ≤ 2)
    (houter : |i''| = 2 ∨ |j''| = 2) :
    |(4 + (a : ℤ)) * i'' + 2 * j''| % 11 ∈
      ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Set ℤ) \ {7} := by
  rw [add_comm]
  exact step1_dist2_outer_diff_ne_seven ha hj'' hi'' houter.symm

/-- Seam adjacency residue sets for `f_a` across fibers `{m - 1}` and `{0}`. -/
theorem step2_seam_adj_f_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1) :
    (2 + (4 + (a : ℤ)) * j') % 11 ∈ ({2, 7, 8} : Set ℤ) ∧
      11 - (2 + (4 + (a : ℤ)) * j') % 11 ∈ ({3, 4, 9} : Set ℤ) := by
  rcases ha with rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Interval `[2, 9]` bounds corollary for Step 2 seam adjacency under `f_a`. -/
theorem step2_seam_adj_f_interval {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1) :
    (2 ≤ (2 + (4 + (a : ℤ)) * j') % 11 ∧ (2 + (4 + (a : ℤ)) * j') % 11 ≤ 9) ∧
      (2 ≤ 11 - (2 + (4 + (a : ℤ)) * j') % 11 ∧
        11 - (2 + (4 + (a : ℤ)) * j') % 11 ≤ 9) := by
  have ⟨h1, h2⟩ := step2_seam_adj_f_bounds ha hj'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega

/-- Seam adjacency residue sets for `g_a` across fibers `{m - 1}` and `{0}`. -/
theorem step2_seam_adj_g_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1) :
    (4 + (a : ℤ) + 2 * j') % 11 ∈ ({3, 4, 5, 6, 7, 8} : Set ℤ) ∧
      11 - (4 + (a : ℤ) + 2 * j') % 11 ∈ ({3, 4, 5, 6, 7, 8} : Set ℤ) := by
  rcases ha with rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Interval `[2, 9]` bounds corollary for Step 2 seam adjacency under `g_a`. -/
theorem step2_seam_adj_g_interval {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1) :
    (2 ≤ (4 + (a : ℤ) + 2 * j') % 11 ∧ (4 + (a : ℤ) + 2 * j') % 11 ≤ 9) ∧
      (2 ≤ 11 - (4 + (a : ℤ) + 2 * j') % 11 ∧
        11 - (4 + (a : ℤ) + 2 * j') % 11 ≤ 9) := by
  have ⟨h1, h2⟩ := step2_seam_adj_g_bounds ha hj'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega

/-- Seam distance-2 residue sets (`j' ∈ {-2, 2}`) for `f_a` between `{m - 1}` and `{0}`. -/
theorem step2_seam_dist2_same_f_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -2 ∨ j' = 2) :
    (2 + (4 + (a : ℤ)) * j') % 11 ∈ ({1, 3} : Set ℤ) ∧
      11 - (2 + (4 + (a : ℤ)) * j') % 11 ∈ ({8, 10} : Set ℤ) := by
  rcases ha with rfl | rfl <;> rcases hj' with rfl | rfl <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Interval `[1, 10]` bounds corollary for Step 2 seam distance-2 (`j' ∈ {-2, 2}`) under `f_a`. -/
theorem step2_seam_dist2_same_f_interval {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -2 ∨ j' = 2) :
    (1 ≤ (2 + (4 + (a : ℤ)) * j') % 11 ∧ (2 + (4 + (a : ℤ)) * j') % 11 ≤ 10) ∧
      (1 ≤ 11 - (2 + (4 + (a : ℤ)) * j') % 11 ∧
        11 - (2 + (4 + (a : ℤ)) * j') % 11 ≤ 10) := by
  have ⟨h1, h2⟩ := step2_seam_dist2_same_f_bounds ha hj'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega

/-- Seam distance-2 residue sets (`j' ∈ {-2, 2}`) for `g_a` between `{m - 1}` and `{0}`. -/
theorem step2_seam_dist2_same_g_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -2 ∨ j' = 2) :
    (4 + (a : ℤ) + 2 * j') % 11 ∈ ({1, 2, 9, 10} : Set ℤ) ∧
      11 - (4 + (a : ℤ) + 2 * j') % 11 ∈ ({1, 2, 9, 10} : Set ℤ) := by
  rcases ha with rfl | rfl <;> rcases hj' with rfl | rfl <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Interval `[1, 10]` bounds corollary for Step 2 seam distance-2 (`j' ∈ {-2, 2}`) under `g_a`. -/
theorem step2_seam_dist2_same_g_interval {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : j' = -2 ∨ j' = 2) :
    (1 ≤ (4 + (a : ℤ) + 2 * j') % 11 ∧ (4 + (a : ℤ) + 2 * j') % 11 ≤ 10) ∧
      (1 ≤ 11 - (4 + (a : ℤ) + 2 * j') % 11 ∧
        11 - (4 + (a : ℤ) + 2 * j') % 11 ≤ 10) := by
  have ⟨h1, h2⟩ := step2_seam_dist2_same_g_bounds ha hj'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega

/-- Cross-fiber seam distance-2 residue sets (`-2 ≤ j' ≤ 2`) for `f_a`. -/
theorem step2_seam_dist2_cross_f_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : -2 ≤ j' ∧ j' ≤ 2) :
    (4 + (4 + (a : ℤ)) * j') % 11 ∈ ({3, 4, 5, 9, 10} : Set ℤ) ∧
      11 - (4 + (4 + (a : ℤ)) * j') % 11 ∈ ({1, 2, 6, 7, 8} : Set ℤ) := by
  rcases ha with rfl | rfl <;>
    rcases int_mem_Icc_two hj' with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Interval `[1, 10]` bounds corollary for cross-fiber seam distance-2 under `f_a`. -/
theorem step2_seam_dist2_cross_f_interval {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : -2 ≤ j' ∧ j' ≤ 2) :
    (1 ≤ (4 + (4 + (a : ℤ)) * j') % 11 ∧ (4 + (4 + (a : ℤ)) * j') % 11 ≤ 10) ∧
      (1 ≤ 11 - (4 + (4 + (a : ℤ)) * j') % 11 ∧
        11 - (4 + (4 + (a : ℤ)) * j') % 11 ≤ 10) := by
  have ⟨h1, h2⟩ := step2_seam_dist2_cross_f_bounds ha hj'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega

/-- Cross-fiber seam distance-2 residue sets (`-2 ≤ j' ≤ 2`) for `g_a`. -/
theorem step2_seam_dist2_cross_g_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : -2 ≤ j' ∧ j' ≤ 2) :
    (2 * (4 + (a : ℤ) + j')) % 11 ∈ ({1, 3, 5, 6, 8, 10} : Set ℤ) ∧
      11 - (2 * (4 + (a : ℤ) + j')) % 11 ∈ ({1, 3, 5, 6, 8, 10} : Set ℤ) := by
  rcases ha with rfl | rfl <;>
    rcases int_mem_Icc_two hj' with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Interval `[1, 10]` bounds corollary for cross-fiber seam distance-2 under `g_a`. -/
theorem step2_seam_dist2_cross_g_interval {a : ℕ} (ha : a = 1 ∨ a = 2) {j' : ℤ}
    (hj' : -2 ≤ j' ∧ j' ≤ 2) :
    (1 ≤ (2 * (4 + (a : ℤ) + j')) % 11 ∧ (2 * (4 + (a : ℤ) + j')) % 11 ≤ 10) ∧
      (1 ≤ 11 - (2 * (4 + (a : ℤ) + j')) % 11 ∧
        11 - (2 * (4 + (a : ℤ) + j')) % 11 ≤ 10) := by
  have ⟨h1, h2⟩ := step2_seam_dist2_cross_g_bounds ha hj'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega

/-- Counterexample refuting the misprinted membership assertion in Step 2(b)(i) (equals `8`). -/
theorem step2_prose_typo_counterexample :
    (11 - (2 + (4 + (1 : ℤ)) * (-2)) % 11) ∉ ({1, 2, 9, 10} : Set ℤ) := by
  have hval : 11 - (2 + (4 + (1 : ℤ)) * (-2)) % 11 = 8 := by decide
  rw [hval]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Algebraic sign-power identity used in the `f_a` seam reduction for `a ∈ {1, 2}`. -/
theorem int_neg_one_pow_f_identity {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (1 - (-1 : ℤ) ^ a * (8 + 2 * (a : ℤ))) = 11 * (-1 : ℤ) ^ (a + 1) := by
  rcases ha with rfl | rfl <;> decide

/-- Algebraic sign-power identity used in the `g_a` seam reduction for `a ∈ {1, 2}`. -/
theorem int_neg_one_pow_g_identity {a : ℕ} (ha : a = 1 ∨ a = 2) :
    4 + (a : ℤ) - 6 * (-1 : ℤ) ^ a = 11 ∨ 4 + (a : ℤ) - 6 * (-1 : ℤ) ^ a = 0 := by
  rcases ha with rfl | rfl <;> decide

/-! ### Step 2 seam difference reductions -/

private lemma abs_eleven_sub_interval {q b lo hi : ℤ}
    (h : (lo ≤ b % 11 ∧ b % 11 ≤ hi) ∧ (lo ≤ 11 - b % 11 ∧ 11 - b % 11 ≤ hi)) :
    lo ≤ |q * 11 - b| % 11 ∧ |q * 11 - b| % 11 ≤ hi := by
  rcases abs_linear_eleven_sub_mod_eq q b with hmod | hmod <;> rw [hmod]
  · exact h.1
  · exact h.2

private lemma seam_f_linear_rewrite {a : ℕ} (ha : a = 1 ∨ a = 2) (m k' j' ℓ : ℤ)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 4 * m) :
    2 * (m - 1) - (4 + (a : ℤ)) * (j' + ℓ) =
      (2 * m * (-1 : ℤ) ^ (a + 1) - (4 + (a : ℤ)) * k') * 11 -
        (2 + (4 + (a : ℤ)) * j') := by
  have hid := int_neg_one_pow_f_identity ha
  have h1 : 2 * (m - 1) - (4 + (a : ℤ)) * (j' + (11 * k' + (-1 : ℤ) ^ a * 4 * m)) =
      2 * m * (1 - (-1 : ℤ) ^ a * (8 + 2 * (a : ℤ))) -
        (2 + (4 + (a : ℤ)) * j') - (4 + (a : ℤ)) * 11 * k' := by ring
  rw [hℓ, h1, hid]; ring

private lemma seam_g_linear_rewrite {a : ℕ} (ha : a = 1 ∨ a = 2) (m k' j' ℓ : ℤ)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 3 * m) :
    ∃ q : ℤ, (4 + (a : ℤ)) * (m - 1) - 2 * (j' + ℓ) =
      q * 11 - (4 + (a : ℤ) + 2 * j') := by
  rcases ha with rfl | rfl
  · refine ⟨m - 2 * k', ?_⟩; rw [hℓ]; norm_num; ring
  · refine ⟨-2 * k', ?_⟩; rw [hℓ]; norm_num; ring

/-- Seam adjacency difference bounds `[2, 9]` for `f_a` between fibers `{m - 1}` and `{0}`. -/
theorem step2_seam_adj_f_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {m k' j' ℓ : ℤ}
    (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 4 * m) :
    2 ≤ |2 * (m - 1) - (4 + (a : ℤ)) * (j' + ℓ)| % 11 ∧
      |2 * (m - 1) - (4 + (a : ℤ)) * (j' + ℓ)| % 11 ≤ 9 := by
  rw [seam_f_linear_rewrite ha m k' j' ℓ hℓ]
  exact abs_eleven_sub_interval (step2_seam_adj_f_interval ha hj')

/-- Seam adjacency difference bounds `[2, 9]` for `g_a` between fibers `{m - 1}` and `{0}`. -/
theorem step2_seam_adj_g_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {m k' j' ℓ : ℤ}
    (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 3 * m) :
    2 ≤ |(4 + (a : ℤ)) * (m - 1) - 2 * (j' + ℓ)| % 11 ∧
      |(4 + (a : ℤ)) * (m - 1) - 2 * (j' + ℓ)| % 11 ≤ 9 := by
  obtain ⟨q, hq⟩ := seam_g_linear_rewrite ha m k' j' ℓ hℓ
  rw [hq]
  exact abs_eleven_sub_interval (step2_seam_adj_g_interval ha hj')

/-- Seam same-fiber distance-2 difference bounds `[1, 10]` for `f_a` (`j' ∈ {-2, 2}`). -/
theorem step2_seam_dist2_same_f_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {m k' j' ℓ : ℤ}
    (hj' : j' = -2 ∨ j' = 2)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 4 * m) :
    1 ≤ |2 * (m - 1) - (4 + (a : ℤ)) * (j' + ℓ)| % 11 ∧
      |2 * (m - 1) - (4 + (a : ℤ)) * (j' + ℓ)| % 11 ≤ 10 := by
  rw [seam_f_linear_rewrite ha m k' j' ℓ hℓ]
  exact abs_eleven_sub_interval (step2_seam_dist2_same_f_interval ha hj')

/-- Seam same-fiber distance-2 difference bounds `[1, 10]` for `g_a` (`j' ∈ {-2, 2}`). -/
theorem step2_seam_dist2_same_g_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {m k' j' ℓ : ℤ}
    (hj' : j' = -2 ∨ j' = 2)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 3 * m) :
    1 ≤ |(4 + (a : ℤ)) * (m - 1) - 2 * (j' + ℓ)| % 11 ∧
      |(4 + (a : ℤ)) * (m - 1) - 2 * (j' + ℓ)| % 11 ≤ 10 := by
  obtain ⟨q, hq⟩ := seam_g_linear_rewrite ha m k' j' ℓ hℓ
  rw [hq]
  exact abs_eleven_sub_interval (step2_seam_dist2_same_g_interval ha hj')

/-- Cross-fiber seam distance-2 difference bounds `[1, 10]` for `f_a` (`-2 ≤ j' ≤ 2`). -/
theorem step2_seam_dist2_cross_f_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {m k' j' ℓ : ℤ}
    (hj' : -2 ≤ j' ∧ j' ≤ 2)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 4 * m) :
    1 ≤ |2 * (m - 1) - 2 - (4 + (a : ℤ)) * (j' + ℓ)| % 11 ∧
      |2 * (m - 1) - 2 - (4 + (a : ℤ)) * (j' + ℓ)| % 11 ≤ 10 := by
  have hlin := seam_f_linear_rewrite ha m k' j' ℓ hℓ
  have hrew : 2 * (m - 1) - 2 - (4 + (a : ℤ)) * (j' + ℓ) =
      (2 * m * (-1 : ℤ) ^ (a + 1) - (4 + (a : ℤ)) * k') * 11 -
        (4 + (4 + (a : ℤ)) * j') := by
    have hsub : 2 * (m - 1) - 2 - (4 + (a : ℤ)) * (j' + ℓ) =
        (2 * (m - 1) - (4 + (a : ℤ)) * (j' + ℓ)) - 2 := by ring
    rw [hsub, hlin]; ring
  rw [hrew]
  exact abs_eleven_sub_interval (step2_seam_dist2_cross_f_interval ha hj')

/-- Cross-fiber seam distance-2 difference bounds `[1, 10]` for `g_a` (`-2 ≤ j' ≤ 2`). -/
theorem step2_seam_dist2_cross_g_diff_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {m k' j' ℓ : ℤ}
    (hj' : -2 ≤ j' ∧ j' ≤ 2)
    (hℓ : ℓ = 11 * k' + (-1 : ℤ) ^ a * 3 * m) :
    1 ≤ |(4 + (a : ℤ)) * (m - 2) - 2 * (j' + ℓ)| % 11 ∧
      |(4 + (a : ℤ)) * (m - 2) - 2 * (j' + ℓ)| % 11 ≤ 10 := by
  obtain ⟨q, hq⟩ := seam_g_linear_rewrite ha m k' j' ℓ hℓ
  have hrew : (4 + (a : ℤ)) * (m - 2) - 2 * (j' + ℓ) =
      q * 11 - 2 * (4 + (a : ℤ) + j') := by
    have hsub : (4 + (a : ℤ)) * (m - 2) - 2 * (j' + ℓ) =
        ((4 + (a : ℤ)) * (m - 1) - 2 * (j' + ℓ)) - (4 + (a : ℤ)) := by ring
    rw [hsub, hq]; ring
  rw [hrew]
  exact abs_eleven_sub_interval (step2_seam_dist2_cross_g_interval ha hj')

end Papers.arxiv_2411_18992
