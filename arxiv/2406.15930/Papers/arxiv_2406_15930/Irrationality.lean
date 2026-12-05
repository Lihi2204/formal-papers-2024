module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Irrationality of the
   Deformed Euler Numbers ${\rm e}_{s,t,u}$", arXiv:2406.15930,
   https://arxiv.org/abs/2406.15930. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2406_15930.EulerNumbers

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irrationality of Deformed Euler `(s, t)`-Numbers and Scaling Corollaries

This module formalizes Section 4 of Ronald Orozco López,
*Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$* (`arXiv:2406.15930`), under
standard Lean axioms.

## Main declarations

* `deformedEulerPartialSum`, `deformedEulerInvPartialSum`,
  `deformedEuler_sub_partialSum_bounds`, `abs_deformedEuler_sub_partialSum_lt`,
  `deformedEulerInv_sub_partialSum_bounds`, `abs_deformedEulerInv_sub_partialSum_bounds`,
  `abs_deformedEuler_sub_partialSum_bounds`: partial sums and sharp positive-parameter, alternating,
  negative-`s`, and all-sign remainder bounds for $\mathrm{e}_{s,t,u^{-1}}$ and
  $\mathrm{e}_{s,t,u^{-1}}^{-1}$.
* `irrational_deformedEuler_inv_int`, `irrational_deformedEulerInv_inv_int`, `theo_e_irra`,
  `theo_e_inv_irra`, `irrational_eulerST`, `irrational_eulerFib`, `irrational_eulerPell`,
  `irrational_eulerJacobsthal`, `irrational_eulerMersenne`, `irrational_eulerDeformed_inv_int`:
  irrationality of $\mathrm{e}_{s,t,u^{-1}}$ and $\mathrm{e}_{s,t,u^{-1}}^{-1}$ for all nonzero
  integer parameters $(s, t)$ with $s^2 + 4t \ge 0$ and all integers $u$ with $|u| \ge 1$, together
  with unweighted specializations at $u = 1$.
* `deformedEuler_scale`, `deformedEulerInv_scale`, `deformedEuler_scale_inv`,
  `deformedEulerInv_scale_inv`, `irrational_deformedEuler_scale_rat`,
  `irrational_deformedEulerInv_scale_rat`, `irrational_deformedEuler_scale_int`,
  `non_int_rat_scale_witness`: $(a \cdot s, a^2 \cdot t)$ scaling identities and rational/integer
  irrationality corollaries when $a \cdot u \in \mathbb{Z}$ with $|a \cdot u| \ge 1$.
* `counterexample_theo_e_irra_proof_step`, `counterexample_theo_e_inv_irra_proof_step`: explicit
  refutations of the non-integer rational denominator-divisibility step on $(s, t) = (1, 1)$ and
  $u = 3 / 2$.

## Source correspondence

* Partial-sum remainder bounds (`eqn_esti_e`, `s < 0` bounds, and alternating series remainder,
  Section 4): `deformedEulerPartialSum`, `deformedEulerInvPartialSum`,
  `deformedEuler_sub_partialSum_bounds`, `abs_deformedEuler_sub_partialSum_lt`,
  `deformedEulerInv_sub_partialSum_bounds`, `abs_deformedEulerInv_sub_partialSum_bounds`,
  `abs_deformedEuler_sub_partialSum_bounds`.
* Theorems 4 and 5 (`theo_e_irra`, `theo_e_inv_irra`, Section 4):
  `irrational_deformedEuler_inv_int`, `irrational_deformedEulerInv_inv_int`, `theo_e_irra`,
  `theo_e_inv_irra`, `irrational_eulerST`, `irrational_eulerFib`, `irrational_eulerPell`,
  `irrational_eulerJacobsthal`, `irrational_eulerMersenne`, `irrational_eulerDeformed_inv_int`.
* Scaling proposition and Corollary 1 (Section 4): `deformedEuler_scale`, `deformedEulerInv_scale`,
  `deformedEuler_scale_inv`, `deformedEulerInv_scale_inv`, `irrational_deformedEuler_scale_rat`,
  `irrational_deformedEulerInv_scale_rat`, `irrational_deformedEuler_scale_int`,
  `non_int_rat_scale_witness`.

## Formalization Notes

* In Theorems 4 and 5 (`theo_e_irra`, `theo_e_inv_irra`), the proofs validly establish
  irrationality for all integers $u$ with $|u| > 1$ (and in fact all $u \in \mathbb{Z}$ with
  $|u| \ge 1$, `irrational_deformedEuler_inv_int` and `irrational_deformedEulerInv_inv_int`),
  whereas for non-integer rationals $u = n / m$ ($\gcd(n, m) = 1$, $m \ge 2$) the claimed bound
  that $(n / m)^{\binom{q+1}{2}} \{q\}_{s,t}! (\mathrm{e}_{s,t,u^{-1}} - s_q) > 1$ when
  $m^{\binom{q+1}{2}} \nmid \cdots$ contradicts `eqn_esti_e` (`< q / \{q\}_{s,t} < 1`), while
  clearing the true denominator $n^{\binom{q}{2}} \{q\}_{s,t}!$ diverges to $+\infty$
  (`counterexample_theo_e_irra_proof_step`, `counterexample_theo_e_inv_irra_proof_step`).
  Consequently, Corollary 1 holds cleanly whenever $a, u \in \mathbb{Q}$ satisfy $a \ne 0$,
  $|a u| \ge 1$, and $a u \in \mathbb{Z}$ (`irrational_deformedEuler_scale_rat`, witnessed on
  non-integer $a = 4 / 3, u = 3 / 2$ in `non_int_rat_scale_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15930

open Filter Set
open scoped Topology

/-! ### Partial sums and summability at `u⁻¹` for integer `(s, t)` -/

section PartialSumsAndSummability

/-- `n`-th partial sum `∑ k ∈ range (n + 1), u ^ C(k, 2) / {k}_{s,t}!` of `deformedEuler s t u`. -/
noncomputable def deformedEulerPartialSum (s t u : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), deformedEulerTerm s t u k

/-- Definitional formula for `deformedEulerPartialSum`. -/
theorem deformedEulerPartialSum_def (s t u : ℝ) (n : ℕ) :
    deformedEulerPartialSum s t u n = ∑ k ∈ Finset.range (n + 1), deformedEulerTerm s t u k := rfl

@[simp, grind =]
theorem deformedEulerPartialSum_zero (s t u : ℝ) : deformedEulerPartialSum s t u 0 = 1 := by
  simp [deformedEulerPartialSum_def]

@[grind =]
theorem deformedEulerPartialSum_succ (s t u : ℝ) (n : ℕ) :
    deformedEulerPartialSum s t u (n + 1) =
      deformedEulerPartialSum s t u n + deformedEulerTerm s t u (n + 1) := by
  rw [deformedEulerPartialSum_def, deformedEulerPartialSum_def, Finset.sum_range_succ]

/-- `n`-th partial sum `∑ k ∈ range (n + 1), (-1) ^ k * (u ^ C(k, 2) / {k}_{s,t}!)` of
`deformedEulerInv s t u`. -/
noncomputable def deformedEulerInvPartialSum (s t u : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), deformedEulerInvTerm s t u k

/-- Definitional formula for `deformedEulerInvPartialSum`. -/
theorem deformedEulerInvPartialSum_def (s t u : ℝ) (n : ℕ) :
    deformedEulerInvPartialSum s t u n =
      ∑ k ∈ Finset.range (n + 1), deformedEulerInvTerm s t u k := rfl

@[simp, grind =]
theorem deformedEulerInvPartialSum_zero (s t u : ℝ) : deformedEulerInvPartialSum s t u 0 = 1 := by
  simp [deformedEulerInvPartialSum_def]

@[grind =]
theorem deformedEulerInvPartialSum_succ (s t u : ℝ) (n : ℕ) :
    deformedEulerInvPartialSum s t u (n + 1) =
      deformedEulerInvPartialSum s t u n + deformedEulerInvTerm s t u (n + 1) := by
  rw [deformedEulerInvPartialSum_def, deformedEulerInvPartialSum_def, Finset.sum_range_succ]

/-- Absolute summability of `deformedEulerTerm s t u⁻¹` and `deformedEulerInvTerm s t u⁻¹` for all
nonzero integer parameters `s, t : ℤ` with `0 ≤ s ^ 2 + 4 * t` and all real `u` with `1 ≤ |u|`. -/
theorem summable_abs_deformedEuler_inv_of_int {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ |u|) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm (s : ℝ) (t : ℝ) u⁻¹ n|) := by
  have hs_r : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have ht_r : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hu_inv : |u⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hu
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · have ht_neg : t ≤ -1 := by
      rcases lt_or_gt_of_ne ht with htn | htp
      · omega
      · nlinarith [sq_nonneg s]
    have hr1 : (1 : ℝ) ≤ Real.sqrt (-(t : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (1 : ℤ) ≤ -t))
    exact summable_abs_deformedEulerTerm_parabolic hs_r (by exact_mod_cast (by omega : t < 0))
      (by exact_mod_cast hΔ0.symm) (le_trans hu_inv hr1)
  · have hΔ_r : (0 : ℝ) < (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔpos
    have hmax_gt1 : (1 : ℝ) < max |phiST (s : ℝ) (t : ℝ)| |phiPrimeST (s : ℝ) (t : ℝ)| := by
      rw [← phiST_abs_eq_max (s : ℝ) (t : ℝ), phiST_def]
      have hsqrt_pos : 0 < Real.sqrt (|(s : ℝ)| ^ 2 + 4 * (t : ℝ)) :=
        Real.sqrt_pos.mpr (by rwa [sq_abs])
      rcases int_hyperbolic_cases hs ht hΔpos with ⟨_, hs3⟩ | ⟨_, hs2⟩ | ⟨ht1, hs1⟩
      · have hs_ge : (3 : ℝ) ≤ |(s : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hs3
        linarith
      · have hs_ge : (2 : ℝ) ≤ |(s : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hs2
        linarith
      · have hs_eq : |(s : ℝ)| = 1 := by rw [← Int.cast_abs, hs1]; norm_num
        have hsqrt_gt2 : (2 : ℝ) < Real.sqrt (|(s : ℝ)| ^ 2 + 4 * (t : ℝ)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), hs_eq]
          refine Real.sqrt_lt_sqrt (by norm_num) ?_
          have ht_ge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          linarith
        linarith
    exact summable_abs_deformedEulerTerm_of_lt_max hs_r ht_r hΔ_r (lt_of_le_of_lt hu_inv hmax_gt1)

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

end PartialSumsAndSummability

/-! ### Positive-parameter, alternating, and unified all-sign tail bounds -/

section TailBounds

/-- Positive-parameter remainder bound: for `s, t : ℤ` (`0 < s`, `t ≠ 0`, `0 < s ^ 2 + 4 * t`),
`u : ℝ` (`1 ≤ u`), and `n : ℕ` (`4 ≤ n`), the tail
`deformedEuler s t u⁻¹ - deformedEulerPartialSum s t u⁻¹ n` is positive and strictly bounded above
by `1 / (u ^ C(n + 1, 2) * {n}_{s,t}! * {n}_{s,t})`. -/
theorem deformedEuler_sub_partialSum_bounds {s t : ℤ} (hs : 0 < s) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 4 ≤ n) :
    0 < deformedEuler (s : ℝ) (t : ℝ) u⁻¹ - deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ n ∧
      deformedEuler (s : ℝ) (t : ℝ) u⁻¹ - deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ n <
        1 / (u ^ ((n + 1).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) n *
          genFib (s : ℝ) (t : ℝ) n) := by
  have hs_r : (0 : ℝ) < s := by exact_mod_cast hs
  have hΔ_r : (0 : ℝ) < (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔ
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hsum : Summable (deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹) :=
    (summable_abs_deformedEuler_inv_of_int hs.ne' ht hΔ.le (le_trans hu (le_abs_self u))).1.of_abs
  have htail : deformedEuler (s : ℝ) (t : ℝ) u⁻¹ -
        deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ n =
      ∑' k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1)) := by
    rw [deformedEuler_def, deformedEulerPartialSum_def, ← hsum.sum_add_tsum_nat_add (n + 1)]
    ring
  have hterm_pos : ∀ m : ℕ, 0 < deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m := fun m ↦ by
    rw [deformedEulerTerm_def]
    exact div_pos (pow_pos (inv_pos.mpr hu_pos) _)
      (genFibFactorial_pos_of_disc_nonneg hs_r hΔ_r.le m)
  have hg_n1_ge5 : (5 : ℝ) ≤ genFib (s : ℝ) (t : ℝ) (n + 1) := by
    have h5 := le_genFib_abs_of_five_le hs.ne' ht hΔ (n := n + 1) (by omega)
    rw [abs_of_pos hs] at h5
    have h5_r : ((n + 1 : ℕ) : ℝ) ≤ genFib (s : ℝ) (t : ℝ) (n + 1) := by
      rw [← intCast_genFib]; exact_mod_cast h5
    have hn5 : (5 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ n + 1)
    linarith
  set A : ℝ := 1 / (u ^ ((n + 1).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) (n + 1))
  set r : ℝ := (genFib (s : ℝ) (t : ℝ) (n + 1))⁻¹
  have hA_pos : 0 < A := div_pos one_pos (mul_pos (pow_pos hu_pos _)
    (genFibFactorial_pos_of_disc_nonneg hs_r hΔ_r.le (n + 1)))
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgt_n1 : ∀ m : ℕ, n + 1 < m → genFib (s : ℝ) (t : ℝ) (n + 1) < genFib (s : ℝ) (t : ℝ) m := by
    intro m hm
    have hlt := (strictMonoOn_genFib_abs hs.ne' ht hΔ).2
      (by simp; omega : n + 1 ∈ Set.Ici 2) (by simp; omega : m ∈ Set.Ici 2) hm
    rw [abs_of_pos hs] at hlt
    rw [← intCast_genFib, ← intCast_genFib]; exact_mod_cast hlt
  have hstep_eq : ∀ m : ℕ,
      deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (m + 1) =
        deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m *
          (u⁻¹ ^ m * (genFib (s : ℝ) (t : ℝ) (m + 1))⁻¹) := by
    intro m
    rw [deformedEulerTerm_def, deformedEulerTerm_def, choose_two_succ, pow_add,
      genFibFactorial_succ]
    ring
  have hle : ∀ k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1)) ≤ A * r ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, pow_zero, mul_one, deformedEulerTerm_def, inv_pow, A]
      rw [one_div, mul_inv, div_eq_mul_inv]
    | succ k ih =>
      rw [show k + 1 + (n + 1) = (k + (n + 1)) + 1 by omega, hstep_eq, pow_succ]
      have hu_le : u⁻¹ ^ (k + (n + 1)) ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hu_pos.le)
        (inv_le_one_of_one_le₀ hu)
      have hg_pos_k : 0 < genFib (s : ℝ) (t : ℝ) (k + (n + 1) + 1) :=
        genFib_pos_of_disc_nonneg hs_r hΔ_r.le (by omega)
      have hg_le : (genFib (s : ℝ) (t : ℝ) (k + (n + 1) + 1))⁻¹ ≤ r :=
        inv_anti₀ (by linarith) (hgt_n1 (k + (n + 1) + 1) (by omega)).le
      have hprod_le : u⁻¹ ^ (k + (n + 1)) * (genFib (s : ℝ) (t : ℝ) (k + (n + 1) + 1))⁻¹ ≤ r := by
        calc u⁻¹ ^ (k + (n + 1)) * (genFib (s : ℝ) (t : ℝ) (k + (n + 1) + 1))⁻¹
            ≤ 1 * r := mul_le_mul hu_le hg_le (inv_nonneg.mpr hg_pos_k.le) zero_le_one
          _ = r := one_mul r
      have hfac_nn : 0 ≤ u⁻¹ ^ (k + (n + 1)) * (genFib (s : ℝ) (t : ℝ) (k + (n + 1) + 1))⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr hg_pos_k.le)
      rw [← mul_assoc A (r ^ k) r]
      exact mul_le_mul ih hprod_le hfac_nn (mul_pos hA_pos (pow_pos hr_pos k)).le
  have hlt1 : deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (1 + (n + 1)) < A * r ^ 1 := by
    rw [show 1 + (n + 1) = (n + 1) + 1 by omega, hstep_eq, pow_one]
    have h0 : deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (n + 1) = A := by
      simp only [deformedEulerTerm_def, inv_pow, A]
      rw [one_div, mul_inv, div_eq_mul_inv]
    rw [h0]
    have hu_le : u⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hu_pos.le)
      (inv_le_one_of_one_le₀ hu)
    have hg_lt : (genFib (s : ℝ) (t : ℝ) (n + 2))⁻¹ < r :=
      inv_strictAnti₀ (by linarith) (hgt_n1 (n + 2) (by omega))
    have hprod_lt : u⁻¹ ^ (n + 1) * (genFib (s : ℝ) (t : ℝ) (n + 2))⁻¹ < r := by
      calc u⁻¹ ^ (n + 1) * (genFib (s : ℝ) (t : ℝ) (n + 2))⁻¹
          ≤ 1 * (genFib (s : ℝ) (t : ℝ) (n + 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hu_le
              (inv_nonneg.mpr (genFib_pos_of_disc_nonneg hs_r hΔ_r.le (by omega)).le)
        _ < r := by rwa [one_mul]
    exact mul_lt_mul_of_pos_left hprod_lt hA_pos
  have htail_sum : Summable (fun k : ℕ ↦ deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))) :=
    (summable_nat_add_iff (n + 1)).mpr hsum
  have hgeom_sum : Summable (fun k : ℕ ↦ A * r ^ k) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left A
  rw [htail]
  refine ⟨?_, ?_⟩
  · rw [htail_sum.tsum_eq_zero_add]
    exact add_pos_of_pos_of_nonneg (hterm_pos _) (tsum_nonneg fun k ↦ (hterm_pos _).le)
  · have htsum_lt :
        (∑' k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))) < ∑' k : ℕ, A * r ^ k := by
      rw [← htail_sum.sum_add_tsum_nat_add 2, ← hgeom_sum.sum_add_tsum_nat_add 2]
      have hsum2 : (∑ k ∈ Finset.range 2, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))) <
          ∑ k ∈ Finset.range 2, A * r ^ k := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have h0 := hle 0
        rw [zero_add, pow_zero] at h0
        linarith
      have hrest : (∑' k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + 2 + (n + 1))) ≤
          ∑' k : ℕ, A * r ^ (k + 2) :=
        ((summable_nat_add_iff 2).mpr htail_sum).tsum_le_tsum (fun k ↦ hle (k + 2))
          ((summable_nat_add_iff 2).mpr hgeom_sum)
      linarith
    have hgeom_eq : (∑' k : ℕ, A * r ^ k) =
        1 / (u ^ ((n + 1).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) n *
          (genFib (s : ℝ) (t : ℝ) (n + 1) - 1)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
      dsimp only [A, r]
      rw [genFibFactorial_succ]
      have hfn_ne : genFibFactorial (s : ℝ) (t : ℝ) n ≠ 0 :=
        (genFibFactorial_pos_of_disc_nonneg hs_r hΔ_r.le n).ne'
      have hgn1_ne : genFib (s : ℝ) (t : ℝ) (n + 1) ≠ 0 := by linarith
      have hsub_ne : genFib (s : ℝ) (t : ℝ) (n + 1) - 1 ≠ 0 := by linarith
      field_simp [(pow_pos hu_pos _).ne', hfn_ne, hgn1_ne, hsub_ne]
    have hgap_int := genFib_abs_add_one_lt_succ hs.ne' ht hΔ hn
    rw [abs_of_pos hs] at hgap_int
    have hgap_r : genFib (s : ℝ) (t : ℝ) n < genFib (s : ℝ) (t : ℝ) (n + 1) - 1 := by
      have : genFib (s : ℝ) (t : ℝ) n + 1 < genFib (s : ℝ) (t : ℝ) (n + 1) := by
        rw [← intCast_genFib, ← intCast_genFib]; exact_mod_cast hgap_int
      linarith
    have hgn_pos : 0 < genFib (s : ℝ) (t : ℝ) n :=
      genFib_pos_of_disc_nonneg hs_r hΔ_r.le (by omega)
    have hfac_pos : 0 < u ^ ((n + 1).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) n :=
      mul_pos (pow_pos hu_pos _) (genFibFactorial_pos_of_disc_nonneg hs_r hΔ_r.le n)
    have hdiv_lt : 1 / (u ^ ((n + 1).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) n *
          (genFib (s : ℝ) (t : ℝ) (n + 1) - 1)) <
        1 / (u ^ ((n + 1).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) n *
          genFib (s : ℝ) (t : ℝ) n) :=
      one_div_lt_one_div_of_lt (mul_pos hfac_pos hgn_pos) (mul_lt_mul_of_pos_left hgap_r hfac_pos)
    linarith

private lemma le_genFib_abs_parabolic_int {s t : ℤ} (ht : t ≠ 0) (hΔ0 : s ^ 2 + 4 * t = 0)
    (m : ℕ) : (m : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) m := by
  cases m with
  | zero => simp
  | succ k =>
    have ht_neg : t ≤ -1 := by
      rcases lt_or_gt_of_ne ht with htn | htp
      · omega
      · nlinarith [sq_nonneg s]
    have hs2 : 2 ≤ |s| := by
      have : |s| ^ 2 = -4 * t := by rw [sq_abs]; omega
      nlinarith [abs_nonneg s]
    have hΔ_r : |(s : ℝ)| ^ 2 + 4 * (t : ℝ) = 0 := by rw [sq_abs]; exact_mod_cast hΔ0
    have hs_div : (1 : ℝ) ≤ |(s : ℝ)| / 2 := by
      have : (2 : ℝ) ≤ |(s : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hs2
      linarith
    rw [genFib_parabolic_succ hΔ_r k]
    have hp : (1 : ℝ) ≤ (|(s : ℝ)| / 2) ^ k := one_le_pow₀ hs_div
    push_cast
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]

private lemma two_le_genFib_abs_of_disc_nonneg {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {m : ℕ} (hm : 3 ≤ m) :
    (2 : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) m := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · have hpar := le_genFib_abs_parabolic_int ht hΔ0.symm m
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · have h2 := two_le_genFib_abs_of_three_le hs ht hΔpos hm
    rw [← intCast_genFib_abs]; exact_mod_cast h2

private lemma sum_range_two_mul_eq {g : ℕ → ℝ} (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), g k = ∑ j ∈ Finset.range M, (g (2 * j) + g (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- **Alternating-series remainder bound for $\mathrm{e}_{s,t,u^{-1}}^{-1}$:** for `s, t : ℤ`
(`0 < s`, `t ≠ 0`, `0 ≤ s ^ 2 + 4 * t`), `u : ℝ` (`1 ≤ u`), and `n : ℕ` (`1 ≤ n`),
`0 < deformedEulerInv s t u⁻¹ - deformedEulerInvPartialSum s t u⁻¹ (2 * n - 1)` and it is strictly
bounded above by `1 / (u ^ C(2 * n, 2) * {2 * n}_{s,t}!)` (and hence by
`1 / (u ^ C(n, 2) * {2 * n}_{s,t}!)`). -/
theorem deformedEulerInv_sub_partialSum_bounds {s t : ℤ} (hs : 0 < s) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    0 < deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1) ∧
      deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1) <
        1 / (u ^ ((2 * n).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) (2 * n)) ∧
      deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1) <
        1 / (u ^ (n.choose 2) * genFibFactorial (s : ℝ) (t : ℝ) (2 * n)) := by
  have hs_r : (0 : ℝ) < s := by exact_mod_cast hs
  have hΔ_r : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔ
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hsum : Summable (deformedEulerInvTerm (s : ℝ) (t : ℝ) u⁻¹) :=
    (summable_abs_deformedEuler_inv_of_int hs.ne' ht hΔ (le_trans hu (le_abs_self u))).2.of_abs
  have h2n : 2 * n - 1 + 1 = 2 * n := by omega
  have htail : deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
        deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1) =
      ∑' k : ℕ, deformedEulerInvTerm (s : ℝ) (t : ℝ) u⁻¹ (k + 2 * n) := by
    rw [deformedEulerInv_def, deformedEulerInvPartialSum_def, h2n,
      ← hsum.sum_add_tsum_nat_add (2 * n)]
    ring
  set b : ℕ → ℝ := fun m ↦ deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m
  have hb_pos : ∀ m : ℕ, 0 < b m := fun m ↦ by
    dsimp only [b]; rw [deformedEulerTerm_def]
    exact div_pos (pow_pos (inv_pos.mpr hu_pos) _) (genFibFactorial_pos_of_disc_nonneg hs_r hΔ_r m)
  have hb_strict : ∀ m : ℕ, 2 ≤ m → b (m + 1) < b m := fun m hm ↦ by
    have hstep : b (m + 1) = b m * (u⁻¹ ^ m * (genFib (s : ℝ) (t : ℝ) (m + 1))⁻¹) := by
      dsimp only [b]; rw [deformedEulerTerm_def, deformedEulerTerm_def, choose_two_succ, pow_add,
        genFibFactorial_succ]; ring
    have hg2 : (2 : ℝ) ≤ genFib (s : ℝ) (t : ℝ) (m + 1) := by
      have h := two_le_genFib_abs_of_disc_nonneg hs.ne' ht hΔ (m := m + 1) (by omega)
      rwa [abs_of_pos hs_r] at h
    have hu_le : u⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hu_pos.le) (inv_le_one_of_one_le₀ hu)
    have hg_lt : (genFib (s : ℝ) (t : ℝ) (m + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hprod_lt : u⁻¹ ^ m * (genFib (s : ℝ) (t : ℝ) (m + 1))⁻¹ < 1 := by
      calc u⁻¹ ^ m * (genFib (s : ℝ) (t : ℝ) (m + 1))⁻¹
          ≤ 1 * (genFib (s : ℝ) (t : ℝ) (m + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hu_le (by positivity)
        _ < 1 := by rwa [one_mul]
    rw [hstep]; exact mul_lt_of_lt_one_right (hb_pos m) hprod_lt
  set g : ℕ → ℝ := fun k ↦ deformedEulerInvTerm (s : ℝ) (t : ℝ) u⁻¹ (k + 2 * n)
  have hg_eq : ∀ k : ℕ, g k = (-1 : ℝ) ^ k * b (k + 2 * n) := fun k ↦ by
    dsimp only [g, b]
    rw [deformedEulerInvTerm_eq_neg_one_pow_mul, pow_add, Even.neg_one_pow (even_two_mul n),
      mul_one]
  have hg_sum : Summable g := (summable_nat_add_iff (2 * n)).mpr hsum
  have htend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, g k) atTop (𝓝 (∑' k : ℕ, g k)) :=
    hg_sum.hasSum.tendsto_sum_nat
  have hpair_pos : ∀ j : ℕ, 0 < g (2 * j) + g (2 * j + 1) := fun j ↦ by
    rw [hg_eq, hg_eq, Even.neg_one_pow (even_two_mul j), pow_succ,
      Even.neg_one_pow (even_two_mul j), one_mul, mul_neg_one, neg_one_mul,
      show 2 * j + 1 + 2 * n = (2 * j + 2 * n) + 1 by omega]
    linarith [hb_strict (2 * j + 2 * n) (by omega)]
  have hpair_neg : ∀ j : ℕ, g (2 * j + 1) + g (2 * j + 2) < 0 := fun j ↦ by
    rw [hg_eq, hg_eq, pow_succ, Even.neg_one_pow (even_two_mul j), one_mul, neg_one_mul,
      show 2 * j + 2 = 2 * (j + 1) by omega, Even.neg_one_pow (even_two_mul (j + 1)), one_mul,
      show 2 * (j + 1) + 2 * n = (2 * j + 1 + 2 * n) + 1 by omega]
    linarith [hb_strict (2 * j + 1 + 2 * n) (by omega)]
  have h2M_tend : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ by omega : ∀ M : ℕ, M ≤ 2 * M) tendsto_id
  have h2M1_tend : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ by omega : ∀ M : ℕ, M ≤ 2 * M + 1) tendsto_id
  have hlo : g 0 + g 1 ≤ ∑' k : ℕ, g k := by
    refine ge_of_tendsto (htend.comp h2M_tend) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    dsimp only [Function.comp_def]
    rw [sum_range_two_mul_eq]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : M ≠ 0)
    rw [Finset.sum_range_succ']
    have hrest_nn : 0 ≤ ∑ x ∈ Finset.range m, (g (2 * (x + 1)) + g (2 * (x + 1) + 1)) :=
      Finset.sum_nonneg fun x _ ↦ (hpair_pos (x + 1)).le
    linarith
  have hhi : ∑' k : ℕ, g k ≤ g 0 + (g 1 + g 2) := by
    refine le_of_tendsto (htend.comp h2M1_tend) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    dsimp only [Function.comp_def]
    have hodd : ∑ k ∈ Finset.range (2 * M + 1), g k =
        g 0 + ∑ j ∈ Finset.range M, (g (2 * j + 1) + g (2 * j + 2)) := by
      rw [Finset.sum_range_succ', sum_range_two_mul_eq (g := fun k ↦ g (k + 1)), add_comm]
    rw [hodd]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : M ≠ 0)
    rw [Finset.sum_range_succ']
    have hrest_np : ∑ x ∈ Finset.range m, (g (2 * (x + 1) + 1) + g (2 * (x + 1) + 2)) ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦ (hpair_neg (x + 1)).le
    linarith
  have hg0_eq : g 0 = 1 / (u ^ ((2 * n).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) (2 * n)) := by
    rw [hg_eq, pow_zero, one_mul, zero_add]; dsimp only [b]
    rw [deformedEulerTerm_def, inv_pow]
    field_simp [(pow_pos hu_pos _).ne',
      (genFibFactorial_pos_of_disc_nonneg hs_r hΔ_r (2 * n)).ne']
  have hlt_2n : ∑' k : ℕ, g k <
      1 / (u ^ ((2 * n).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) (2 * n)) := by
    linarith [hhi, hpair_neg 0, hg0_eq]
  have hpow_le : u ^ (n.choose 2) ≤ u ^ ((2 * n).choose 2) :=
    pow_le_pow_right₀ hu (Nat.choose_le_choose 2 (by omega))
  have hf_pos : 0 < genFibFactorial (s : ℝ) (t : ℝ) (2 * n) :=
    genFibFactorial_pos_of_disc_nonneg hs_r hΔ_r (2 * n)
  have hbound_weak :
      1 / (u ^ ((2 * n).choose 2) * genFibFactorial (s : ℝ) (t : ℝ) (2 * n)) ≤
        1 / (u ^ (n.choose 2) * genFibFactorial (s : ℝ) (t : ℝ) (2 * n)) :=
    one_div_le_one_div_of_le (mul_pos (pow_pos hu_pos _) hf_pos)
      (mul_le_mul_of_nonneg_right hpow_le hf_pos.le)
  rw [htail]
  exact ⟨lt_of_lt_of_le (hpair_pos 0) hlo, hlt_2n, lt_of_lt_of_le hlt_2n hbound_weak⟩

private lemma three_le_genFib_abs_of_four_le {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {m : ℕ} (hm : 4 ≤ m) :
    (3 : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) m := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · have hpar := le_genFib_abs_parabolic_int ht hΔ0.symm m
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · have h3_2 := two_le_genFib_abs_of_three_le hs ht hΔpos (n := 3) (by omega)
    have hlt := (strictMonoOn_genFib_abs hs ht hΔpos).2
      (by simp : (3 : ℕ) ∈ Set.Ici 2) (by simp; omega : m ∈ Set.Ici 2) (by omega)
    have hge3 : 3 ≤ genFib |s| t m := by omega
    rw [← intCast_genFib_abs]; exact_mod_cast hge3

private lemma abs_pm_term_eq {s t : ℤ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (u : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ k : ℕ, |ε k| = 1) (m : ℕ) :
    |ε m * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m| =
      1 / (|u| ^ (m.choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) m) := by
  have hΔ_r : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔ
  rw [abs_mul, hε, one_mul, abs_deformedEulerTerm_of_disc_nonneg hΔ_r, abs_inv, inv_pow,
    div_eq_mul_inv, ← mul_inv, mul_comm, one_div]

private lemma abs_pm_term_step_le {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ |u|) {ε : ℕ → ℝ} (hε : ∀ k : ℕ, |ε k| = 1)
    {m : ℕ} (hm : 3 ≤ m) :
    |ε (m + 1) * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (m + 1)| ≤
      |ε m * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m| * (1 / 3) := by
  have hu_pos : 0 < |u| := lt_of_lt_of_le zero_lt_one hu
  have hstep : |ε (m + 1) * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (m + 1)| =
      |ε m * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m| *
        (|u|⁻¹ ^ m * (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹) := by
    rw [abs_pm_term_eq hΔ u hε, abs_pm_term_eq hΔ u hε, choose_two_succ, pow_add,
      genFibFactorial_succ, inv_pow, one_div, one_div, mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  have hu_le : |u|⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hu_pos.le) (inv_le_one_of_one_le₀ hu)
  have hg3 : (3 : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) (m + 1) :=
    three_le_genFib_abs_of_four_le hs ht hΔ (by omega)
  have hg_le : (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹ ≤ 1 / 3 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hg3
  have hprod_le : |u|⁻¹ ^ m * (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹ ≤ 1 / 3 := by
    calc |u|⁻¹ ^ m * (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹
        ≤ 1 * (1 / 3) := mul_le_mul hu_le hg_le (by positivity) zero_le_one
      _ = 1 / 3 := one_mul _
  rw [hstep]
  exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)

private lemma abs_tsum_geom_tail_bounds {f : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hsum_abs : Summable (fun k : ℕ ↦ |f k|)) (h0 : |f 0| = B)
    (hle : ∀ k : ℕ, |f (k + 1)| ≤ B * (1 / 3 : ℝ) ^ (k + 1)) :
    (1 / 2) * B ≤ |∑' k : ℕ, f k| ∧ |∑' k : ℕ, f k| < 2 * B := by
  have hsum : Summable f := hsum_abs.of_abs
  have hsub_abs_sum : Summable (fun k : ℕ ↦ |f (k + 1)|) :=
    (summable_nat_add_iff 1).mpr hsum_abs
  have hgeom_sub : Summable (fun k : ℕ ↦ B * (1 / 3 : ℝ) ^ (k + 1)) :=
    ((summable_nat_add_iff 1).mpr
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B))
  have hsub_le : |∑' k : ℕ, f (k + 1)| ≤ (1 / 2) * B := by
    have hnorm_le : |∑' k : ℕ, f (k + 1)| ≤ ∑' k : ℕ, |f (k + 1)| := by
      change ‖∑' k : ℕ, f (k + 1)‖ ≤ ∑' k : ℕ, ‖f (k + 1)‖
      exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsub_abs_sum)
    have htsum_le : (∑' k : ℕ, |f (k + 1)|) ≤ ∑' k : ℕ, B * (1 / 3 : ℝ) ^ (k + 1) :=
      hsub_abs_sum.tsum_le_tsum hle hgeom_sub
    have hgeom_val : (∑' k : ℕ, B * (1 / 3 : ℝ) ^ (k + 1)) = (1 / 2) * B := by
      have heq : (fun k : ℕ ↦ B * (1 / 3 : ℝ) ^ (k + 1)) =
          fun k : ℕ ↦ (B * (1 / 3)) * (1 / 3 : ℝ) ^ k := by ext k; rw [pow_succ]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    exact le_trans hnorm_le (hgeom_val ▸ htsum_le)
  rw [hsum.tsum_eq_zero_add]
  constructor
  · have htri : |f 0| - |∑' k : ℕ, f (k + 1)| ≤ |f 0 + ∑' k : ℕ, f (k + 1)| := by
      have h := abs_sub_abs_le_abs_sub (f 0) (-(∑' k : ℕ, f (k + 1)))
      simpa [sub_neg_eq_add] using h
    linarith
  · have htri : |f 0 + ∑' k : ℕ, f (k + 1)| ≤ |f 0| + |∑' k : ℕ, f (k + 1)| :=
      abs_add_le (f 0) (∑' k : ℕ, f (k + 1))
    linarith

private lemma abs_tsum_tail_pm_bounds {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ |u|) (ε : ℕ → ℝ) (hε : ∀ k : ℕ, |ε k| = 1)
    {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun m : ℕ ↦ |ε m * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m|) ∧
      (1 / 2) * (1 / (|u| ^ ((N + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1))) ≤
        |∑' k : ℕ, ε (k + (N + 1)) * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (N + 1))| ∧
      |∑' k : ℕ, ε (k + (N + 1)) * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (N + 1))| <
        2 * (1 / (|u| ^ ((N + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1))) := by
  have hΔ_abs : (0 : ℝ) ≤ |(s : ℝ)| ^ 2 + 4 * (t : ℝ) := by rw [sq_abs]; exact_mod_cast hΔ
  have hs_abs_pos : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (by exact_mod_cast hs)
  have hu_pos : 0 < |u| := lt_of_lt_of_le zero_lt_one hu
  have hsum_abs : Summable (fun m : ℕ ↦ |ε m * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ m|) := by
    refine (summable_abs_deformedEuler_inv_of_int hs ht hΔ hu).1.congr fun m ↦ ?_
    rw [abs_mul, hε, one_mul]
  let B : ℝ := 1 / (|u| ^ ((N + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1))
  have hB_pos : 0 < B := div_pos one_pos (mul_pos (pow_pos hu_pos _)
    (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs (N + 1)))
  have hle_geom : ∀ k : ℕ,
      |ε (k + (N + 1)) * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (N + 1))| ≤
        B * (1 / 3 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_zero, mul_one, abs_pm_term_eq hΔ u hε (N + 1)]
    | succ k ih =>
      rw [show k + 1 + (N + 1) = (k + (N + 1)) + 1 by omega, pow_succ,
        ← mul_assoc B ((1 / 3 : ℝ) ^ k) (1 / 3)]
      exact le_trans (abs_pm_term_step_le hs ht hΔ hu hε (by omega))
        (mul_le_mul_of_nonneg_right ih (by norm_num))
  have htail := abs_tsum_geom_tail_bounds
    (f := fun k : ℕ ↦ ε (k + (N + 1)) * deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (N + 1)))
    hB_pos ((summable_nat_add_iff (N + 1)).mpr hsum_abs)
    (by rw [zero_add]; exact abs_pm_term_eq hΔ u hε (N + 1))
    (fun k ↦ by simpa only [add_assoc, add_comm 1 (N + 1)] using hle_geom (k + 1))
  exact ⟨hsum_abs, htail.1, htail.2⟩

/-- **Unified all-sign, `0 ≤ s ^ 2 + 4 * t`, `1 ≤ |u|` remainder bounds:** for all nonzero integer
parameters `s, t : ℤ` with `0 ≤ s ^ 2 + 4 * t`, all real `u` with `1 ≤ |u|`, and all `N ≥ 2`, both
`|deformedEuler s t u⁻¹ - deformedEulerPartialSum s t u⁻¹ N|` and
`|deformedEulerInv s t u⁻¹ - deformedEulerInvPartialSum s t u⁻¹ N|` lie strictly inside
`(0, 2 / (|u| ^ C(N + 1, 2) * {N + 1}_{|s|, t}!))` and are bounded below by
`(1 / 2) / (|u| ^ C(N + 1, 2) * {N + 1}_{|s|, t}!)`. -/
theorem abs_deformedEuler_sub_partialSum_bounds {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ |u|) {N : ℕ} (hN : 2 ≤ N) :
    let B : ℝ := 1 / (|u| ^ ((N + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1))
    0 < |deformedEuler (s : ℝ) (t : ℝ) u⁻¹ - deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ N| ∧
      (1 / 2) * B ≤
        |deformedEuler (s : ℝ) (t : ℝ) u⁻¹ - deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ N| ∧
      |deformedEuler (s : ℝ) (t : ℝ) u⁻¹ - deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ N| <
        2 / (|u| ^ ((N + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1)) ∧
      0 < |deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
            deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ N| ∧
      (1 / 2) * B ≤
        |deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ N| ∧
      |deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ N| <
        2 / (|u| ^ ((N + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1)) := by
  intro B
  have hΔ_abs : (0 : ℝ) ≤ |(s : ℝ)| ^ 2 + 4 * (t : ℝ) := by
    rw [sq_abs]; exact_mod_cast hΔ
  have hB_pos : 0 < B := div_pos one_pos (mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one hu) _)
    (genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr (by exact_mod_cast hs)) hΔ_abs (N + 1)))
  have h1 := abs_tsum_tail_pm_bounds hs ht hΔ hu (fun _ ↦ 1) (by simp) hN
  have h2 := abs_tsum_tail_pm_bounds hs ht hΔ hu (fun m ↦ (-1 : ℝ) ^ m) (by simp) hN
  simp only [one_mul, ← deformedEulerInvTerm_eq_neg_one_pow_mul] at h1 h2
  have htail1 : deformedEuler (s : ℝ) (t : ℝ) u⁻¹ -
        deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ N =
      ∑' k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (N + 1)) := by
    rw [deformedEuler_def, deformedEulerPartialSum_def, ← h1.1.of_abs.sum_add_tsum_nat_add (N + 1)]
    ring
  have htail2 : deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
        deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ N =
      ∑' k : ℕ, deformedEulerInvTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (N + 1)) := by
    rw [deformedEulerInv_def, deformedEulerInvPartialSum_def,
      ← h2.1.of_abs.sum_add_tsum_nat_add (N + 1)]
    ring
  rw [htail1, htail2]
  have h2B : 2 * B = 2 / (|u| ^ ((N + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1)) :=
    by dsimp only [B]; ring
  exact ⟨by linarith [h1.2.1], h1.2.1, h2B ▸ h1.2.2, by linarith [h2.2.1], h2.2.1, h2B ▸ h2.2.2⟩

/-- All-sign hyperbolic remainder bound for `deformedEuler`: for `s, t : ℤ` (`s ≠ 0`, `t ≠ 0`,
`0 < s ^ 2 + 4 * t`), `u : ℝ` (`1 ≤ u`), and `n : ℕ` (`4 ≤ n`),
`0 < |deformedEuler s t u⁻¹ - deformedEulerPartialSum s t u⁻¹ n|` and it is strictly bounded above
by `1 / (u ^ C(n + 1, 2) * {n}_{|s|,t}! * {n}_{|s|,t})`. -/
theorem abs_deformedEuler_sub_partialSum_lt {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 4 ≤ n) :
    0 < |deformedEuler (s : ℝ) (t : ℝ) u⁻¹ - deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ n| ∧
      |deformedEuler (s : ℝ) (t : ℝ) u⁻¹ - deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ n| <
        1 / (u ^ ((n + 1).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) n *
          genFib |(s : ℝ)| (t : ℝ) n) := by
  have hu_abs : 1 ≤ |u| := le_trans hu (le_abs_self u)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hlo := (abs_deformedEuler_sub_partialSum_bounds hs ht hΔ.le hu_abs (by omega : 2 ≤ n)).1
  have hΔ_r : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔ.le
  have hΔ_abs : 0 < |s| ^ 2 + 4 * t := by rwa [sq_abs]
  have hsum_abs := (summable_abs_deformedEuler_inv_of_int hs ht hΔ.le hu_abs).1
  have hsum := hsum_abs.of_abs
  have hsum_pos := (summable_abs_deformedEuler_inv_of_int (abs_pos.mpr hs).ne' ht hΔ_abs.le
    hu_abs).1.of_abs
  have htail : deformedEuler (s : ℝ) (t : ℝ) u⁻¹ -
        deformedEulerPartialSum (s : ℝ) (t : ℝ) u⁻¹ n =
      ∑' k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1)) := by
    rw [deformedEuler_def, deformedEulerPartialSum_def, ← hsum.sum_add_tsum_nat_add (n + 1)]
    ring
  have htail_pos : deformedEuler |(s : ℝ)| (t : ℝ) u⁻¹ -
        deformedEulerPartialSum |(s : ℝ)| (t : ℝ) u⁻¹ n =
      ∑' k : ℕ, deformedEulerTerm |(s : ℝ)| (t : ℝ) u⁻¹ (k + (n + 1)) := by
    have hsum_pos' : Summable (deformedEulerTerm |(s : ℝ)| (t : ℝ) u⁻¹) := by
      simpa only [Int.cast_abs] using hsum_pos
    rw [deformedEuler_def, deformedEulerPartialSum_def, ← hsum_pos'.sum_add_tsum_nat_add (n + 1)]
    ring
  have hnorm_le : |∑' k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))| ≤
      ∑' k : ℕ, |deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))| := by
    change ‖∑' k : ℕ, deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))‖ ≤
        ∑' k : ℕ, ‖deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))‖
    exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using
      (summable_nat_add_iff (n + 1)).mpr hsum_abs)
  have habs_eq : (∑' k : ℕ, |deformedEulerTerm (s : ℝ) (t : ℝ) u⁻¹ (k + (n + 1))|) =
      ∑' k : ℕ, deformedEulerTerm |(s : ℝ)| (t : ℝ) u⁻¹ (k + (n + 1)) := by
    refine tsum_congr fun k ↦ ?_
    rw [abs_deformedEulerTerm_of_disc_nonneg hΔ_r, abs_of_pos (inv_pos.mpr hu_pos),
      deformedEulerTerm_def]
  have hb := (deformedEuler_sub_partialSum_bounds (s := |s|) (t := t) (abs_pos.mpr hs) ht hΔ_abs
    hu hn).2
  simp only [Int.cast_abs] at hb
  refine ⟨hlo, ?_⟩
  rw [htail]
  exact lt_of_le_of_lt (habs_eq ▸ hnorm_le) (htail_pos ▸ hb)

/-- All-sign alternating remainder bound for `deformedEulerInv`: for `s, t : ℤ` (`s ≠ 0`, `t ≠ 0`,
`0 ≤ s ^ 2 + 4 * t`), `u : ℝ` (`1 ≤ u`), and `n : ℕ` (`1 ≤ n`),
`0 < |deformedEulerInv s t u⁻¹ - deformedEulerInvPartialSum s t u⁻¹ (2 * n - 1)|` and it is
strictly bounded above by `1 / (u ^ C(2 * n, 2) * {2 * n}_{|s|,t}!)` and hence by
`1 / (u ^ C(n, 2) * {2 * n}_{|s|,t}!)`. -/
theorem abs_deformedEulerInv_sub_partialSum_bounds {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    0 < |deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1)| ∧
      |deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1)| <
        1 / (u ^ ((2 * n).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (2 * n)) ∧
      |deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1)| <
        1 / (u ^ (n.choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (2 * n)) := by
  rcases lt_or_gt_of_ne hs with hsn | hsp
  · have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hu_abs : 1 ≤ |u| := le_trans hu (le_abs_self u)
    have hs_abs_pos : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (by exact_mod_cast hs)
    have hΔ_r : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 4 * (t : ℝ) := by exact_mod_cast hΔ
    have hΔ_abs : (0 : ℝ) ≤ |(s : ℝ)| ^ 2 + 4 * (t : ℝ) := by rwa [sq_abs]
    have hs_eq : (s : ℝ) = -|(s : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast hsn : (s : ℝ) < 0), neg_neg]
    have hsum_abs := (summable_abs_deformedEuler_inv_of_int hs ht hΔ hu_abs).2
    have hsum := hsum_abs.of_abs
    have h2n : 2 * n - 1 + 1 = 2 * n := by omega
    set b : ℕ → ℝ := fun m ↦ deformedEulerTerm |(s : ℝ)| (t : ℝ) u⁻¹ m
    set g : ℕ → ℝ := fun k ↦ deformedEulerInvTerm (s : ℝ) (t : ℝ) u⁻¹ (k + 2 * n)
    have hb_pos : ∀ m : ℕ, 0 < b m := fun m ↦ by
      dsimp only [b]; rw [deformedEulerTerm_def]
      exact div_pos (pow_pos (inv_pos.mpr hu_pos) _)
        (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs m)
    have hterm_sign : ∀ m : ℕ,
        deformedEulerInvTerm (s : ℝ) (t : ℝ) u⁻¹ m = (-1 : ℝ) ^ ((m + 1).choose 2) * b m := by
      intro m
      dsimp only [b]
      have hfac_ne : genFibFactorial |(s : ℝ)| (t : ℝ) m ≠ 0 :=
        (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs m).ne'
      have hsign_sq : (-1 : ℝ) ^ (m.choose 2) * (-1 : ℝ) ^ (m.choose 2) = 1 := by
        rw [← pow_add, ← two_mul]; simp
      have hdiv_neg :
          u⁻¹ ^ m.choose 2 / ((-1 : ℝ) ^ m.choose 2 * genFibFactorial |(s : ℝ)| (t : ℝ) m) =
            (-1 : ℝ) ^ m.choose 2 * (u⁻¹ ^ m.choose 2 / genFibFactorial |(s : ℝ)| (t : ℝ) m) := by
        field_simp [hfac_ne, pow_ne_zero (m.choose 2) (by norm_num : (-1 : ℝ) ≠ 0)]
        nlinarith [hsign_sq]
      rw [deformedEulerInvTerm_eq_neg_one_pow_mul, deformedEulerTerm_def, deformedEulerTerm_def,
        hs_eq, genFibFactorial_neg_left, abs_neg, abs_abs, hdiv_neg, choose_two_succ,
        pow_add ((-1 : ℝ))]
      ring
    have habs_g : ∀ k : ℕ, |g k| = b (k + 2 * n) := fun k ↦ by
      dsimp only [g]; rw [hterm_sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (hb_pos _)]
    have hb_step : ∀ m : ℕ,
        b (m + 1) = b m * (u⁻¹ ^ m * (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹) := fun m ↦ by
      dsimp only [b]
      rw [deformedEulerTerm_def, deformedEulerTerm_def, choose_two_succ, pow_add,
        genFibFactorial_succ]
      ring
    have hb_div3 : ∀ m : ℕ, 3 ≤ m → b (m + 1) ≤ (1 / 3) * b m := fun m hm ↦ by
      rw [hb_step]
      have hu_le : u⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hu_pos.le) (inv_le_one_of_one_le₀ hu)
      have hg3 : (3 : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) (m + 1) :=
        three_le_genFib_abs_of_four_le hs ht hΔ (by omega)
      have hg_le : (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hg3
      have hprod : u⁻¹ ^ m * (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹ ≤ 1 / 3 := by
        calc u⁻¹ ^ m * (genFib |(s : ℝ)| (t : ℝ) (m + 1))⁻¹
            ≤ 1 * (1 / 3) := mul_le_mul hu_le hg_le (by positivity) zero_le_one
          _ = 1 / 3 := one_mul _
      nlinarith [hb_pos m]
    have hb_div2 : b (2 * n + 1) ≤ (1 / 2) * b (2 * n) := by
      rw [hb_step]
      have hu_le : u⁻¹ ^ (2 * n) ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr hu_pos.le) (inv_le_one_of_one_le₀ hu)
      have hg2 : (2 : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) (2 * n + 1) :=
        two_le_genFib_abs_of_disc_nonneg hs ht hΔ (by omega)
      have hg_le : (genFib |(s : ℝ)| (t : ℝ) (2 * n + 1))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hg2
      have hprod : u⁻¹ ^ (2 * n) * (genFib |(s : ℝ)| (t : ℝ) (2 * n + 1))⁻¹ ≤ 1 / 2 := by
        calc u⁻¹ ^ (2 * n) * (genFib |(s : ℝ)| (t : ℝ) (2 * n + 1))⁻¹
            ≤ 1 * (1 / 2) := mul_le_mul hu_le hg_le (by positivity) zero_le_one
          _ = 1 / 2 := one_mul _
      nlinarith [hb_pos (2 * n)]
    have hb_geom : ∀ k : ℕ, b (k + 3 + 2 * n) ≤ b (2 * n + 3) * (1 / 3 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp [add_comm]
      | succ k ih =>
        have hidx : k + 1 + 3 + 2 * n = (k + 3 + 2 * n) + 1 := by omega
        rw [hidx, pow_succ]
        have hstep := hb_div3 (k + 3 + 2 * n) (by omega)
        linarith
    have hg_sum : Summable g := (summable_nat_add_iff (2 * n)).mpr hsum
    have hg3_abs_sum : Summable (fun k : ℕ ↦ |g (k + 3)|) := by
      simpa only [g, add_assoc] using (summable_nat_add_iff (3 + 2 * n)).mpr hsum_abs
    have hrem3_le : |∑' k : ℕ, g (k + 3)| ≤ (1 / 2) * b (2 * n + 2) := by
      have hnorm : |∑' k : ℕ, g (k + 3)| ≤ ∑' k : ℕ, |g (k + 3)| := by
        change ‖∑' k : ℕ, g (k + 3)‖ ≤ ∑' k : ℕ, ‖g (k + 3)‖
        exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hg3_abs_sum)
      have hgeom_sum : Summable (fun k : ℕ ↦ b (2 * n + 3) * (1 / 3 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have htsum_le : (∑' k : ℕ, |g (k + 3)|) ≤ ∑' k : ℕ, b (2 * n + 3) * (1 / 3 : ℝ) ^ k :=
        hg3_abs_sum.tsum_le_tsum (fun k ↦ by rw [habs_g]; exact hb_geom k) hgeom_sum
      have hgeom_val : (∑' k : ℕ, b (2 * n + 3) * (1 / 3 : ℝ) ^ k) = (3 / 2) * b (2 * n + 3) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      have h32 := hb_div3 (2 * n + 2) (by omega)
      linarith
    have htail : deformedEulerInv (s : ℝ) (t : ℝ) u⁻¹ -
          deformedEulerInvPartialSum (s : ℝ) (t : ℝ) u⁻¹ (2 * n - 1) =
        ∑' k : ℕ, g k := by
      rw [deformedEulerInv_def, deformedEulerInvPartialSum_def, h2n,
        ← hsum.sum_add_tsum_nat_add (2 * n)]
      ring
    have hsplit : (∑' k : ℕ, g k) = g 0 + g 1 + g 2 + ∑' k : ℕ, g (k + 3) := by
      rw [← hg_sum.sum_add_tsum_nat_add 3]
      simp [Finset.sum_range_succ, add_assoc]
    set σ : ℝ := (-1 : ℝ) ^ ((2 * n + 1).choose 2)
    have hσ_abs : |σ| = 1 := by simp [σ]
    have hσ_sq : σ * σ = 1 := by simp [σ, ← pow_add, ← two_mul]
    have hσ_g0 : σ * g 0 = b (2 * n) := by
      dsimp only [g]; rw [zero_add, hterm_sign, ← mul_assoc, hσ_sq, one_mul]
    have hσ_g1 : σ * g 1 = -b (2 * n + 1) := by
      dsimp only [g]
      have hch : (1 + 2 * n + 1).choose 2 = (2 * n + 1).choose 2 + (2 * n + 1) := by
        rw [show 1 + 2 * n + 1 = (2 * n + 1) + 1 by omega, choose_two_succ]
      rw [hterm_sign, hch, pow_add, show 1 + 2 * n = 2 * n + 1 by omega,
        Odd.neg_one_pow (⟨n, rfl⟩ : Odd (2 * n + 1)), mul_neg_one]
      dsimp only [σ]
      rw [show (-1 : ℝ) ^ (2 * n + 1).choose 2 *
            (-((-1 : ℝ) ^ (2 * n + 1).choose 2) * b (2 * n + 1)) =
          -((-1 : ℝ) ^ ((2 * n + 1).choose 2 + (2 * n + 1).choose 2) * b (2 * n + 1)) by
        rw [pow_add]; ring, ← two_mul]
      simp
    have hσ_g2 : σ * g 2 = -b (2 * n + 2) := by
      dsimp only [g]
      have hch : (2 + 2 * n + 1).choose 2 = (2 * n + 1).choose 2 + (4 * n + 3) := by
        rw [show 2 + 2 * n + 1 = (2 * n + 2) + 1 by omega, choose_two_succ,
          show 2 * n + 2 = (2 * n + 1) + 1 by omega, choose_two_succ]
        omega
      rw [hterm_sign, hch, pow_add, show 2 + 2 * n = 2 * n + 2 by omega,
        Odd.neg_one_pow (⟨2 * n + 1, by omega⟩ : Odd (4 * n + 3)), mul_neg_one]
      dsimp only [σ]
      rw [show (-1 : ℝ) ^ (2 * n + 1).choose 2 *
            (-((-1 : ℝ) ^ (2 * n + 1).choose 2) * b (2 * n + 2)) =
          -((-1 : ℝ) ^ ((2 * n + 1).choose 2 + (2 * n + 1).choose 2) * b (2 * n + 2)) by
        rw [pow_add]; ring, ← two_mul]
      simp
    have hσ_tail : σ * (∑' k : ℕ, g k) =
        b (2 * n) - b (2 * n + 1) - b (2 * n + 2) + σ * (∑' k : ℕ, g (k + 3)) := by
      rw [hsplit, mul_add, mul_add, mul_add, hσ_g0, hσ_g1, hσ_g2]; ring
    have hσ_rem : |σ * (∑' k : ℕ, g (k + 3))| ≤ (1 / 2) * b (2 * n + 2) := by
      rwa [abs_mul, hσ_abs, one_mul]
    have hσ_rem_bounds := abs_le.mp hσ_rem
    have hb21 := hb_div3 (2 * n + 1) (by omega)
    have hσ_pos : 0 < σ * (∑' k : ℕ, g k) := by
      rw [hσ_tail]
      linarith [hb_pos (2 * n), hb_pos (2 * n + 1), hb_pos (2 * n + 2), hb_div2, hb21,
        hσ_rem_bounds.1]
    have hσ_lt : σ * (∑' k : ℕ, g k) < b (2 * n) := by
      rw [hσ_tail]
      linarith [hb_pos (2 * n + 1), hb_pos (2 * n + 2), hσ_rem_bounds.2]
    have habs_tail : |∑' k : ℕ, g k| = σ * (∑' k : ℕ, g k) := by
      rw [← one_mul |∑' k : ℕ, g k|, ← hσ_abs, ← abs_mul, abs_of_pos hσ_pos]
    have hb_val : b (2 * n) =
        1 / (u ^ ((2 * n).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (2 * n)) := by
      dsimp only [b]; rw [deformedEulerTerm_def, inv_pow]
      field_simp [(pow_pos hu_pos _).ne',
        (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs (2 * n)).ne']
    have hpow_le : u ^ (n.choose 2) ≤ u ^ ((2 * n).choose 2) :=
      pow_le_pow_right₀ hu (Nat.choose_le_choose 2 (by omega))
    have hf_pos : 0 < genFibFactorial |(s : ℝ)| (t : ℝ) (2 * n) :=
      genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs (2 * n)
    have hbound_weak :
        1 / (u ^ ((2 * n).choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (2 * n)) ≤
          1 / (u ^ (n.choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) (2 * n)) :=
      one_div_le_one_div_of_le (mul_pos (pow_pos hu_pos _) hf_pos)
        (mul_le_mul_of_nonneg_right hpow_le hf_pos.le)
    rw [htail, habs_tail]
    exact ⟨hσ_pos, hb_val ▸ hσ_lt, lt_of_lt_of_le (hb_val ▸ hσ_lt) hbound_weak⟩
  · have hb := deformedEulerInv_sub_partialSum_bounds hsp ht hΔ hu hn
    rw [abs_of_pos hb.1, abs_of_pos (by exact_mod_cast hsp : (0 : ℝ) < (s : ℝ))]
    exact hb

end TailBounds

/-! ### Irrationality of $\mathrm{e}_{s,t,u^{-1}}$ and its alternating companion -/

section IrrationalityTheorems

private lemma le_genFib_abs_of_five_le_disc_nonneg {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {m : ℕ} (hm : 5 ≤ m) :
    (m : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) m := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · exact le_genFib_abs_parabolic_int ht hΔ0.symm m
  · have hle := le_genFib_abs_of_five_le hs ht hΔpos hm
    rw [← intCast_genFib_abs]; exact_mod_cast hle

private lemma int_mul_pm_term_Clearing {s t u : ℤ} (hs : s ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t)
    (hu : u ≠ 0) (ε : ℕ → ℤ) {N k : ℕ} (hkN : k ≤ N) :
    ∃ z : ℤ,
      ((u ^ (N.choose 2) * genFibFactorial s t N : ℤ) : ℝ) *
          ((ε k : ℝ) * deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ k) = (z : ℝ) := by
  have hpow_dvd : u ^ (k.choose 2) ∣ u ^ (N.choose 2) :=
    pow_dvd_pow u (Nat.choose_le_choose 2 hkN)
  rcases hpow_dvd with ⟨cu, hcu⟩
  rcases genFibFactorial_dvd_of_le s t hkN with ⟨cf, hcf⟩
  refine ⟨ε k * cu * cf, ?_⟩
  have hu_ne : (u : ℝ) ^ (k.choose 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hu)
  have hf_ne : genFibFactorial (s : ℝ) (t : ℝ) k ≠ 0 :=
    genFibFactorial_ne_zero_of_disc_nonneg (by exact_mod_cast hs) (by exact_mod_cast hΔ) k
  have hcu_r : (u : ℝ) ^ (N.choose 2) = (u : ℝ) ^ (k.choose 2) * (cu : ℝ) := by
    exact_mod_cast hcu
  have hcf_r : genFibFactorial (s : ℝ) (t : ℝ) N =
      genFibFactorial (s : ℝ) (t : ℝ) k * (cf : ℝ) := by
    rw [← intCast_genFibFactorial, ← intCast_genFibFactorial]; exact_mod_cast hcf
  push_cast [intCast_genFibFactorial]
  rw [deformedEulerTerm_def, inv_pow, hcu_r, hcf_r]
  field_simp [hu_ne, hf_ne]

private lemma irrational_tsum_pm_inv_int {s t u : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) (hu : 1 ≤ |u|) (ε : ℕ → ℤ) (hε : ∀ k : ℕ, |(ε k : ℝ)| = 1) :
    Irrational (∑' k : ℕ, (ε k : ℝ) * deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ k) := by
  rintro ⟨r, hr⟩
  set x : ℝ := ∑' k : ℕ, (ε k : ℝ) * deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ k
  change (r : ℝ) = x at hr
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hu; omega
  have hu_r : (1 : ℝ) ≤ |(u : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hu
  set N : ℕ := max 4 (2 * q)
  have hN2 : 2 ≤ N := le_trans (by omega : 2 ≤ 4) (le_max_left _ _)
  rcases abs_tsum_tail_pm_bounds hs ht hΔ hu_r (fun k ↦ (ε k : ℝ)) hε hN2 with
    ⟨hsum_abs, htail_lo, htail_hi⟩
  have hsum : Summable (fun k : ℕ ↦ (ε k : ℝ) * deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ k) :=
    hsum_abs.of_abs
  set S_N : ℝ :=
    ∑ k ∈ Finset.range (N + 1), (ε k : ℝ) * deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ k
  set R_N : ℝ :=
    ∑' k : ℕ, (ε (k + (N + 1)) : ℝ) * deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ (k + (N + 1))
  have hx_split : x - S_N = R_N := by
    dsimp only [x, S_N, R_N]
    rw [← hsum.sum_add_tsum_nat_add (N + 1)]; ring
  set M : ℤ := u ^ (N.choose 2) * genFibFactorial s t N
  have hMx_int : ((M * r.num : ℤ) : ℝ) = (M : ℝ) * (q : ℝ) * x := by
    have hqr : (q : ℝ) * (r : ℝ) = (r.num : ℝ) := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq_pos.ne')]
    rw [Int.cast_mul, ← hqr, ← hr]; ring
  have hMS_int : ∃ zS : ℤ, (M : ℝ) * (q : ℝ) * S_N = (zS : ℝ) := by
    have hterm_int : ∀ k : ℕ, ∃ zk : ℤ, k ≤ N →
        (M : ℝ) * ((ε k : ℝ) * deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ k) = (zk : ℝ) := by
      intro k
      by_cases hk : k ≤ N
      · rcases int_mul_pm_term_Clearing hs hΔ hu_ne ε hk with ⟨zk, hzk⟩
        exact ⟨zk, fun _ ↦ hzk⟩
      · exact ⟨0, fun hle ↦ absurd hle hk⟩
    choose f hf using hterm_int
    refine ⟨(q : ℤ) * ∑ k ∈ Finset.range (N + 1), f k, ?_⟩
    dsimp only [S_N]
    rw [mul_comm (M : ℝ) (q : ℝ), mul_assoc, Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rcases hMS_int with ⟨zS, hzS⟩
  set Z : ℤ := M * r.num - zS
  have hZ_eq : (Z : ℝ) = (M : ℝ) * (q : ℝ) * R_N := by
    dsimp only [Z]
    rw [Int.cast_sub, hMx_int, ← hzS, ← hx_split]; ring
  have hΔ_abs : (0 : ℝ) ≤ |(s : ℝ)| ^ 2 + 4 * (t : ℝ) := by rw [sq_abs]; exact_mod_cast hΔ
  have hs_abs_pos : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (by exact_mod_cast hs)
  have hu_abs_pos : (0 : ℝ) < |(u : ℝ)| := lt_of_lt_of_le zero_lt_one hu_r
  have hM_abs : |(M : ℝ)| = |(u : ℝ)| ^ (N.choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) N := by
    dsimp only [M]
    push_cast [intCast_genFibFactorial]
    rw [abs_mul, abs_pow, abs_genFibFactorial_eq (by exact_mod_cast hΔ)]
  have hM_pos : 0 < |(M : ℝ)| := by
    rw [hM_abs]
    exact mul_pos (pow_pos hu_abs_pos _)
      (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs N)
  have hR_pos : 0 < |R_N| :=
    lt_of_lt_of_le (mul_pos (by norm_num) (div_pos one_pos (mul_pos (pow_pos hu_abs_pos _)
      (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs (N + 1))))) htail_lo
  have hZ_abs_pos : (0 : ℝ) < |(Z : ℝ)| := by
    rw [hZ_eq, abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hq_pos : (0 : ℝ) < (q : ℝ))]
    exact mul_pos (mul_pos hM_pos (Nat.cast_pos.mpr hq_pos)) hR_pos
  have hZ_ge1 : (1 : ℝ) ≤ |(Z : ℝ)| := by
    rw [← Int.cast_abs] at hZ_abs_pos ⊢
    have : 0 < |Z| := by exact_mod_cast hZ_abs_pos
    exact_mod_cast (by omega : 1 ≤ |Z|)
  have hZ_lt1 : |(Z : ℝ)| < 1 := by
    rw [hZ_eq, abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hq_pos : (0 : ℝ) < (q : ℝ)), hM_abs]
    have hMq_pos : 0 < |(u : ℝ)| ^ (N.choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) N * (q : ℝ) :=
      mul_pos (mul_pos (pow_pos hu_abs_pos _)
        (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs N)) (Nat.cast_pos.mpr hq_pos)
    have hmul_lt := mul_lt_mul_of_pos_left htail_hi hMq_pos
    have hsimp : (|(u : ℝ)| ^ (N.choose 2) * genFibFactorial |(s : ℝ)| (t : ℝ) N * (q : ℝ)) *
        (2 * (1 / (|(u : ℝ)| ^ ((N + 1).choose 2) *
          genFibFactorial |(s : ℝ)| (t : ℝ) (N + 1)))) =
        (2 * (q : ℝ)) / (|(u : ℝ)| ^ N * genFib |(s : ℝ)| (t : ℝ) (N + 1)) := by
      rw [choose_two_succ, pow_add, genFibFactorial_succ]
      have hfN_ne : genFibFactorial |(s : ℝ)| (t : ℝ) N ≠ 0 :=
        (genFibFactorial_pos_of_disc_nonneg hs_abs_pos hΔ_abs N).ne'
      have hgN1_ne : genFib |(s : ℝ)| (t : ℝ) (N + 1) ≠ 0 :=
        (genFib_pos_of_disc_nonneg hs_abs_pos hΔ_abs (by omega)).ne'
      field_simp [(pow_pos hu_abs_pos _).ne', hfN_ne, hgN1_ne]
    rw [hsimp] at hmul_lt
    have hg_ge : ((N + 1 : ℕ) : ℝ) ≤ genFib |(s : ℝ)| (t : ℝ) (N + 1) :=
      le_genFib_abs_of_five_le_disc_nonneg hs ht hΔ (by dsimp only [N]; omega)
    have h2q_lt : 2 * (q : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      have : 2 * q < N + 1 := by dsimp only [N]; omega
      exact_mod_cast this
    have huN_ge1 : (1 : ℝ) ≤ |(u : ℝ)| ^ N := one_le_pow₀ hu_r
    have hg_pos : 0 < genFib |(s : ℝ)| (t : ℝ) (N + 1) := by linarith
    have hden_gt : 2 * (q : ℝ) < |(u : ℝ)| ^ N * genFib |(s : ℝ)| (t : ℝ) (N + 1) := by
      calc 2 * (q : ℝ) < genFib |(s : ℝ)| (t : ℝ) (N + 1) := by linarith
        _ = 1 * genFib |(s : ℝ)| (t : ℝ) (N + 1) := (one_mul _).symm
        _ ≤ |(u : ℝ)| ^ N * genFib |(s : ℝ)| (t : ℝ) (N + 1) :=
          mul_le_mul_of_nonneg_right huN_ge1 hg_pos.le
    have hdiv_lt1 : (2 * (q : ℝ)) / (|(u : ℝ)| ^ N * genFib |(s : ℝ)| (t : ℝ) (N + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr hden_gt
    linarith
  linarith

/-- Irrationality of `deformedEuler s t u⁻¹` for all nonzero integers `s, t : ℤ` with
`0 ≤ s ^ 2 + 4 * t` and all nonzero integers `u : ℤ` (`1 ≤ |u|`). -/
theorem irrational_deformedEuler_inv_int {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℤ} (hu : 1 ≤ |u|) :
    Irrational (deformedEuler (s : ℝ) (t : ℝ) (u : ℝ)⁻¹) := by
  have h := irrational_tsum_pm_inv_int hs ht hΔ hu (fun _ ↦ 1) (by simp)
  simpa [deformedEuler_def] using h

/-- Irrationality of `deformedEulerInv s t u⁻¹` for all nonzero integers `s, t : ℤ` with
`0 ≤ s ^ 2 + 4 * t` and all nonzero integers `u : ℤ` (`1 ≤ |u|`). -/
theorem irrational_deformedEulerInv_inv_int {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℤ} (hu : 1 ≤ |u|) :
    Irrational (deformedEulerInv (s : ℝ) (t : ℝ) (u : ℝ)⁻¹) := by
  have h := irrational_tsum_pm_inv_int hs ht hΔ hu (fun k ↦ (-1) ^ k) (by simp)
  have heq : (∑' k : ℕ, (((-1 : ℤ) ^ k : ℤ) : ℝ) *
        deformedEulerTerm (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ k) =
      deformedEulerInv (s : ℝ) (t : ℝ) (u : ℝ)⁻¹ := by
    rw [deformedEulerInv_def]
    refine tsum_congr fun k ↦ ?_
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one, ← deformedEulerInvTerm_eq_neg_one_pow_mul]
  rwa [heq] at h

/-- Irrationality of `deformedEuler s t u⁻¹` for hyperbolic integer parameters `s, t : ℤ`
(`s ≠ 0`, `t ≠ 0`, `0 < s ^ 2 + 4 * t`) and integer `u : ℤ` with `1 < u`. -/
theorem theo_e_irra {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hΔ : 0 < s ^ 2 + 4 * t) {u : ℤ}
    (hu : 1 < u) : Irrational (deformedEuler (s : ℝ) (t : ℝ) (u : ℝ)⁻¹) :=
  irrational_deformedEuler_inv_int hs ht hΔ.le (le_trans (by omega : 1 ≤ u) (le_abs_self u))

/-- Irrationality of `deformedEulerInv s t u⁻¹` for non-negative-discriminant integer parameters
`s, t : ℤ` (`s ≠ 0`, `t ≠ 0`, `0 ≤ s ^ 2 + 4 * t`) and integer `u : ℤ` with `1 < u`. -/
theorem theo_e_inv_irra {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t) {u : ℤ}
    (hu : 1 < u) : Irrational (deformedEulerInv (s : ℝ) (t : ℝ) (u : ℝ)⁻¹) :=
  irrational_deformedEulerInv_inv_int hs ht hΔ (le_trans (by omega : 1 ≤ u) (le_abs_self u))

/-- Irrationality of the unweighted deformed Euler `(s, t)`-numbers $\mathrm{e}_{s,t}$ for all
`s, t : ℤ` with `s ≠ 0`, `t ≠ 0`, and `0 ≤ s ^ 2 + 4 * t`. -/
theorem irrational_eulerST {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    Irrational (eulerST (s : ℝ) (t : ℝ)) := by
  have h := irrational_deformedEuler_inv_int hs ht hΔ (u := 1) (by decide)
  simpa [eulerST_def] using h

/-- Irrationality of the Fibonacci-Euler constant $\mathrm{e}_F = \mathrm{e}_{1,1}$. -/
theorem irrational_eulerFib : Irrational eulerFib := by
  rw [eulerFib_def]
  simpa using irrational_eulerST (s := 1) (t := 1) (by decide) (by decide) (by decide)

/-- Irrationality of the Pell-Euler constant $\mathrm{e}_P = \mathrm{e}_{2,1}$. -/
theorem irrational_eulerPell : Irrational eulerPell := by
  rw [eulerPell_def]
  simpa using irrational_eulerST (s := 2) (t := 1) (by decide) (by decide) (by decide)

/-- Irrationality of the Jacobsthal-Euler constant $\mathrm{e}_J = \mathrm{e}_{1,2}$. -/
theorem irrational_eulerJacobsthal : Irrational eulerJacobsthal := by
  rw [eulerJacobsthal_def]
  simpa using irrational_eulerST (s := 1) (t := 2) (by decide) (by decide) (by decide)

/-- Irrationality of the Mersenne-Euler constant $\mathrm{e}_M = \mathrm{e}_{3,-2}$. -/
theorem irrational_eulerMersenne : Irrational eulerMersenne := by
  rw [eulerMersenne_def]
  simpa using irrational_eulerST (s := 3) (t := -2) (by decide) (by decide) (by decide)

/-- Irrationality of the classical deformed Euler number $\mathrm{e}_{u^{-1}} =
\mathrm{e}_{2,-1,u^{-1}}$ for every nonzero integer `u` (`1 ≤ |u|`). -/
theorem irrational_eulerDeformed_inv_int {u : ℤ} (hu : 1 ≤ |u|) :
    Irrational (eulerDeformed (u : ℝ)⁻¹) := by
  rw [eulerDeformed_def]
  simpa using irrational_deformedEuler_inv_int (s := 2) (t := -1) (by decide) (by decide)
    (by decide) hu

end IrrationalityTheorems

/-! ### Scaling identities and irrationality corollaries -/

section ScalingAndCorollaries

/-- Scaling identity for `deformedEuler`: for all `a, s, t, w : ℝ` with `a ≠ 0`,
`deformedEuler (a * s) (a ^ 2 * t) w = deformedEuler s t (w / a)`. -/
theorem deformedEuler_scale {a : ℝ} (ha : a ≠ 0) (s t w : ℝ) :
    deformedEuler (a * s) (a ^ 2 * t) w = deformedEuler s t (w / a) := by
  rw [deformedEuler_def, deformedEuler_def]
  refine tsum_congr fun n ↦ ?_
  have ha_pow : a ^ (n.choose 2) ≠ 0 := pow_ne_zero _ ha
  rw [deformedEulerTerm_def, deformedEulerTerm_def, genFibFactorial_scale, div_pow]
  field_simp [ha_pow]

/-- Scaling identity for `deformedEulerInv`: for all `a, s, t, w : ℝ` with `a ≠ 0`,
`deformedEulerInv (a * s) (a ^ 2 * t) w = deformedEulerInv s t (w / a)`. -/
theorem deformedEulerInv_scale {a : ℝ} (ha : a ≠ 0) (s t w : ℝ) :
    deformedEulerInv (a * s) (a ^ 2 * t) w = deformedEulerInv s t (w / a) := by
  rw [deformedEulerInv_def, deformedEulerInv_def]
  refine tsum_congr fun n ↦ ?_
  have ha_pow : a ^ (n.choose 2) ≠ 0 := pow_ne_zero _ ha
  rw [deformedEulerInvTerm_def, deformedEulerInvTerm_def, genFibFactorial_scale, div_pow]
  field_simp [ha_pow]

/-- Inverse-parameter scaling for `deformedEuler`: for `a ≠ 0` and all `s, t, u : ℝ`,
`deformedEuler (a * s) (a ^ 2 * t) u⁻¹ = deformedEuler s t (a * u)⁻¹`. -/
theorem deformedEuler_scale_inv {a : ℝ} (ha : a ≠ 0) (s t u : ℝ) :
    deformedEuler (a * s) (a ^ 2 * t) u⁻¹ = deformedEuler s t (a * u)⁻¹ := by
  rw [deformedEuler_scale ha, div_eq_mul_inv, mul_inv, mul_comm]

/-- Inverse-parameter scaling for `deformedEulerInv`: for `a ≠ 0` and all `s, t, u : ℝ`,
`deformedEulerInv (a * s) (a ^ 2 * t) u⁻¹ = deformedEulerInv s t (a * u)⁻¹`. -/
theorem deformedEulerInv_scale_inv {a : ℝ} (ha : a ≠ 0) (s t u : ℝ) :
    deformedEulerInv (a * s) (a ^ 2 * t) u⁻¹ = deformedEulerInv s t (a * u)⁻¹ := by
  rw [deformedEulerInv_scale ha, div_eq_mul_inv, mul_inv, mul_comm]

/-- Rational scaling irrationality for `deformedEuler`: for all `s, t : ℤ` (`s ≠ 0`, `t ≠ 0`,
`0 ≤ s ^ 2 + 4 * t`) and all `a, u : ℚ` with `a ≠ 0`, `1 ≤ |a * u|`, and `a * u ∈ ℤ`,
`deformedEuler (a * s) (a ^ 2 * t) u⁻¹` is irrational (covering both `a > 0` and `a < 0`). -/
theorem irrational_deformedEuler_scale_rat {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {a u : ℚ} (ha : a ≠ 0) (hau : 1 ≤ |a * u|)
    (hk : ∃ k : ℤ, a * u = (k : ℚ)) :
    Irrational (deformedEuler ((a : ℝ) * (s : ℝ)) ((a : ℝ) ^ 2 * (t : ℝ)) (u : ℝ)⁻¹) := by
  rcases hk with ⟨k, hkq⟩
  have hk_abs : 1 ≤ |k| := by
    have hau' : (1 : ℚ) ≤ |((k : ℤ) : ℚ)| := hkq ▸ hau
    rw [← Int.cast_abs] at hau'; exact_mod_cast hau'
  have hk_r : (a : ℝ) * (u : ℝ) = (k : ℝ) := by exact_mod_cast hkq
  rw [deformedEuler_scale_inv (by exact_mod_cast ha : (a : ℝ) ≠ 0), hk_r]
  exact irrational_deformedEuler_inv_int hs ht hΔ hk_abs

/-- Rational scaling irrationality for `deformedEulerInv`: for all `s, t : ℤ` (`s ≠ 0`, `t ≠ 0`,
`0 ≤ s ^ 2 + 4 * t`) and all `a, u : ℚ` with `a ≠ 0`, `1 ≤ |a * u|`, and `a * u ∈ ℤ`,
`deformedEulerInv (a * s) (a ^ 2 * t) u⁻¹` is irrational (covering both `a > 0` and `a < 0`). -/
theorem irrational_deformedEulerInv_scale_rat {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {a u : ℚ} (ha : a ≠ 0) (hau : 1 ≤ |a * u|)
    (hk : ∃ k : ℤ, a * u = (k : ℚ)) :
    Irrational (deformedEulerInv ((a : ℝ) * (s : ℝ)) ((a : ℝ) ^ 2 * (t : ℝ)) (u : ℝ)⁻¹) := by
  rcases hk with ⟨k, hkq⟩
  have hk_abs : 1 ≤ |k| := by
    have hau' : (1 : ℚ) ≤ |((k : ℤ) : ℚ)| := hkq ▸ hau
    rw [← Int.cast_abs] at hau'; exact_mod_cast hau'
  have hk_r : (a : ℝ) * (u : ℝ) = (k : ℝ) := by exact_mod_cast hkq
  rw [deformedEulerInv_scale_inv (by exact_mod_cast ha : (a : ℝ) ≠ 0), hk_r]
  exact irrational_deformedEulerInv_inv_int hs ht hΔ hk_abs

/-- Pure-integer scaling corollary: for all nonzero integers `s, t, a, u : ℤ` with
`0 ≤ s ^ 2 + 4 * t`, both `deformedEuler (a * s) (a ^ 2 * t) u⁻¹` and
`deformedEulerInv (a * s) (a ^ 2 * t) u⁻¹` are irrational. -/
theorem irrational_deformedEuler_scale_int {s t a u : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) (ha : a ≠ 0) (hu : u ≠ 0) :
    Irrational (deformedEuler ((a * s : ℤ) : ℝ) ((a ^ 2 * t : ℤ) : ℝ) (u : ℝ)⁻¹) ∧
      Irrational (deformedEulerInv ((a * s : ℤ) : ℝ) ((a ^ 2 * t : ℤ) : ℝ) (u : ℝ)⁻¹) := by
  have hau_abs : (1 : ℚ) ≤ |(a : ℚ) * (u : ℚ)| := by
    have hne : a * u ≠ 0 := mul_ne_zero ha hu
    have h1 : 1 ≤ |a * u| := Int.one_le_abs hne
    rw [← Int.cast_mul, ← Int.cast_abs]; exact_mod_cast h1
  have h1 := irrational_deformedEuler_scale_rat hs ht hΔ
    (a := (a : ℚ)) (u := (u : ℚ)) (by exact_mod_cast ha) hau_abs ⟨a * u, by push_cast; rfl⟩
  have h2 := irrational_deformedEulerInv_scale_rat hs ht hΔ
    (a := (a : ℚ)) (u := (u : ℚ)) (by exact_mod_cast ha) hau_abs ⟨a * u, by push_cast; rfl⟩
  push_cast at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- Concrete non-integer rational witness for rational scaling irrationality: at `(s, t) = (1, 1)`,
`a = 4 / 3 : ℚ`, and `u = 3 / 2 : ℚ`, neither `a` nor `u` is an integer, `1 < u`, `1 < |a * u|`,
and both `deformedEuler (a * 1) (a ^ 2 * 1) u⁻¹` and `deformedEulerInv (a * 1) (a ^ 2 * 1) u⁻¹`
are irrational. -/
theorem non_int_rat_scale_witness :
    (∀ k : ℤ, (4 / 3 : ℚ) ≠ (k : ℚ)) ∧
      (∀ k : ℤ, (3 / 2 : ℚ) ≠ (k : ℚ)) ∧
      (1 : ℚ) < (3 / 2 : ℚ) ∧
      (1 : ℚ) < |(4 / 3 : ℚ) * (3 / 2 : ℚ)| ∧
      Irrational (deformedEuler (((4 / 3 : ℚ) : ℝ) * 1) (((4 / 3 : ℚ) : ℝ) ^ 2 * 1)
        ((3 / 2 : ℚ) : ℝ)⁻¹) ∧
      Irrational (deformedEulerInv (((4 / 3 : ℚ) : ℝ) * 1) (((4 / 3 : ℚ) : ℝ) ^ 2 * 1)
        ((3 / 2 : ℚ) : ℝ)⁻¹) := by
  have hnot43 : ∀ k : ℤ, (4 / 3 : ℚ) ≠ (k : ℚ) := fun k hk ↦ by
    have hmul : (4 : ℚ) = 3 * (k : ℚ) := by linarith
    have hint : (4 : ℤ) = 3 * k := by exact_mod_cast hmul
    omega
  have hnot32 : ∀ k : ℤ, (3 / 2 : ℚ) ≠ (k : ℚ) := fun k hk ↦ by
    have hmul : (3 : ℚ) = 2 * (k : ℚ) := by linarith
    have hint : (3 : ℤ) = 2 * k := by exact_mod_cast hmul
    omega
  have h1 := irrational_deformedEuler_scale_rat (s := 1) (t := 1) (a := 4 / 3) (u := 3 / 2)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ⟨2, by norm_num⟩
  have h2 := irrational_deformedEulerInv_scale_rat (s := 1) (t := 1) (a := 4 / 3) (u := 3 / 2)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ⟨2, by norm_num⟩
  simp only [Int.cast_one] at h1 h2
  exact ⟨hnot43, hnot32, by norm_num, by norm_num, h1, h2⟩

end ScalingAndCorollaries

/-! ### Counterexamples for non-integer rational denominator-divisibility steps -/

section ProofStepCounterexamples

private lemma nat_fib_le_two_pow (m : ℕ) : Nat.fib m ≤ 2 ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [Nat.fib_add_two]
    calc Nat.fib m + Nat.fib (m + 1)
        ≤ 2 ^ m + 2 ^ (m + 1) := add_le_add ih0 ih1
      _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) :=
          add_le_add_left (Nat.pow_le_pow_right (by omega) (by omega)) _
      _ = 2 ^ (m + 2) := by ring

private lemma genFib_one_one_le_two_pow (m : ℕ) : genFib (1 : ℝ) 1 m ≤ (2 : ℝ) ^ m := by
  rw [genFib_one_one_eq_fib]
  exact_mod_cast nat_fib_le_two_pow m

private lemma four_mul_le_choose_two_succ {M : ℕ} (hM : 7 ≤ M) :
    4 * M ≤ (M + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have hprod : 8 * M ≤ (M + 1) * M := Nat.mul_le_mul_right M (by omega)
  omega

/-- Counterexample to the non-integer rational denominator-divisibility step for `deformedEuler`:
on `(s, t) = (1, 1)` and `u = 3 / 2 : ℚ` (`1 < u`), for every `q ≥ 6`, both
`(3 / 2) ^ C(q + 1, 2) * {q}_{1,1}! * q * (e_{1,1,2/3} - s_q)` and
`(3 / 2) ^ C(q + 1, 2) * {q}_{1,1}! * (e_{1,1,2/3} - s_q)` lie strictly in `(0, 1)` rather than
exceeding `1`, whereas clearing the true denominator `3 ^ C(N, 2) * {N}_{1,1}!` of `s_N` diverges
to `+∞` as `N → ∞`. -/
theorem counterexample_theo_e_irra_proof_step :
    (1 : ℚ) < (3 / 2 : ℚ) ∧
      (∀ q : ℕ, 6 ≤ q →
        0 < (3 / 2 : ℝ) ^ ((q + 1).choose 2) * genFibFactorial 1 1 q * (q : ℝ) *
              (deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ - deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ q) ∧
          (3 / 2 : ℝ) ^ ((q + 1).choose 2) * genFibFactorial 1 1 q * (q : ℝ) *
              (deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ - deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ q) < 1 ∧
          0 < (3 / 2 : ℝ) ^ ((q + 1).choose 2) * genFibFactorial 1 1 q *
              (deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ - deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ q) ∧
          (3 / 2 : ℝ) ^ ((q + 1).choose 2) * genFibFactorial 1 1 q *
              (deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ - deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ q) < 1) ∧
      Tendsto (fun N : ℕ ↦
        (3 : ℝ) ^ (N.choose 2) * genFibFactorial 1 1 N *
          (deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ - deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ N))
        atTop atTop := by
  refine ⟨by norm_num, fun q hq ↦ ?_, ?_⟩
  · have hb := deformedEuler_sub_partialSum_bounds (s := 1) (t := 1) (u := (3 / 2 : ℝ))
      (by omega) (by omega) (by omega) (by norm_num) (n := q) (by omega)
    simp only [Int.cast_one] at hb
    have hfq_pos : 0 < genFibFactorial (1 : ℝ) 1 q :=
      genFibFactorial_pos_of_disc_nonneg (by norm_num) (by norm_num) q
    have hgq_gt : (q : ℝ) < genFib (1 : ℝ) 1 q := by
      have hlt := lt_genFib_abs_of_six_le (s := 1) (t := 1) (by omega) (by omega) (by omega) hq
      have hcast := intCast_genFib (R := ℝ) 1 1 q
      simpa [hcast] using (show ((q : ℤ) : ℝ) < ((genFib 1 1 q : ℤ) : ℝ) by exact_mod_cast hlt)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hgq_pos : 0 < genFib (1 : ℝ) 1 q := lt_trans hq_pos hgq_gt
    set P : ℝ := (3 / 2 : ℝ) ^ ((q + 1).choose 2) * genFibFactorial 1 1 q
    have hP_pos : 0 < P := mul_pos (by positivity) hfq_pos
    have hmul_hi := mul_lt_mul_of_pos_left hb.2 (mul_pos hP_pos hq_pos)
    have hsimp : (P * (q : ℝ)) *
        (1 / ((3 / 2 : ℝ) ^ ((q + 1).choose 2) * genFibFactorial 1 1 q * genFib 1 1 q)) =
        (q : ℝ) / genFib 1 1 q := by
      dsimp only [P]
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 3 / 2) _).ne', hfq_pos.ne', hgq_pos.ne']
    rw [hsimp] at hmul_hi
    have hdiv_lt1 : (q : ℝ) / genFib 1 1 q < 1 := (div_lt_one hgq_pos).mpr hgq_gt
    have hno_q_le : P * (deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ -
          deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ q) ≤
        P * (q : ℝ) * (deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ -
          deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ q) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      nlinarith [mul_pos hP_pos hb.1]
    exact ⟨mul_pos (mul_pos hP_pos hq_pos) hb.1, lt_trans hmul_hi hdiv_lt1,
      mul_pos hP_pos hb.1, lt_of_le_of_lt hno_q_le (lt_trans hmul_hi hdiv_lt1)⟩
  · have hsum : Summable (deformedEulerTerm 1 1 (3 / 2 : ℝ)⁻¹) := by
      have h := (summable_abs_deformedEuler_inv_of_int (s := 1) (t := 1) (u := (3 / 2 : ℝ))
        (by omega) (by omega) (by omega) (by norm_num)).1.of_abs
      simpa using h
    have hlim_geom : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ N) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8 / 3)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)
    refine tendsto_atTop_mono' atTop ?_ hlim_geom
    filter_upwards [eventually_ge_atTop 7] with N hN
    have hterm_pos : ∀ m : ℕ, 0 < deformedEulerTerm 1 1 (3 / 2 : ℝ)⁻¹ m := fun m ↦ by
      rw [deformedEulerTerm_def]
      exact div_pos (by positivity) (genFibFactorial_pos_of_disc_nonneg (by norm_num)
        (by norm_num) m)
    have htail_ge : deformedEulerTerm 1 1 (3 / 2 : ℝ)⁻¹ (N + 1) ≤
        deformedEuler 1 1 (3 / 2 : ℝ)⁻¹ - deformedEulerPartialSum 1 1 (3 / 2 : ℝ)⁻¹ N := by
      rw [deformedEuler_def, deformedEulerPartialSum_def,
        ← hsum.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left,
        ((summable_nat_add_iff (N + 1)).mpr hsum).tsum_eq_zero_add, zero_add]
      exact le_add_of_nonneg_right (tsum_nonneg fun k ↦ (hterm_pos _).le)
    have hfN_pos : 0 < genFibFactorial (1 : ℝ) 1 N :=
      genFibFactorial_pos_of_disc_nonneg (by norm_num) (by norm_num) N
    have hgN1_pos : 0 < genFib (1 : ℝ) 1 (N + 1) :=
      genFib_pos_of_disc_nonneg (by norm_num) (by norm_num) (by omega)
    have hmul_ge := mul_le_mul_of_nonneg_left htail_ge
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (N.choose 2)) hfN_pos.le)
    have hval : (3 : ℝ) ^ (N.choose 2) * genFibFactorial 1 1 N *
          deformedEulerTerm 1 1 (3 / 2 : ℝ)⁻¹ (N + 1) =
        (2 : ℝ) ^ ((N + 1).choose 2) / ((3 : ℝ) ^ N * genFib 1 1 (N + 1)) := by
      rw [deformedEulerTerm_def, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num, div_pow,
        choose_two_succ, pow_add (3 : ℝ), genFibFactorial_succ]
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 3) _).ne', hfN_pos.ne', hgN1_pos.ne']
    rw [hval] at hmul_ge
    have h2_pow : (16 : ℝ) ^ N ≤ (2 : ℝ) ^ ((N + 1).choose 2) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (four_mul_le_choose_two_succ hN)
    have hden_le : (3 : ℝ) ^ N * genFib 1 1 (N + 1) ≤ 2 * (6 : ℝ) ^ N := by
      calc (3 : ℝ) ^ N * genFib 1 1 (N + 1)
          ≤ (3 : ℝ) ^ N * (2 : ℝ) ^ (N + 1) :=
            mul_le_mul_of_nonneg_left (genFib_one_one_le_two_pow (N + 1)) (by positivity)
        _ = 2 * ((3 : ℝ) ^ N * (2 : ℝ) ^ N) := by rw [pow_succ]; ring
        _ = 2 * (6 : ℝ) ^ N := by rw [← mul_pow]; norm_num
    have hrat_ge : (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ N ≤
        (2 : ℝ) ^ ((N + 1).choose 2) / ((3 : ℝ) ^ N * genFib 1 1 (N + 1)) := by
      calc (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ N
          ≤ (1 / 2 : ℝ) * (8 / 3 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (16 : ℝ) ^ N / (2 * (6 : ℝ) ^ N) := by
            rw [div_pow, show (16 : ℝ) = 2 * 8 by norm_num,
              show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, mul_pow]
            field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) N).ne',
              (pow_pos (by norm_num : (0 : ℝ) < 3) N).ne']
        _ ≤ (2 : ℝ) ^ ((N + 1).choose 2) / (2 * (6 : ℝ) ^ N) :=
            div_le_div_of_nonneg_right h2_pow (by positivity)
        _ ≤ (2 : ℝ) ^ ((N + 1).choose 2) / ((3 : ℝ) ^ N * genFib 1 1 (N + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    linarith

/-- Counterexample to the non-integer rational denominator-divisibility step for `deformedEulerInv`:
on `(s, t) = (1, 1)` and `u = 3 / 2 : ℚ` (`1 < u`), for every `n ≥ 3` and `1 ≤ q ≤ 2 * n - 1`,
`(3 / 2) ^ C(2 * n - 1, 2) * {2 * n - 1}_{1,1}! * q * (e_{1,1,2/3}^{-1} - s_{2n-1})` lies strictly
in `(0, 1)`, whereas clearing `3 ^ C(2 * n - 1, 2) * {2 * n - 1}_{1,1}!` diverges to `+∞` as
`n → ∞`. -/
theorem counterexample_theo_e_inv_irra_proof_step :
    (1 : ℚ) < (3 / 2 : ℚ) ∧
      (∀ n q : ℕ, 3 ≤ n → 1 ≤ q → q ≤ 2 * n - 1 →
        0 < (3 / 2 : ℝ) ^ ((2 * n - 1).choose 2) * genFibFactorial 1 1 (2 * n - 1) * (q : ℝ) *
              (deformedEulerInv 1 1 (3 / 2 : ℝ)⁻¹ -
                deformedEulerInvPartialSum 1 1 (3 / 2 : ℝ)⁻¹ (2 * n - 1)) ∧
          (3 / 2 : ℝ) ^ ((2 * n - 1).choose 2) * genFibFactorial 1 1 (2 * n - 1) * (q : ℝ) *
              (deformedEulerInv 1 1 (3 / 2 : ℝ)⁻¹ -
                deformedEulerInvPartialSum 1 1 (3 / 2 : ℝ)⁻¹ (2 * n - 1)) < 1) ∧
      Tendsto (fun n : ℕ ↦
        (3 : ℝ) ^ ((2 * n - 1).choose 2) * genFibFactorial 1 1 (2 * n - 1) *
          (deformedEulerInv 1 1 (3 / 2 : ℝ)⁻¹ -
            deformedEulerInvPartialSum 1 1 (3 / 2 : ℝ)⁻¹ (2 * n - 1)))
        atTop atTop := by
  refine ⟨by norm_num, fun n q hn hq1 hq_le ↦ ?_, ?_⟩
  · have hb := deformedEulerInv_sub_partialSum_bounds (s := 1) (t := 1) (u := (3 / 2 : ℝ))
      (by omega) (by omega) (by omega) (by norm_num) (n := n) (by omega)
    simp only [Int.cast_one] at hb
    have h2n_eq : 2 * n = (2 * n - 1) + 1 := by omega
    have hf_pos : 0 < genFibFactorial (1 : ℝ) 1 (2 * n - 1) :=
      genFibFactorial_pos_of_disc_nonneg (by norm_num) (by norm_num) (2 * n - 1)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hg2n_gt : ((2 * n : ℕ) : ℝ) < genFib (1 : ℝ) 1 (2 * n) := by
      have hlt := lt_genFib_abs_of_six_le (s := 1) (t := 1) (by omega) (by omega) (by omega)
        (n := 2 * n) (by omega)
      have hcast := intCast_genFib (R := ℝ) 1 1 (2 * n)
      simpa [hcast] using
        (show (((2 * n : ℕ) : ℤ) : ℝ) < ((genFib 1 1 (2 * n) : ℤ) : ℝ) by exact_mod_cast hlt)
    have hq_lt_2n : (q : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : q < 2 * n)
    have hg2n_pos : 0 < genFib (1 : ℝ) 1 (2 * n) := lt_trans hq_pos (lt_trans hq_lt_2n hg2n_gt)
    set P : ℝ := (3 / 2 : ℝ) ^ ((2 * n - 1).choose 2) * genFibFactorial 1 1 (2 * n - 1) * (q : ℝ)
    have hP_pos : 0 < P := mul_pos (mul_pos (by positivity) hf_pos) hq_pos
    have hmul_hi := mul_lt_mul_of_pos_left hb.2.1 hP_pos
    have hsimp : P * (1 / ((3 / 2 : ℝ) ^ ((2 * n).choose 2) * genFibFactorial 1 1 (2 * n))) =
        (q : ℝ) / ((3 / 2 : ℝ) ^ (2 * n - 1) * genFib 1 1 (2 * n)) := by
      dsimp only [P]
      conv_lhs => rw [h2n_eq, choose_two_succ, pow_add, genFibFactorial_succ, ← h2n_eq]
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 3 / 2) _).ne', hf_pos.ne', hg2n_pos.ne']
    rw [hsimp] at hmul_hi
    have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * n - 1) := one_le_pow₀ (by norm_num)
    have hden_gt : (q : ℝ) < (3 / 2 : ℝ) ^ (2 * n - 1) * genFib 1 1 (2 * n) := by
      calc (q : ℝ) < genFib 1 1 (2 * n) := lt_trans hq_lt_2n hg2n_gt
        _ = 1 * genFib 1 1 (2 * n) := (one_mul _).symm
        _ ≤ (3 / 2 : ℝ) ^ (2 * n - 1) * genFib 1 1 (2 * n) :=
          mul_le_mul_of_nonneg_right hpow_ge1 hg2n_pos.le
    exact ⟨mul_pos hP_pos hb.1, lt_trans hmul_hi ((div_lt_one (by positivity)).mpr hden_gt)⟩
  · have hlim_geom : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ (2 * n - 1)) atTop atTop := by
      have hsub : Tendsto (fun n : ℕ ↦ 2 * n - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
      exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8 / 3)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)).comp hsub
    refine tendsto_atTop_mono' atTop ?_ hlim_geom
    filter_upwards [eventually_ge_atTop 4] with n hn
    set M : ℕ := 2 * n - 1
    have hM7 : 7 ≤ M := by dsimp only [M]; omega
    have hM_succ : M + 1 = 2 * n := by dsimp only [M]; omega
    have hb_pos := (deformedEulerInv_sub_partialSum_bounds (s := 1) (t := 1) (u := (3 / 2 : ℝ))
      (by omega) (by omega) (by omega) (by norm_num) (n := n) (by omega)).1
    have habs_b := (abs_deformedEuler_sub_partialSum_bounds (s := 1) (t := 1) (u := (3 / 2 : ℝ))
      (by omega) (by omega) (by omega) (by norm_num) (N := M) (by omega)).2.2.2.2.1
    simp only [Int.cast_one, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hM_succ]
      at hb_pos habs_b
    rw [abs_of_pos hb_pos] at habs_b
    have hfM_pos : 0 < genFibFactorial (1 : ℝ) 1 M :=
      genFibFactorial_pos_of_disc_nonneg (by norm_num) (by norm_num) M
    have hg2n_pos : 0 < genFib (1 : ℝ) 1 (2 * n) :=
      genFib_pos_of_disc_nonneg (by norm_num) (by norm_num) (by omega)
    have hmul_ge := mul_le_mul_of_nonneg_left habs_b
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (M.choose 2)) hfM_pos.le)
    have hval : (3 : ℝ) ^ (M.choose 2) * genFibFactorial 1 1 M *
          ((1 / 2) * (1 / ((3 / 2 : ℝ) ^ ((2 * n).choose 2) * genFibFactorial 1 1 (2 * n)))) =
        (1 / 2) * ((2 : ℝ) ^ ((M + 1).choose 2) / ((3 : ℝ) ^ M * genFib 1 1 (M + 1))) := by
      rw [← hM_succ, div_pow, choose_two_succ, pow_add (3 : ℝ), pow_add (2 : ℝ),
        genFibFactorial_succ]
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 3) _).ne',
        (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne', hfM_pos.ne',
        (hM_succ.symm ▸ hg2n_pos).ne']
    rw [hval] at hmul_ge
    have h2_pow : (16 : ℝ) ^ M ≤ (2 : ℝ) ^ ((M + 1).choose 2) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (four_mul_le_choose_two_succ hM7)
    have hden_le : (3 : ℝ) ^ M * genFib 1 1 (M + 1) ≤ 2 * (6 : ℝ) ^ M := by
      calc (3 : ℝ) ^ M * genFib 1 1 (M + 1)
          ≤ (3 : ℝ) ^ M * (2 : ℝ) ^ (M + 1) :=
            mul_le_mul_of_nonneg_left (genFib_one_one_le_two_pow (M + 1)) (by positivity)
        _ = 2 * ((3 : ℝ) ^ M * (2 : ℝ) ^ M) := by rw [pow_succ]; ring
        _ = 2 * (6 : ℝ) ^ M := by rw [← mul_pow]; norm_num
    have hrat_ge : (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ M ≤
        (1 / 2) * ((2 : ℝ) ^ ((M + 1).choose 2) / ((3 : ℝ) ^ M * genFib 1 1 (M + 1))) := by
      have hgM1_pos : 0 < genFib (1 : ℝ) 1 (M + 1) := by
        rw [hM_succ]; exact hg2n_pos
      have hbase : (1 / 2 : ℝ) * (8 / 3 : ℝ) ^ M ≤
          (2 : ℝ) ^ ((M + 1).choose 2) / ((3 : ℝ) ^ M * genFib 1 1 (M + 1)) := by
        calc (1 / 2 : ℝ) * (8 / 3 : ℝ) ^ M
            = (16 : ℝ) ^ M / (2 * (6 : ℝ) ^ M) := by
                rw [div_pow, show (16 : ℝ) = 2 * 8 by norm_num,
                  show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, mul_pow]
                field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) M).ne',
                  (pow_pos (by norm_num : (0 : ℝ) < 3) M).ne']
          _ ≤ (2 : ℝ) ^ ((M + 1).choose 2) / (2 * (6 : ℝ) ^ M) :=
                div_le_div_of_nonneg_right h2_pow (by positivity)
          _ ≤ (2 : ℝ) ^ ((M + 1).choose 2) / ((3 : ℝ) ^ M * genFib 1 1 (M + 1)) :=
                div_le_div_of_nonneg_left (by positivity)
                  (mul_pos (pow_pos (by norm_num) M) hgM1_pos) hden_le
      linarith
    have hmul_ge' : (1 / 2) * ((2 : ℝ) ^ ((M + 1).choose 2) /
          ((3 : ℝ) ^ M * genFib 1 1 (M + 1))) ≤
        (3 : ℝ) ^ (M.choose 2) * genFibFactorial 1 1 M *
          (deformedEulerInv 1 1 (3 / 2 : ℝ)⁻¹ -
            deformedEulerInvPartialSum 1 1 (3 / 2 : ℝ)⁻¹ (2 * n - 1)) := by
      simpa only [M] using hmul_ge
    linarith

end ProofStepCounterexamples

end Papers.arxiv_2406_15930
