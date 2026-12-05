module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2404_08415.DyckBridge
public import Papers.arxiv_2404_08415.ExplicitBounds
public import Papers.arxiv_2404_08415.TreeBijections

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Stretched-Exponential Asymptotics of Relaxed $k$-ary Trees (`arXiv:2404.08415`)

Completes Section 3.4 (`sec:proofmainresult`) and Theorem 1 (`theo:relaxedasymptotics`) of
Manosij Ghosh Dastidar and Michael Wallner, *Asymptotics of relaxed $k$-ary trees*
(`arXiv:2404.08415v1`), under standard Lean axioms:

1. Inductive lower bound `dyckRecurrenceD_ge_mul_max_tildeX` and diagonal bound
   `dyckRecurrenceD_mul_zero_lower` (`\eqref{eq:dknlowerbound}`, `main.tex:756--768`).
2. Truncation ratio lemma `dyckRecurrenceD_le_one_add_mul_dyckTruncD` (`\label{lem:chooseconst}`,
   `main.tex:822--848`) via backward path-weight monotonicity, binomial Chernoff bounds, and
   telescoping tail sums.
3. Inductive upper bound `dyckTruncD_le_mul_hatX` on the pathwise checkpoint-truncated recurrence
   and diagonal upper bound `dyckRecurrenceD_mul_zero_upper` (`main.tex:772--787`, `850`).
4. Theorem 1 (`isTheta_card_relaxedTreeIsoClass`, `exists_bounds_card_relaxedTreeIsoClass`,
`main.tex:121--128`) and the defining Airy-root / decaying-ODE
   characterization `airyLargestRoot_isLargestRoot_and_ode_unique`.

## Main declarations

- `dyckRecurrenceD_ge_mul_max_tildeX`, `dyckRecurrenceD_mul_zero_lower`: lower bound
  $d_{kn, 0} \ge C_1 k^{kn} \exp(3 a_1 (kn)^{1/3} / B) n^{(7k - 8)/6}$.
- `dyckRecurrenceD_le_one_add_mul_dyckTruncD`: Lemma `lem:chooseconst`, proving
  $d_{kn, 0} \le (1 + \varepsilon) \hat{d}_{kn, 0}$.
- `dyckTruncD_le_mul_hatX`, `dyckRecurrenceD_mul_zero_upper`: upper bound
  $d_{kn, 0} \le C_2 k^{kn} \exp(3 a_1 (kn)^{1/3} / B) n^{(7k - 8)/6}$.
- `isTheta_card_relaxedTreeIsoClass`, `exists_bounds_card_relaxedTreeIsoClass`,
  `airyLargestRoot_isLargestRoot_and_ode_unique`: Theorem 1 (`theo:relaxedasymptotics`).
-/

public section

open Filter
open scoped Asymptotics

namespace Papers.arxiv_2404_08415

/-! ### 1. Inductive Lower Bound on `dyckRecurrenceD` (`eq:dknlowerbound`) -/

/-- Global inductive lower bound (`main.tex:757--760`) on `dyckRecurrenceD`: there exist
`i₀ ≥ 2` and `C₀ > 0` such that `tildeS k i > 0` for all `i ≥ i₀` and
`C₀ * (∏ m ∈ Icc (i₀ + 1) i, tildeS k m) * max (tildeX k i j) 0 ≤ dyckRecurrenceD k i j`
for all `i ≥ i₀` and `j : ℕ` with `(k : ℤ) ∣ (i : ℤ) - (j : ℤ)`. -/
theorem dyckRecurrenceD_ge_mul_max_tildeX {k : ℕ} (hk : 2 ≤ k) :
    ∃ i₀ ≥ (2 : ℕ), ∃ C₀ > 0, (∀ i ≥ i₀, 0 < tildeS k i) ∧
      ∀ {i j : ℕ}, i₀ ≤ i → (k : ℤ) ∣ ((i : ℤ) - (j : ℤ)) →
        C₀ * (∏ m ∈ Finset.Icc (i₀ + 1) i, tildeS k m) * max (tildeX k i j) 0 ≤
          dyckRecurrenceD k i j := by
  obtain ⟨i₁, hi₁, hmax⟩ := max_tildeX_rec_le hk
  obtain ⟨i₂, hi₂, hnp⟩ := tildeX_nonpos_of_rpow_seven_twelfths_le hk
  obtain ⟨iS, hiS, _, _, _, _, hS_pos, _⟩ := exists_prod_tildeS_hatS_bounds hk
  let i₀ : ℕ := max i₁ (max i₂ (max iS 8))
  have hi₀_i1 : i₁ ≤ i₀ := le_max_left _ _
  have hi₀_i2 : i₂ ≤ i₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hi₀_iS : iS ≤ i₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi₀_8 : 8 ≤ i₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi₀_2 : 2 ≤ i₀ := by omega
  have hS_ge : ∀ i ≥ i₀, 0 < tildeS k i := fun i hi ↦ (hS_pos i (hi₀_iS.trans hi)).1
  let ratio : ℕ → ℝ := fun j ↦
    if (k : ℤ) ∣ ((i₀ : ℤ) - (j : ℤ)) then max (tildeX k i₀ j) 0 / dyckRecurrenceD k i₀ j else 0
  have hratio_nn : ∀ j, 0 ≤ ratio j := fun j ↦ by
    dsimp [ratio]
    split_ifs
    · exact div_nonneg (le_max_right _ _) (dyckRecurrenceD_nonneg hk i₀ j)
    · exact le_rfl
  let M₀ : ℝ := 1 + ∑ j ∈ Finset.range (i₀ + 1), ratio j
  have hM₀_ge1 : 1 ≤ M₀ := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (i₀ + 1), ratio j :=
      Finset.sum_nonneg fun j _ ↦ hratio_nn j
    dsimp [M₀]; linarith only [hsum_nn]
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀_ge1]
  let C₀ : ℝ := M₀⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.mpr hM₀_pos
  refine ⟨i₀, hi₀_2, C₀, hC₀_pos, hS_ge, ?_⟩
  intro i j hi hdvd
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d generalizing j with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_eq_empty (by omega : ¬ i₀ + 1 ≤ i₀),
      Finset.prod_empty, mul_one]
    rcases le_or_gt j i₀ with hji | hij
    · have hd_pos : 0 < dyckRecurrenceD k i₀ j := dyckRecurrenceD_pos_of_dvd hk hji hdvd
      have hle_sum : ratio j ≤ ∑ m ∈ Finset.range (i₀ + 1), ratio m :=
        Finset.single_le_sum (fun m _ ↦ hratio_nn m) (Finset.mem_range.mpr (by omega))
      have hle_M : max (tildeX k i₀ j) 0 / dyckRecurrenceD k i₀ j ≤ M₀ := by
        have hdvd0 : (k : ℤ) ∣ ((i₀ : ℤ) - (j : ℤ)) := by
          simpa only [Nat.add_zero] using hdvd
        have hrat : ratio j = max (tildeX k i₀ j) 0 / dyckRecurrenceD k i₀ j := by
          simp only [ratio, hdvd0, ↓reduceIte]
        dsimp [M₀]; linarith only [hle_sum, hrat]
      have hmul : max (tildeX k i₀ j) 0 ≤ M₀ * dyckRecurrenceD k i₀ j :=
        (div_le_iff₀ hd_pos).mp hle_M
      have hinv := mul_le_mul_of_nonneg_left hmul hC₀_pos.le
      have hcancel : C₀ * (M₀ * dyckRecurrenceD k i₀ j) = dyckRecurrenceD k i₀ j := by
        dsimp [C₀]; field_simp [hM₀_pos.ne']
      linarith only [hinv, hcancel]
    · have hi₀_rpow : (i₀ : ℝ) ^ (7 / 12 : ℝ) ≤ (j : ℝ) := by
        have h1 : (i₀ : ℝ) ^ (7 / 12 : ℝ) ≤ (i₀ : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ i₀))
            (by norm_num : (7 / 12 : ℝ) ≤ 1)
        exact h1.trans (by exact_mod_cast hij.le)
      have hnp0 := hnp hi₀_i2 hi₀_rpow
      rw [max_eq_right hnp0, mul_zero]
      exact dyckRecurrenceD_nonneg hk i₀ j
  | succ d ih =>
    have hdvd' : (k : ℤ) ∣ (((i₀ + d + 1 : ℕ) : ℤ) - (j : ℤ)) := by
      simpa only [Nat.add_assoc] using hdvd
    have hgoal_eq : i₀ + (d + 1) = i₀ + d + 1 := by omega
    rw [hgoal_eq]
    rcases le_or_gt j (i₀ + d + 1) with hji | hij
    · have hrec := hmax (by omega : i₁ ≤ i₀ + d + 1) (j := j)
      have hi_sub : (((i₀ + d + 1 : ℕ) : ℤ) - 1) = ((i₀ + d : ℕ) : ℤ) := by omega
      rw [hi_sub] at hrec
      have hP_pos : 0 < C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m :=
        mul_pos hC₀_pos (Finset.prod_pos fun m hm ↦
          hS_ge m (by rw [Finset.mem_Icc] at hm; omega))
      have hprod_eq : ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d + 1), tildeS k m =
          (∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m) * tildeS k (i₀ + d + 1) :=
        Finset.prod_Icc_succ_top (by omega : i₀ + 1 ≤ i₀ + d + 1) (tildeS k)
      have hstep_le := mul_le_mul_of_nonneg_left hrec hP_pos.le
      have hLHS_eq : C₀ * (∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d + 1), tildeS k m) *
            max (tildeX k ((i₀ + d + 1 : ℕ) : ℤ) j) 0 =
          (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m) *
            (max (tildeX k ((i₀ + d + 1 : ℕ) : ℤ) j) 0 * tildeS k (i₀ + d + 1)) := by
        rw [hprod_eq]; ring
      rw [hLHS_eq]
      have hup_le : (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m) *
            (dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) j *
              max (tildeX k ((i₀ + d : ℕ) : ℤ) ((j : ℤ) - 1)) 0) ≤
          if j = 0 then 0 else
            dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) j * dyckRecurrenceD k (i₀ + d) (j - 1) := by
        cases j with
        | zero => simp
        | succ j' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hU_nn : 0 ≤ dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) :=
            dyckWeightU_nonneg hk (by exact_mod_cast (by omega : 1 ≤ i₀ + d + 1))
              (by exact_mod_cast Nat.zero_le (j' + 1))
              (by exact_mod_cast (by omega : j' + 1 ≤ i₀ + d + 1 + k))
          have hdvd_up : (k : ℤ) ∣ (((i₀ + d : ℕ) : ℤ) - (j' : ℤ)) := by
            have heq : (((i₀ + d : ℕ) : ℤ) - (j' : ℤ)) =
                (((i₀ + d + 1 : ℕ) : ℤ) - ((j'.succ : ℕ) : ℤ)) := by push_cast; ring
            rw [heq]; exact hdvd'
          have hih := ih (by omega : i₀ ≤ i₀ + d) hdvd_up
          rw [show ((j'.succ : ℕ) : ℤ) - 1 = (j' : ℤ) by omega]
          calc (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m) *
                (dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) *
                  max (tildeX k ((i₀ + d : ℕ) : ℤ) j') 0)
              = dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) *
                  (C₀ * (∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m) *
                    max (tildeX k ((i₀ + d : ℕ) : ℤ) j') 0) := by ring
            _ ≤ dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) *
                  dyckRecurrenceD k (i₀ + d) j' :=
                mul_le_mul_of_nonneg_left hih hU_nn
      have hdn_le : (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m) *
            max (tildeX k ((i₀ + d : ℕ) : ℤ) ((j : ℤ) + k - 1)) 0 ≤
          dyckRecurrenceD k (i₀ + d) (j + k - 1) := by
        have hdvd_dn : (k : ℤ) ∣ (((i₀ + d : ℕ) : ℤ) - ((j + k - 1 : ℕ) : ℤ)) := by
          have hk1 : 1 ≤ j + k := by omega
          have heq : (((i₀ + d : ℕ) : ℤ) - ((j + k - 1 : ℕ) : ℤ)) =
              (((i₀ + d + 1 : ℕ) : ℤ) - (j : ℤ)) - (k : ℤ) := by
            rw [Nat.cast_sub hk1]; push_cast; ring
          rw [heq]
          exact dvd_sub hdvd' dvd_rfl
        have hih := ih (by omega : i₀ ≤ i₀ + d) hdvd_dn
        have hj_eq : ((j : ℤ) + k - 1) = ((j + k - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j + k)]; push_cast; ring
        rw [hj_eq]
        simpa only [mul_assoc] using hih
      rw [dyckRecurrenceD_succ]
      refine hstep_le.trans ?_
      rw [mul_add]
      have hup_le' : (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), tildeS k m) *
            (dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) j *
              max (tildeX k ((i₀ + d : ℕ) : ℤ) ((j : ℤ) - 1)) 0) ≤
          if j = 0 then 0 else
            dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) j * dyckRecurrenceD k (i₀ + d) (j - 1) := hup_le
      simpa only [Nat.cast_add, Nat.cast_one] using add_le_add hup_le' hdn_le
    · have hi_rpow : ((i₀ + d + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) ≤ (j : ℝ) := by
        have h1 : ((i₀ + d + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) ≤ ((i₀ + d + 1 : ℕ) : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ i₀ + d + 1)) (by norm_num : (7 / 12 : ℝ) ≤ 1)
        exact h1.trans (by exact_mod_cast hij.le)
      have hnp1 := hnp (by omega : i₂ ≤ i₀ + d + 1) hi_rpow
      rw [max_eq_right hnp1, mul_zero]
      exact dyckRecurrenceD_nonneg hk (i₀ + d + 1) j

/-- Diagonal lower bound (`\eqref{eq:dknlowerbound}`, `main.tex:763--767`): for every $k \ge 2$,
there exists $C_1 > 0$ such that for all $n \ge 1$,
$d_{kn, 0} \ge C_1 k^{kn} \exp(3 a_1 (kn)^{1/3} / B) n^{(7k - 8)/6}$. -/
theorem dyckRecurrenceD_mul_zero_lower {k : ℕ} (hk : 2 ≤ k) :
    ∃ C₁ > 0, ∀ n ≥ 1,
      C₁ * ((k : ℝ) ^ (k * n) *
          Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
          (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6)) ≤
        dyckRecurrenceD k (k * n) 0 := by
  obtain ⟨i₀, hi₀, C₀, hC₀_pos, hS_ge, hdyck⟩ := dyckRecurrenceD_ge_mul_max_tildeX hk
  obtain ⟨iS, hiS, c₁, hc₁_pos, _, _, hS_bnds, hprod_bnds⟩ := exists_prod_tildeS_hatS_bounds hk
  let iM : ℕ := max i₀ iS
  have hiM_i0 : i₀ ≤ iM := le_max_left _ _
  have hiM_iS : iS ≤ iM := le_max_right _ _
  obtain ⟨cAi, hcAi_pos, hAi_lin⟩ :=
    exists_airyAi_ge_linear_Icc (M := max 0 (airyLargestRoot + airyScaleB k)) (le_max_left _ _)
  have hB_pos : 0 < airyScaleB k := airyScaleB_pos hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_pref : ℝ := ∏ m ∈ Finset.Icc (i₀ + 1) iM, tildeS k m
  have hP_pref_pos : 0 < P_pref :=
    Finset.prod_pos fun m hm ↦ hS_ge m (by rw [Finset.mem_Icc] at hm; omega)
  let P_tail : ℝ := ∏ m ∈ Finset.Icc iS iM, tildeS k m
  have hP_tail_pos : 0 < P_tail :=
    Finset.prod_pos fun m hm ↦ (hS_bnds m (by rw [Finset.mem_Icc] at hm; omega)).1
  let C_asymp : ℝ :=
    C₀ * P_pref * (c₁ / P_tail) * (cAi * airyScaleB k * (k : ℝ) ^ ((7 * (k : ℝ) - 8) / 6))
  have hC_asymp_pos : 0 < C_asymp := by
    have hk_rpow : 0 < (k : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) := Real.rpow_pos_of_pos hk_pos _
    dsimp [C_asymp]; positivity
  let baseFn : ℕ → ℝ := fun n ↦
    (k : ℝ) ^ (k * n) *
      Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
      (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6)
  have hbase_pos : ∀ n ≥ 1, 0 < baseFn n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [baseFn]; positivity
  let M_tot : ℝ :=
    C_asymp⁻¹ + ∑ n ∈ Finset.Ico 1 (iM + 1), baseFn n / dyckRecurrenceD k (k * n) 0
  have hterm_nn : ∀ n, 0 ≤ baseFn n / dyckRecurrenceD k (k * n) 0 := fun n ↦
    div_nonneg (by dsimp [baseFn]; positivity) (dyckRecurrenceD_nonneg hk (k * n) 0)
  have hM_tot_pos : 0 < M_tot := by
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ico 1 (iM + 1), baseFn n / dyckRecurrenceD k (k * n) 0 :=
      Finset.sum_nonneg fun n _ ↦ hterm_nn n
    have hinv : 0 < C_asymp⁻¹ := inv_pos.mpr hC_asymp_pos
    dsimp [M_tot]; linarith only [hinv, hsum_nn]
  let C₁ : ℝ := M_tot⁻¹
  refine ⟨C₁, inv_pos.mpr hM_tot_pos, fun n hn ↦ ?_⟩
  change C₁ * baseFn n ≤ dyckRecurrenceD k (k * n) 0
  by_cases hn_lt : n < iM + 1
  · have hmem : n ∈ Finset.Ico 1 (iM + 1) := Finset.mem_Ico.mpr ⟨hn, hn_lt⟩
    have hle_sum : baseFn n / dyckRecurrenceD k (k * n) 0 ≤
        ∑ m ∈ Finset.Ico 1 (iM + 1), baseFn m / dyckRecurrenceD k (k * m) 0 :=
      Finset.single_le_sum (fun m _ ↦ hterm_nn m) hmem
    have hle_M : baseFn n / dyckRecurrenceD k (k * n) 0 ≤ M_tot := by
      have h0 : 0 ≤ C_asymp⁻¹ := (inv_pos.mpr hC_asymp_pos).le
      dsimp [M_tot]; linarith only [hle_sum, h0]
    have hd_pos : 0 < dyckRecurrenceD k (k * n) 0 := dyckRecurrenceD_mul_zero_pos hk n
    have hmul := (div_le_iff₀ hd_pos).mp hle_M
    have h1 := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hM_tot_pos).le
    have hcancel : C₁ * (M_tot * dyckRecurrenceD k (k * n) 0) = dyckRecurrenceD k (k * n) 0 := by
      dsimp [C₁]; field_simp [hM_tot_pos.ne']
    linarith only [h1, hcancel]
  · have hiM_le_n : iM + 1 ≤ n := by omega
    have hiM_le_kn : iM ≤ k * n := by nlinarith
    have hsplit1 : ∏ m ∈ Finset.Icc (i₀ + 1) (k * n), tildeS k m =
        P_pref * ∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m := by
      have hunion : Finset.Icc (i₀ + 1) (k * n) =
          Finset.Icc (i₀ + 1) iM ∪ Finset.Icc (iM + 1) (k * n) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc (i₀ + 1) iM) (Finset.Icc (iM + 1) (k * n)) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.prod_union hdisj]
    have hsplit2 : ∏ m ∈ Finset.Icc iS (k * n), tildeS k m =
        P_tail * ∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m := by
      have hunion : Finset.Icc iS (k * n) =
          Finset.Icc iS iM ∪ Finset.Icc (iM + 1) (k * n) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc iS iM) (Finset.Icc (iM + 1) (k * n)) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.prod_union hdisj]
    have hprod_lo := (hprod_bnds (k * n) (hiM_iS.trans hiM_le_kn)).1.1
    rw [hsplit2] at hprod_lo
    have htail_ge : (c₁ / P_tail) *
          ((k : ℝ) ^ (k * n) *
            Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)) ≤
        ∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hP_tail_pos]
      linarith only [hprod_lo]
    have hkn_pos : 0 < ((k * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hkn_ge1 : (1 : ℝ) ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ k * n)
    have ht_le1 : ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hkn_ge1 (by norm_num)
    have ht_pos : 0 < ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos hkn_pos _
    have hz_mem : airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ∈
        Set.Icc airyLargestRoot (max 0 (airyLargestRoot + airyScaleB k)) := by
      have hlo : 0 ≤ airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := by positivity
      have hhi : airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤ airyScaleB k := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht_le1 hB_pos.le
      have hhi' : airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤
          airyLargestRoot + airyScaleB k := by linarith only [hhi]
      exact ⟨by linarith only [hlo], hhi'.trans (le_max_right _ _)⟩
    have hX_lo : cAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤
        max (tildeX k (k * n) 0) 0 := by
      have hAi := hAi_lin _ hz_mem
      have heq : tildeX k (k * n) 0 =
          Real.airyAi (airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ)) := by
        rw [tildeX_eq_polyP hk (by exact_mod_cast (by nlinarith : 0 < k * n)) 0]
        have hP0 : ∀ t : ℝ, polyP k 0 0 t = 1 := fun t ↦ by rw [polyP_def]; ring
        simp only [Int.cast_zero, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, zero_add,
          mul_one, hP0, one_mul]
      have hlin : cAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤
          Real.airyAi (airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ)) := by
        have hsub : airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) -
            airyLargestRoot = airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := by ring
        rw [hsub] at hAi; linarith only [hAi]
      exact hlin.trans (heq ▸ le_max_left _ _)
    have hrpow_kn : ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6) *
          ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) =
        (k : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) * (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) := by
      rw [← Real.rpow_add hkn_pos, show (7 * (k : ℝ) - 6) / 6 + (-1 / 3 : ℝ) =
          (7 * (k : ℝ) - 8) / 6 by ring,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg n)]
    have hdyck_kn := hdyck (i := k * n) (j := 0) (hiM_i0.trans hiM_le_kn)
      ⟨n, by push_cast; ring⟩
    rw [hsplit1] at hdyck_kn
    have hprod_mul : C_asymp * baseFn n ≤
        C₀ * (P_pref * ∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m) *
          max (tildeX k (k * n) 0) 0 := by
      have htail_nn : 0 ≤ ∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m :=
        Finset.prod_nonneg fun m hm ↦ (hS_ge m (by rw [Finset.mem_Icc] at hm; omega)).le
      have h1 : (c₁ / P_tail) * ((k : ℝ) ^ (k * n) *
            Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)) *
            (cAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ)) ≤
          (∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m) * max (tildeX k (k * n) 0) 0 :=
        mul_le_mul htail_ge hX_lo (by positivity) htail_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₀_pos.le hP_pref_pos.le)
      have hEq : C₀ * P_pref * ((c₁ / P_tail) * ((k : ℝ) ^ (k * n) *
            Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)) *
            (cAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ))) =
          C_asymp * baseFn n := by
        dsimp [C_asymp, baseFn]
        calc C₀ * P_pref * ((c₁ / P_tail) * ((k : ℝ) ^ (k * n) *
              Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
              ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)) *
              (cAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ)))
            = C₀ * P_pref * (c₁ / P_tail) * (cAi * airyScaleB k *
                (((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6) *
                  ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ))) *
                ((k : ℝ) ^ (k * n) *
                  Real.exp
                    (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k)) := by
              ring
          _ = C₀ * P_pref * (c₁ / P_tail) * (cAi * airyScaleB k *
                ((k : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) * (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6))) *
                ((k : ℝ) ^ (k * n) *
                  Real.exp
                    (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k)) := by
              rw [hrpow_kn]
          _ = C_asymp * baseFn n := by dsimp [C_asymp, baseFn]; ring
      linarith only [h2, hEq, show C₀ * (P_pref * ∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m) *
          max (tildeX k (k * n) 0) 0 =
        C₀ * P_pref * ((∏ m ∈ Finset.Icc (iM + 1) (k * n), tildeS k m) *
          max (tildeX k (k * n) 0) 0) by ring]
    have hC₁_le : C₁ ≤ C_asymp := by
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 (iM + 1), baseFn m / dyckRecurrenceD k (k * m) 0 :=
        Finset.sum_nonneg fun m _ ↦ hterm_nn m
      have hM : C_asymp⁻¹ ≤ M_tot := by dsimp [M_tot]; linarith only [hsum_nn]
      simpa only [C₁, inv_inv] using inv_anti₀ (inv_pos.mpr hC_asymp_pos) hM
    exact (mul_le_mul_of_nonneg_right hC₁_le (hbase_pos n hn).le).trans
      (hprod_mul.trans hdyck_kn)

/-! ### 2. Truncation Ratio Lemma (`lem:chooseconst`) -/

private lemma nat_choose_le_cast_pow (M m : ℕ) : (Nat.choose M m : ℝ) ≤ (M : ℝ) ^ m := by
  have h1 : (Nat.choose M m : ℝ) ≤ (M : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m M
  have hm : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  exact h1.trans (div_le_self (by positivity) hm)

private lemma sum_Ico_inv_sq_le (I n : ℕ) (hI : 1 ≤ I) :
    ∑ x ∈ Finset.Ico (I + 1) n, 1 / (x : ℝ) ^ 2 ≤ 1 / (I : ℝ) := by
  rcases le_or_gt n (I + 1) with hle | hlt
  · rw [Finset.Ico_eq_empty (by omega : ¬ I + 1 < n), Finset.sum_empty]
    positivity
  · have hterm : ∀ x ∈ Finset.Ico (I + 1) n,
        1 / (x : ℝ) ^ 2 ≤ 1 / ((x : ℝ) - 1) - 1 / (x : ℝ) := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
      have hxm1 : 0 < (x : ℝ) - 1 := by linarith only [hx2]
      have hx0 : (0 : ℝ) < (x : ℝ) := by linarith only [hx2]
      have heq : 1 / ((x : ℝ) - 1) - 1 / (x : ℝ) = 1 / (((x : ℝ) - 1) * (x : ℝ)) := by
        field_simp [hxm1.ne', hx0.ne']; ring
      rw [heq, div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hxm1 hx0)]
      nlinarith only [hx0]
    have htele : ∀ m : ℕ,
        ∑ x ∈ Finset.Ico (I + 1) (I + 1 + m), (1 / ((x : ℝ) - 1) - 1 / (x : ℝ)) =
          1 / (I : ℝ) - 1 / (((I + m : ℕ) : ℝ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show I + 1 + (m + 1) = (I + 1 + m) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : I + 1 ≤ I + 1 + m), ih]
        have hsub : ((I + 1 + m : ℕ) : ℝ) - 1 = ((I + m : ℕ) : ℝ) := by push_cast; ring
        rw [hsub]; push_cast; ring
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlt.le
    have hsum_le := Finset.sum_le_sum hterm
    rw [hm, htele] at hsum_le
    have hnn : 0 ≤ 1 / (((I + m : ℕ) : ℝ)) := by positivity
    rw [hm]
    linarith only [hsum_le, hnn]

/-- **Lemma (`\label{lem:chooseconst}`, `main.tex:822--848`)**: for every $k \ge 2$ and every
$\varepsilon > 0$, there exists an integer cutoff $I > 0$ such that
$d_{kn, 0} \le (1 + \varepsilon) \hat{d}_{kn, 0}$ for all $n > 0$. -/
theorem dyckRecurrenceD_le_one_add_mul_dyckTruncD {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : ℕ, 0 < I ∧ ∀ n : ℕ, 0 < n →
      dyckRecurrenceD k (k * n) 0 ≤ (1 + ε) * dyckTruncD k I (k * n) 0 := by
  obtain ⟨C₁, hC₁_pos, hlo⟩ := dyckRecurrenceD_mul_zero_lower hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < airyScaleB k := airyScaleB_pos hk
  have ha1_neg : airyLargestRoot < 0 := airyLargestRoot_neg
  let δ : ℝ := ε / (1 + ε)
  have hδ_pos : 0 < δ := div_pos hε (by linarith only [hε])
  let α : ℝ := -3 * airyLargestRoot * (k : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k
  have hα_pos : 0 < α := by
    have h1 : 0 < -3 * airyLargestRoot := by linarith only [ha1_neg]
    dsimp [α]; positivity
  let P : ℕ := 2 * (k + 2)
  let C_b : ℝ :=
    ((k : ℝ) + 1) * (2 * (k : ℝ)) ^ (k - 2) / C₁ *
      ((P.factorial : ℝ) * (4 : ℝ) ^ P)
  have hC_b_pos : 0 < C_b := by dsimp [C_b]; positivity
  let I : ℕ := max 1 (max ((Nat.ceil (4 * α) + 1) ^ 6) (Nat.ceil (C_b / δ) + 1))
  have hI_pos : 0 < I := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hI_pow6 : (Nat.ceil (4 * α) + 1) ^ 6 ≤ I :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hI_Cb : C_b / (I : ℝ) ≤ δ := by
    have h1 : C_b / δ < (I : ℝ) := by
      have hceil : C_b / δ ≤ (Nat.ceil (C_b / δ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (C_b / δ) + 1 ≤ I := (le_max_right _ _).trans (le_max_right _ _)
      have h3 : (Nat.ceil (C_b / δ) : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast h2
      linarith only [hceil, h3]
    have hI_r : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI_pos
    rw [div_le_iff₀ hI_r]
    have h1' := (div_lt_iff₀ hδ_pos).mp h1
    linarith only [h1']
  refine ⟨I, hI_pos, fun n hn ↦ ?_⟩
  rcases le_or_gt n I with hnI | hIn
  · rw [dyckTruncD_eq_of_le hk hnI]
    have hd_nn : 0 ≤ dyckRecurrenceD k (k * n) 0 := dyckRecurrenceD_nonneg hk (k * n) 0
    nlinarith only [hd_nn, hε]
  · have hsub_sum := dyckRecurrenceD_sub_dyckTruncD_le_sum hk I n
    have hterm_bound : ∀ x ∈ Finset.Ico (I + 1) n,
        (∑ y ∈ (Finset.Icc 1 x).filter (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ)),
          dyckRecurrenceD k (k * x) (k * y) * backwardPathWeightP k n (k * x) (k * y)) ≤
        (C_b / (x : ℝ) ^ 2) * dyckRecurrenceD k (k * n) 0 := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
      have hx_le_n : x ≤ n := by omega
      have hx6 : 4 * α ≤ (x : ℝ) ^ (1 / 6 : ℝ) := by
        have hceil : 4 * α < ((Nat.ceil (4 * α) + 1 : ℕ) : ℝ) := by
          push_cast; linarith only [Nat.le_ceil (4 * α)]
        have hpow : (4 * α) ^ 6 ≤ (x : ℝ) := by
          have hp := pow_le_pow_left₀ (by positivity) hceil.le 6
          have hx_pow : ((Nat.ceil (4 * α) + 1 : ℕ) ^ 6 : ℝ) ≤ (x : ℝ) := by
            exact_mod_cast hI_pow6.trans (by omega : I ≤ x)
          exact hp.trans (by simpa using hx_pow)
        have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
        have hlhs : ((4 * α) ^ 6) ^ (1 / 6 : ℝ) = 4 * α := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        linarith only [hr, hlhs]
      have hexp_cmp : α * (x : ℝ) ^ (1 / 3 : ℝ) - (x : ℝ) ^ (1 / 2 : ℝ) / 2 ≤
          -(x : ℝ) ^ (1 / 2 : ℝ) / 4 := by
        have h13_16 : (x : ℝ) ^ (1 / 6 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_right hx6 (Real.rpow_nonneg hx_pos.le (1 / 3 : ℝ))
        linarith only [hmul, h13_16]
      have hexp_tail : Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 4) ≤
          ((P.factorial : ℝ) * (4 : ℝ) ^ P) / (x : ℝ) ^ (k + 2) := by
        have hu_nn : 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ) / 4 := by positivity
        have hpow_exp := Real.pow_div_factorial_le_exp ((x : ℝ) ^ (1 / 2 : ℝ) / 4) hu_nn P
        have hP_pow : ((x : ℝ) ^ (1 / 2 : ℝ) / 4) ^ P =
            (x : ℝ) ^ (k + 2) / (4 : ℝ) ^ P := by
          rw [div_pow, ← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) P,
            ← Real.rpow_mul hx_pos.le,
            show (1 / 2 : ℝ) * (P : ℝ) = ((k + 2 : ℕ) : ℝ) by dsimp [P]; push_cast; ring,
            Real.rpow_natCast]
        rw [hP_pow] at hpow_exp
        have hfact_pos : 0 < (P.factorial : ℝ) := by positivity
        have h4P_pos : 0 < (4 : ℝ) ^ P := by positivity
        have hxp_pos : 0 < (x : ℝ) ^ (k + 2) := by positivity
        have hinv := inv_anti₀ (div_pos (div_pos hxp_pos h4P_pos) hfact_pos) hpow_exp
        rw [← Real.exp_neg, show -((x : ℝ) ^ (1 / 2 : ℝ) / 4) = -(x : ℝ) ^ (1 / 2 : ℝ) / 4 by ring]
          at hinv
        have hlhs_eq : ((x : ℝ) ^ (k + 2) / (4 : ℝ) ^ P / (P.factorial : ℝ))⁻¹ =
            ((P.factorial : ℝ) * (4 : ℝ) ^ P) / (x : ℝ) ^ (k + 2) := by
          field_simp [hxp_pos.ne', h4P_pos.ne', hfact_pos.ne']
        exact hinv.trans_eq hlhs_eq
      have hpt : ∀ y ∈ (Finset.Icc 1 x).filter (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ)),
          dyckRecurrenceD k (k * x) (k * y) * backwardPathWeightP k n (k * x) (k * y) ≤
            (C_b / (x : ℝ) ^ 3) * dyckRecurrenceD k (k * n) 0 := fun y hy ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hy
        have hy_le : y ≤ x := hy.1.2
        have hbp := backwardPathWeightP_mul_le_succ_mul_zero hk hx_le_n hy_le
        have hdp := dyckRecurrenceD_mul_backwardPathWeightP_le hk hx_le_n
        have hkx_pos : 0 < dyckRecurrenceD k (k * x) 0 := dyckRecurrenceD_mul_zero_pos hk x
        have hP_le : backwardPathWeightP k n (k * x) (k * y) ≤
            ((k * y : ℝ) + 1) * (dyckRecurrenceD k (k * n) 0 / dyckRecurrenceD k (k * x) 0) := by
          have h1 : backwardPathWeightP k n (k * x) 0 ≤
              dyckRecurrenceD k (k * n) 0 / dyckRecurrenceD k (k * x) 0 :=
            (le_div_iff₀ hkx_pos).mpr (by rw [mul_comm]; exact hdp)
          exact hbp.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        have hcomb1 : dyckRecurrenceD k (k * x) (k * y) * backwardPathWeightP k n (k * x) (k * y) ≤
            (((k * y : ℝ) + 1) * dyckRecurrenceD k (k * x) (k * y) /
              dyckRecurrenceD k (k * x) 0) * dyckRecurrenceD k (k * n) 0 := by
          have h1 := mul_le_mul_of_nonneg_left hP_le (dyckRecurrenceD_nonneg hk (k * x) (k * y))
          exact h1.trans_eq (by ring)
        have hky_le : (k * y : ℝ) + 1 ≤ ((k : ℝ) + 1) * (x : ℝ) := by
          have hyx : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hy_le
          nlinarith only [hyx, hx1, hk_pos]
        have hch_arg : (k - 1) * x + y + (k - 2) ≤ 2 * k * x := by
          have hx_ge1 : 1 ≤ x := by omega
          have h1 : (k - 1) * x + y + (k - 2) ≤ (k - 1) * x + x + k := by omega
          have h2 : (k - 1) * x + x = k * x := by
            calc (k - 1) * x + x = ((k - 1) + 1) * x := by ring
              _ = k * x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
          have h3 : k ≤ k * x := Nat.le_mul_of_pos_right k hx_ge1
          calc (k - 1) * x + y + (k - 2) ≤ (k - 1) * x + x + k := h1
            _ = k * x + k := by rw [h2]
            _ ≤ k * x + k * x := Nat.add_le_add_left h3 _
            _ = 2 * k * x := by ring
        have hch_le : (Nat.choose ((k - 1) * x + y + (k - 2)) (k - 2) : ℝ) ≤
            (2 * (k : ℝ)) ^ (k - 2) * (x : ℝ) ^ (k - 2) := by
          have h1 := nat_choose_le_cast_pow ((k - 1) * x + y + (k - 2)) (k - 2)
          have h2 : (((k - 1) * x + y + (k - 2) : ℕ) : ℝ) ≤ 2 * (k : ℝ) * (x : ℝ) := by
            exact_mod_cast hch_arg
          have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 (k - 2)
          rw [mul_pow] at h3
          exact h1.trans h3
        have hd_xy := dyckRecurrenceD_mul_le_choose_mul_pow_mul_choose hk hy_le
        have hch_exp := binomial_chernoff_le_exp hk (by omega : 1 ≤ x) hy_le
        have hy2_le : -(y : ℝ) ^ 2 / (2 * (x : ℝ)) ≤ -(x : ℝ) ^ (1 / 2 : ℝ) / 2 := by
          have hy_sq : (x : ℝ) ^ (3 / 2 : ℝ) ≤ (y : ℝ) ^ 2 := by
            have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hx_pos.le _) hy.2.le 2
            have h2 : ((x : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (x : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]; norm_num
            linarith only [h1, h2]
          have hmul_x : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) = (x : ℝ) ^ (3 / 2 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (x : ℝ)]
            rw [← Real.rpow_add hx_pos]; norm_num
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [hy_sq, hmul_x, hx_pos]
        have hlo_x := hlo x (by omega : 1 ≤ x)
        have hexp_lo_pos : 0 < Real.exp
            (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) :=
          Real.exp_pos _
        have hxp_ge1 : 1 ≤ (x : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          exact Real.one_le_rpow hx1 (by linarith only [hk2])
        have hkx_pow_pos : (0 : ℝ) < (k : ℝ) ^ (k * x) := pow_pos hk_pos _
        have hC₁_xp_pos : 0 < C₁ * (k : ℝ) ^ (k * x) *
            Real.exp (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) := by
          positivity
        have hlo_x' : C₁ * (k : ℝ) ^ (k * x) *
            Real.exp (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) ≤
            dyckRecurrenceD k (k * x) 0 := by
          have hmul1 : (k : ℝ) ^ (k * x) *
                Real.exp (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) ≤
              (k : ℝ) ^ (k * x) *
                Real.exp (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
                (x : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) :=
            le_mul_of_one_le_right (mul_nonneg hkx_pow_pos.le hexp_lo_pos.le) hxp_ge1
          calc C₁ * (k : ℝ) ^ (k * x) *
                Real.exp
                  (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k)
              = C₁ * ((k : ℝ) ^ (k * x) *
                  Real.exp
                    (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k)) := by
                  ring
            _ ≤ C₁ * ((k : ℝ) ^ (k * x) *
                  Real.exp
                    (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
                  (x : ℝ) ^ ((7 * (k : ℝ) - 8) / 6)) :=
                mul_le_mul_of_nonneg_left hmul1 hC₁_pos.le
            _ ≤ dyckRecurrenceD k (k * x) 0 := hlo_x
        have hratio_d : dyckRecurrenceD k (k * x) (k * y) / dyckRecurrenceD k (k * x) 0 ≤
            ((2 * (k : ℝ)) ^ (k - 2) / C₁) * (x : ℝ) ^ (k - 2) *
              Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 4) := by
          have hexp_neg_eq :
              (Real.exp (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k))⁻¹ =
              Real.exp (α * (x : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [← Real.exp_neg]; congr 1
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg x)]
            dsimp [α]; ring
          have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith only [this]
          have hdiv1 : dyckRecurrenceD k (k * x) (k * y) / dyckRecurrenceD k (k * x) 0 ≤
              ((Nat.choose ((k - 1) * x + y + (k - 2)) (k - 2) : ℝ) *
                ((k : ℝ) - 1) ^ ((k - 1) * x + y) * (Nat.choose (k * x) (x - y) : ℝ)) /
              (C₁ * (k : ℝ) ^ (k * x) *
                Real.exp (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k)) :=
            div_le_div₀ (by positivity) hd_xy hC₁_xp_pos hlo_x'
          have hdiv2 : ((Nat.choose ((k - 1) * x + y + (k - 2)) (k - 2) : ℝ) *
                ((k : ℝ) - 1) ^ ((k - 1) * x + y) * (Nat.choose (k * x) (x - y) : ℝ)) /
              (C₁ * (k : ℝ) ^ (k * x) *
                Real.exp (3 * airyLargestRoot * ((k * x : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k)) =
              ((Nat.choose ((k - 1) * x + y + (k - 2)) (k - 2) : ℝ) / C₁) *
                (((k : ℝ) - 1) ^ ((k - 1) * x + y) / (k : ℝ) ^ (k * x) *
                  (Nat.choose (k * x) (x - y) : ℝ)) *
                Real.exp (α * (x : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [← hexp_neg_eq]
            field_simp [hC₁_pos.ne', hkx_pow_pos.ne', hexp_lo_pos.ne']
          have h3 : ((Nat.choose ((k - 1) * x + y + (k - 2)) (k - 2) : ℝ) / C₁) *
                (((k : ℝ) - 1) ^ ((k - 1) * x + y) / (k : ℝ) ^ (k * x) *
                  (Nat.choose (k * x) (x - y) : ℝ)) *
                Real.exp (α * (x : ℝ) ^ (1 / 3 : ℝ)) ≤
              ((2 * (k : ℝ)) ^ (k - 2) * (x : ℝ) ^ (k - 2) / C₁) *
                Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 2) *
                Real.exp (α * (x : ℝ) ^ (1 / 3 : ℝ)) := by
            have hm1 := mul_le_mul (div_le_div_of_nonneg_right hch_le hC₁_pos.le)
              (hch_exp.trans (Real.exp_le_exp.mpr hy2_le)) (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le
          have h4 : Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 2) * Real.exp (α * (x : ℝ) ^ (1 / 3 : ℝ)) ≤
              Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 4) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith only [hexp_cmp])
          calc dyckRecurrenceD k (k * x) (k * y) / dyckRecurrenceD k (k * x) 0
              ≤ ((2 * (k : ℝ)) ^ (k - 2) * (x : ℝ) ^ (k - 2) / C₁) *
                  (Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 2) *
                    Real.exp (α * (x : ℝ) ^ (1 / 3 : ℝ))) :=
                (hdiv1.trans_eq hdiv2).trans (h3.trans_eq (by ring))
            _ ≤ ((2 * (k : ℝ)) ^ (k - 2) * (x : ℝ) ^ (k - 2) / C₁) *
                  Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = ((2 * (k : ℝ)) ^ (k - 2) / C₁) * (x : ℝ) ^ (k - 2) *
                  Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ) / 4) := by ring
        have hcoeff_le : ((k * y : ℝ) + 1) * dyckRecurrenceD k (k * x) (k * y) /
              dyckRecurrenceD k (k * x) 0 ≤ C_b / (x : ℝ) ^ 3 := by
          have h1 : ((k * y : ℝ) + 1) *
                (dyckRecurrenceD k (k * x) (k * y) / dyckRecurrenceD k (k * x) 0) ≤
              (((k : ℝ) + 1) * (x : ℝ)) *
                (((2 * (k : ℝ)) ^ (k - 2) / C₁) * (x : ℝ) ^ (k - 2) *
                  (((P.factorial : ℝ) * (4 : ℝ) ^ P) / (x : ℝ) ^ (k + 2))) :=
            mul_le_mul hky_le
              (hratio_d.trans (mul_le_mul_of_nonneg_left hexp_tail (by positivity)))
              (div_nonneg (dyckRecurrenceD_nonneg hk (k * x) (k * y)) hkx_pos.le) (by positivity)
          have hpow_simp : (x : ℝ) * (x : ℝ) ^ (k - 2) / (x : ℝ) ^ (k + 2) = 1 / (x : ℝ) ^ 3 := by
            have hpow_k2 : (x : ℝ) ^ (k + 2) = (x : ℝ) ^ (k - 2) * (x : ℝ) * (x : ℝ) ^ 3 := by
              have hk_eq : k + 2 = (k - 2) + 1 + 3 := by omega
              rw [hk_eq, pow_add, pow_add, pow_one]
            rw [hpow_k2]
            field_simp [hx_pos.ne']
          have h2 : (((k : ℝ) + 1) * (x : ℝ)) *
                (((2 * (k : ℝ)) ^ (k - 2) / C₁) * (x : ℝ) ^ (k - 2) *
                  (((P.factorial : ℝ) * (4 : ℝ) ^ P) / (x : ℝ) ^ (k + 2))) = C_b / (x : ℝ) ^ 3 := by
            calc (((k : ℝ) + 1) * (x : ℝ)) *
                  (((2 * (k : ℝ)) ^ (k - 2) / C₁) * (x : ℝ) ^ (k - 2) *
                    (((P.factorial : ℝ) * (4 : ℝ) ^ P) / (x : ℝ) ^ (k + 2)))
                = C_b * ((x : ℝ) * (x : ℝ) ^ (k - 2) / (x : ℝ) ^ (k + 2)) := by
                  dsimp [C_b]; ring
              _ = C_b / (x : ℝ) ^ 3 := by rw [hpow_simp, mul_one_div]
          calc ((k * y : ℝ) + 1) * dyckRecurrenceD k (k * x) (k * y) /
                dyckRecurrenceD k (k * x) 0
              = ((k * y : ℝ) + 1) *
                  (dyckRecurrenceD k (k * x) (k * y) / dyckRecurrenceD k (k * x) 0) := by ring
            _ ≤ C_b / (x : ℝ) ^ 3 := h1.trans_eq h2
        exact hcomb1.trans
          (mul_le_mul_of_nonneg_right hcoeff_le (dyckRecurrenceD_nonneg hk (k * n) 0))
      have hcard_le : (((Finset.Icc 1 x).filter
          (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ))).card : ℝ) ≤ (x : ℝ) := by
        have h1 : ((Finset.Icc 1 x).filter
            (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ))).card ≤ (Finset.Icc 1 x).card :=
          Finset.card_filter_le _ _
        have h2 : (Finset.Icc 1 x).card = x := by simp [Nat.card_Icc]
        exact_mod_cast h2 ▸ h1
      have hsum_y := Finset.sum_le_sum hpt
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_y
      have h3 : (((Finset.Icc 1 x).filter
            (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ))).card : ℝ) *
            ((C_b / (x : ℝ) ^ 3) * dyckRecurrenceD k (k * n) 0) ≤
          (x : ℝ) * ((C_b / (x : ℝ) ^ 3) * dyckRecurrenceD k (k * n) 0) :=
        mul_le_mul_of_nonneg_right hcard_le
          (mul_nonneg (by positivity) (dyckRecurrenceD_nonneg hk (k * n) 0))
      have h4 : (x : ℝ) * ((C_b / (x : ℝ) ^ 3) * dyckRecurrenceD k (k * n) 0) =
          (C_b / (x : ℝ) ^ 2) * dyckRecurrenceD k (k * n) 0 := by
        field_simp [hx_pos.ne']
      exact hsum_y.trans (h3.trans_eq h4)
    have hsum_x : dyckRecurrenceD k (k * n) 0 - dyckTruncD k I (k * n) 0 ≤
        δ * dyckRecurrenceD k (k * n) 0 := by
      have h1 := hsub_sum.trans (Finset.sum_le_sum hterm_bound)
      have h2 : ∑ x ∈ Finset.Ico (I + 1) n, (C_b / (x : ℝ) ^ 2) * dyckRecurrenceD k (k * n) 0 =
          (C_b * ∑ x ∈ Finset.Ico (I + 1) n, 1 / (x : ℝ) ^ 2) * dyckRecurrenceD k (k * n) 0 := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
      have h3 : C_b * ∑ x ∈ Finset.Ico (I + 1) n, 1 / (x : ℝ) ^ 2 ≤ δ := by
        have hs := mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le I n hI_pos) hC_b_pos.le
        rw [mul_one_div] at hs
        exact hs.trans hI_Cb
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (dyckRecurrenceD_nonneg hk (k * n) 0))
    have h1mδ : (1 - δ) * dyckRecurrenceD k (k * n) 0 ≤ dyckTruncD k I (k * n) 0 := by
      linarith only [hsum_x]
    have hinv : (1 + ε) * (1 - δ) = 1 := by
      dsimp [δ]; field_simp [(by linarith only [hε] : 1 + ε ≠ 0)]; ring
    have hmul := mul_le_mul_of_nonneg_left h1mδ (by linarith only [hε] : 0 ≤ 1 + ε)
    have hlhs : (1 + ε) * ((1 - δ) * dyckRecurrenceD k (k * n) 0) =
        dyckRecurrenceD k (k * n) 0 := by
      rw [← mul_assoc, hinv, one_mul]
    linarith only [hmul, hlhs]

/-! ### 3. Inductive Upper Bound on `dyckTruncD` and Theorem 1 (`theo:relaxedasymptotics`) -/

/-- Global inductive upper bound (`main.tex:772--787`) on `dyckTruncD`: for fixed
$\eta > \frac{(k + 2)^2}{72 (k - 1)^2}$ and any cutoff $I \ge 1$, once $i_0$ exceeds the
validity thresholds of `hatX_rec_ge`, `hatX_pos`, `hatS_pos`, $k (I + 1)$, and the
$(3/4)$-vs-$(4/5)$ altitude crossing point, there exists $C_0 > 0$ such that
$\hat{d}_{i, j} \le C_0 (\prod_{m = i_0 + 1}^i \hat{s}_m) \hat{X}_{k, \eta, i, j}$
for all $i \ge i_0$ and all $j : \mathbb{N}$. -/
theorem dyckTruncD_le_mul_hatX {k : ℕ} (hk : 2 ≤ k) {η : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η) (I : ℕ) :
    ∃ i₀ ≥ k * (I + 1), ∃ C₀ > 0, (∀ i ≥ i₀, 0 < hatS k i) ∧
      ∀ {i j : ℕ}, i₀ ≤ i →
        dyckTruncD k I i j ≤
          C₀ * (∏ m ∈ Finset.Icc (i₀ + 1) i, hatS k m) * hatX k η i j := by
  obtain ⟨i₁, hi₁, hrec⟩ := hatX_rec_ge hk hη (by norm_num : (0 : ℝ) < 1 / 5)
  obtain ⟨i₂, hi₂, hX_pos⟩ := hatX_pos hk hη
  obtain ⟨iS, hiS, _, _, _, _, hS_pos, _⟩ := exists_prod_tildeS_hatS_bounds hk
  let i_alt : ℕ := max 1 ((Nat.ceil (2 * (k : ℝ)) + 1) ^ 20)
  let i₀ : ℕ := max (k * (I + 1)) (max i₁ (max i₂ (max iS (max i_alt 2))))
  have hi₀_kI : k * (I + 1) ≤ i₀ := le_max_left _ _
  have hi₀_i1 : i₁ ≤ i₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hi₀_i2 : i₂ ≤ i₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi₀_iS : iS ≤ i₀ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hi₀_alt : i_alt ≤ i₀ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hi₀_2 : 2 ≤ i₀ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hS_ge : ∀ i ≥ i₀, 0 < hatS k i := fun i hi ↦ (hS_pos i (hi₀_iS.trans hi)).2
  have halt_rpow : ∀ {i j : ℕ}, i₀ ≤ i → dyckTruncD k I i j ≠ 0 →
      (j : ℝ) ≤ (i : ℝ) ^ (1 - (1 / 5 : ℝ)) := fun {i j} hi hne ↦ by
    have halt := dyckTruncD_altitude_le_of_ne_zero hk (hi₀_kI.trans hi) hne
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
    have hdiv_le : ((i / k : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.div_le_self i k
    have h34_le : ((i / k : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by norm_num)
    have h1_le : (1 : ℝ) ≤ (i : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hi1 (by norm_num)
    have h2k_le : 2 * (k : ℝ) ≤ (i : ℝ) ^ (1 / 20 : ℝ) := by
      have hceil : 2 * (k : ℝ) ≤ ((Nat.ceil (2 * (k : ℝ)) + 1 : ℕ) : ℝ) := by
        push_cast; linarith only [Nat.le_ceil (2 * (k : ℝ))]
      have hpow20 : (2 * (k : ℝ)) ^ 20 ≤ (i : ℝ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hceil 20
        have h2 : ((Nat.ceil (2 * (k : ℝ)) + 1 : ℕ) ^ 20 : ℝ) ≤ (i : ℝ) := by
          exact_mod_cast (le_max_right _ _ : _ ≤ i_alt).trans (hi₀_alt.trans hi)
        exact h1.trans (by simpa using h2)
      have hr := Real.rpow_le_rpow (by positivity) hpow20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      have hlhs : ((2 * (k : ℝ)) ^ 20) ^ (1 / 20 : ℝ) = 2 * (k : ℝ) := by
        rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity)]; norm_num
      linarith only [hr, hlhs]
    have hprod_rpow : (i : ℝ) ^ (1 / 20 : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) =
        (i : ℝ) ^ (1 - (1 / 5 : ℝ)) := by
      rw [← Real.rpow_add hi_pos]; norm_num
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (j : ℝ) ≤ (k : ℝ) * ((i / k : ℕ) : ℝ) ^ (3 / 4 : ℝ) + (k : ℝ) := halt
      _ ≤ (k : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) + (k : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) := by
          nlinarith only [h34_le, h1_le, hk_nn]
      _ = (2 * (k : ℝ)) * (i : ℝ) ^ (3 / 4 : ℝ) := by ring
      _ ≤ (i : ℝ) ^ (1 / 20 : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h2k_le (Real.rpow_nonneg hi_pos.le _)
      _ = (i : ℝ) ^ (1 - (1 / 5 : ℝ)) := hprod_rpow
  let C₀ : ℝ := 1 + ∑ j ∈ Finset.range (i₀ + 1), dyckTruncD k I i₀ j / hatX k η i₀ j
  have hratio_nn : ∀ j, 0 ≤ dyckTruncD k I i₀ j / hatX k η i₀ j := fun j ↦
    div_nonneg (dyckTruncD_nonneg hk I i₀ j) (hX_pos hi₀_i2 j).le
  have hC₀_pos : 0 < C₀ := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (i₀ + 1), dyckTruncD k I i₀ j / hatX k η i₀ j :=
      Finset.sum_nonneg fun j _ ↦ hratio_nn j
    dsimp [C₀]; linarith only [hsum_nn]
  refine ⟨i₀, hi₀_kI, C₀, hC₀_pos, hS_ge, ?_⟩
  intro i j hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d generalizing j with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_eq_empty (by omega : ¬ i₀ + 1 ≤ i₀),
      Finset.prod_empty, mul_one]
    rcases le_or_gt j i₀ with hji | hij
    · have hle_sum : dyckTruncD k I i₀ j / hatX k η i₀ j ≤
          ∑ m ∈ Finset.range (i₀ + 1), dyckTruncD k I i₀ m / hatX k η i₀ m :=
        Finset.single_le_sum (fun m _ ↦ hratio_nn m) (Finset.mem_range.mpr (by omega))
      have hle_C : dyckTruncD k I i₀ j / hatX k η i₀ j ≤ C₀ := by
        dsimp [C₀]; linarith only [hle_sum]
      exact (div_le_iff₀ (hX_pos hi₀_i2 j)).mp hle_C
    · rw [dyckTruncD_eq_zero_of_lt hij]
      exact mul_nonneg hC₀_pos.le (hX_pos hi₀_i2 j).le
  | succ d ih =>
    have hgoal_eq : i₀ + (d + 1) = i₀ + d + 1 := by omega
    rw [hgoal_eq]
    have hP_pos : 0 < C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), hatS k m :=
      mul_pos hC₀_pos (Finset.prod_pos fun m hm ↦
        hS_ge m (by rw [Finset.mem_Icc] at hm; omega))
    have hprod_eq : ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d + 1), hatS k m =
        (∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), hatS k m) * hatS k (i₀ + d + 1) :=
      Finset.prod_Icc_succ_top (by omega : i₀ + 1 ≤ i₀ + d + 1) (hatS k)
    by_cases hzero : dyckTruncD k I (i₀ + d + 1) j = 0
    · rw [hzero]
      have hX_succ_pos := hX_pos (by omega : i₂ ≤ i₀ + d + 1) j
      have hS_succ_pos := hS_ge (i₀ + d + 1) (by omega)
      have hLHS_pos : 0 < C₀ * (∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d + 1), hatS k m) *
          hatX k η (i₀ + d + 1) j := by
        rw [hprod_eq, ← mul_assoc]
        exact mul_pos (mul_pos hP_pos hS_succ_pos) hX_succ_pos
      exact hLHS_pos.le
    · have hnotbad : ¬ isBadCheckpoint k I (i₀ + d + 1) j := fun hbad ↦
        hzero (dyckTruncD_of_isBadCheckpoint hbad)
      have hji : j ≤ i₀ + d + 1 := by
        by_contra! hij; exact hzero (dyckTruncD_eq_zero_of_lt hij)
      have hj_rpow := halt_rpow (by omega : i₀ ≤ i₀ + d + 1) hzero
      have hrec_ij := hrec (by omega : i₁ ≤ i₀ + d + 1) hj_rpow
      have hi_sub : (((i₀ + d + 1 : ℕ) : ℤ) - 1) = ((i₀ + d : ℕ) : ℤ) := by omega
      rw [hi_sub] at hrec_ij
      have hup_le : (if j = 0 then 0 else
            dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) j * dyckTruncD k I (i₀ + d) (j - 1)) ≤
          (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), hatS k m) *
            (dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) j *
              hatX k η ((i₀ + d : ℕ) : ℤ) ((j : ℤ) - 1)) := by
        cases j with
        | zero => simp
        | succ j' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hU_nn : 0 ≤ dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) :=
            dyckWeightU_nonneg hk (by exact_mod_cast (by omega : 1 ≤ i₀ + d + 1))
              (by exact_mod_cast Nat.zero_le (j' + 1))
              (by exact_mod_cast (by omega : j' + 1 ≤ i₀ + d + 1 + k))
          have hih := ih (j := j') (by omega : i₀ ≤ i₀ + d)
          rw [show ((j'.succ : ℕ) : ℤ) - 1 = (j' : ℤ) by omega]
          calc dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) *
                dyckTruncD k I (i₀ + d) j'
              ≤ dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) *
                  (C₀ * (∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), hatS k m) *
                    hatX k η ((i₀ + d : ℕ) : ℤ) j') := mul_le_mul_of_nonneg_left hih hU_nn
            _ = (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), hatS k m) *
                  (dyckWeightU k ((i₀ + d + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) *
                    hatX k η ((i₀ + d : ℕ) : ℤ) j') := by ring
      have hdn_le : dyckTruncD k I (i₀ + d) (j + k - 1) ≤
          (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), hatS k m) *
            hatX k η ((i₀ + d : ℕ) : ℤ) ((j : ℤ) + k - 1) := by
        have hih := ih (j := j + k - 1) (by omega : i₀ ≤ i₀ + d)
        have hj_eq : ((j : ℤ) + k - 1) = ((j + k - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j + k)]; push_cast; ring
        rw [hj_eq]
        simpa only [mul_assoc] using hih
      rw [dyckTruncD_succ_of_not_isBadCheckpoint hnotbad]
      have h1 := add_le_add hup_le hdn_le
      rw [← mul_add] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hrec_ij hP_pos.le)
      have hRHS_eq : (C₀ * ∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d), hatS k m) *
            (hatX k η ((i₀ + d + 1 : ℕ) : ℤ) j * hatS k (i₀ + d + 1)) =
          C₀ * (∏ m ∈ Finset.Icc (i₀ + 1) (i₀ + d + 1), hatS k m) *
            hatX k η ((i₀ + d + 1 : ℕ) : ℤ) j := by
        rw [hprod_eq]; ring
      simpa only [Nat.cast_add, Nat.cast_one] using h2.trans_eq hRHS_eq

/-- Diagonal upper bound (`main.tex:785--786`, `850`): for every $k \ge 2$, there exists
$C_2 > 0$ such that for all $n \ge 1$,
$d_{kn, 0} \le C_2 k^{kn} \exp(3 a_1 (kn)^{1/3} / B) n^{(7k - 8)/6}$. -/
theorem dyckRecurrenceD_mul_zero_upper {k : ℕ} (hk : 2 ≤ k) :
    ∃ C₂ > 0, ∀ n ≥ 1,
      dyckRecurrenceD k (k * n) 0 ≤
        C₂ * ((k : ℝ) ^ (k * n) *
          Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
          (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6)) := by
  let η : ℝ := ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) + 1
  have hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η := by dsimp [η]; linarith
  obtain ⟨I, hI_pos, hchoose⟩ :=
    dyckRecurrenceD_le_one_add_mul_dyckTruncD hk (by norm_num : (0 : ℝ) < 1)
  obtain ⟨i₀, hi₀_kI, C₀, hC₀_pos, hS_ge, htrunc⟩ := dyckTruncD_le_mul_hatX hk hη I
  obtain ⟨iS, hiS, c₁, hc₁_pos, c₂, hc₂_ge, hS_bnds, hprod_bnds⟩ :=
    exists_prod_tildeS_hatS_bounds hk
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₂_ge
  let iM : ℕ := max i₀ iS
  have hiM_i0 : i₀ ≤ iM := le_max_left _ _
  have hiM_iS : iS ≤ iM := le_max_right _ _
  have hB_pos : 0 < airyScaleB k := airyScaleB_pos hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨CAi, hCAi_pos, hAi_lin⟩ := exists_abs_airyAi_le_linear_Icc
    (a := airyLargestRoot) (b := max 0 (airyLargestRoot + airyScaleB k)) le_rfl
    (le_trans airyLargestRoot_neg.le (le_max_left _ _))
  let P_pref : ℝ := ∏ m ∈ Finset.Icc (i₀ + 1) iM, hatS k m
  have hP_pref_pos : 0 < P_pref :=
    Finset.prod_pos fun m hm ↦ hS_ge m (by rw [Finset.mem_Icc] at hm; omega)
  let P_tail : ℝ := ∏ m ∈ Finset.Icc iS iM, hatS k m
  have hP_tail_pos : 0 < P_tail :=
    Finset.prod_pos fun m hm ↦ (hS_bnds m (by rw [Finset.mem_Icc] at hm; omega)).2
  let C_asymp : ℝ :=
    2 * C₀ * P_pref * (c₂ / P_tail) * (CAi * airyScaleB k * (k : ℝ) ^ ((7 * (k : ℝ) - 8) / 6))
  have hC_asymp_pos : 0 < C_asymp := by
    have hk_rpow : 0 < (k : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) := Real.rpow_pos_of_pos hk_pos _
    dsimp [C_asymp]; positivity
  let baseFn : ℕ → ℝ := fun n ↦
    (k : ℝ) ^ (k * n) *
      Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
      (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6)
  have hbase_pos : ∀ n ≥ 1, 0 < baseFn n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [baseFn]; positivity
  let C₂ : ℝ := C_asymp + ∑ n ∈ Finset.Ico 1 (iM + 1), dyckRecurrenceD k (k * n) 0 / baseFn n
  have hterm_nn : ∀ n, 0 ≤ dyckRecurrenceD k (k * n) 0 / baseFn n := fun n ↦
    div_nonneg (dyckRecurrenceD_nonneg hk (k * n) 0) (by dsimp [baseFn]; positivity)
  have hC₂_pos : 0 < C₂ := by
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ico 1 (iM + 1), dyckRecurrenceD k (k * n) 0 / baseFn n :=
      Finset.sum_nonneg fun n _ ↦ hterm_nn n
    dsimp [C₂]; linarith only [hC_asymp_pos, hsum_nn]
  refine ⟨C₂, hC₂_pos, fun n hn ↦ ?_⟩
  change dyckRecurrenceD k (k * n) 0 ≤ C₂ * baseFn n
  by_cases hn_lt : n < iM + 1
  · have hmem : n ∈ Finset.Ico 1 (iM + 1) := Finset.mem_Ico.mpr ⟨hn, hn_lt⟩
    have hle_sum : dyckRecurrenceD k (k * n) 0 / baseFn n ≤
        ∑ m ∈ Finset.Ico 1 (iM + 1), dyckRecurrenceD k (k * m) 0 / baseFn m :=
      Finset.single_le_sum (fun m _ ↦ hterm_nn m) hmem
    have hle_C : dyckRecurrenceD k (k * n) 0 / baseFn n ≤ C₂ := by
      dsimp [C₂]; linarith only [hle_sum, hC_asymp_pos]
    exact (div_le_iff₀ (hbase_pos n hn)).mp hle_C
  · have hiM_le_kn : iM ≤ k * n := by nlinarith
    have hsplit1 : ∏ m ∈ Finset.Icc (i₀ + 1) (k * n), hatS k m =
        P_pref * ∏ m ∈ Finset.Icc (iM + 1) (k * n), hatS k m := by
      have hunion : Finset.Icc (i₀ + 1) (k * n) =
          Finset.Icc (i₀ + 1) iM ∪ Finset.Icc (iM + 1) (k * n) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc (i₀ + 1) iM) (Finset.Icc (iM + 1) (k * n)) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.prod_union hdisj]
    have hsplit2 : ∏ m ∈ Finset.Icc iS (k * n), hatS k m =
        P_tail * ∏ m ∈ Finset.Icc (iM + 1) (k * n), hatS k m := by
      have hunion : Finset.Icc iS (k * n) =
          Finset.Icc iS iM ∪ Finset.Icc (iM + 1) (k * n) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc iS iM) (Finset.Icc (iM + 1) (k * n)) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.prod_union hdisj]
    have hprod_hi := (hprod_bnds (k * n) (hiM_iS.trans hiM_le_kn)).2.2
    rw [hsplit2] at hprod_hi
    have htail_le : ∏ m ∈ Finset.Icc (iM + 1) (k * n), hatS k m ≤
        (c₂ / P_tail) * ((k : ℝ) ^ (k * n) *
          Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
          ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hP_tail_pos]
      linarith only [hprod_hi]
    have hkn_pos : 0 < ((k * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hkn_ge1 : (1 : ℝ) ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ k * n)
    have ht_le1 : ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hkn_ge1 (by norm_num)
    have ht_pos : 0 < ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos hkn_pos _
    have hz_mem : airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ∈
        Set.Icc airyLargestRoot (max 0 (airyLargestRoot + airyScaleB k)) := by
      have hlo : 0 ≤ airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := by positivity
      have hhi : airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤ airyScaleB k := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht_le1 hB_pos.le
      have hhi' : airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) ≤
          airyLargestRoot + airyScaleB k := by linarith only [hhi]
      exact ⟨by linarith only [hlo], hhi'.trans (le_max_right _ _)⟩
    have hX_hi : hatX k η (k * n) 0 ≤ CAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := by
      have hAi := hAi_lin _ hz_mem
      have heq : hatX k η (k * n) 0 =
          Real.airyAi (airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ)) := by
        rw [hatX_eq_polyP hk η (by exact_mod_cast (by nlinarith : 0 < k * n)) 0]
        simp [polyP_def, Nat.cast_mul]
      have hAi_pos : 0 ≤
          Real.airyAi (airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ)) :=
        (airyAi_pos_of_gt_airyLargestRoot (lt_add_of_pos_right _ (by positivity))).le
      have hsub : airyLargestRoot + airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) -
          airyLargestRoot = airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := by ring
      rw [hsub, abs_of_nonneg hAi_pos, abs_of_nonneg (by positivity)] at hAi
      rw [heq]; linarith only [hAi]
    have hX_nn : 0 ≤ hatX k η (k * n) 0 := by
      rw [hatX_eq_polyP hk η (by exact_mod_cast (by nlinarith : 0 < k * n)) 0]
      have hP0 : ∀ t : ℝ, polyP k η 0 t = 1 := fun t ↦ by rw [polyP_def]; ring
      simp only [Int.cast_zero, zero_add, mul_one, hP0, one_mul]
      exact (airyAi_pos_of_gt_airyLargestRoot (lt_add_of_pos_right _ (by positivity))).le
    have hrpow_kn : ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6) *
          ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ) =
        (k : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) * (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) := by
      rw [← Real.rpow_add hkn_pos, show (7 * (k : ℝ) - 6) / 6 + (-1 / 3 : ℝ) =
          (7 * (k : ℝ) - 8) / 6 by ring,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg n)]
    have htail_nn : 0 ≤ ∏ m ∈ Finset.Icc (iM + 1) (k * n), hatS k m :=
      Finset.prod_nonneg fun m hm ↦ (hS_ge m (by rw [Finset.mem_Icc] at hm; omega)).le
    have hdyck_kn := (hchoose n hn).trans (mul_le_mul_of_nonneg_left
      (htrunc (hiM_i0.trans hiM_le_kn)) (by norm_num))
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, hsplit1] at hdyck_kn
    have hprod_mul : 2 * (C₀ * (P_pref * ∏ m ∈ Finset.Icc (iM + 1) (k * n), hatS k m) *
          hatX k η (k * n) 0) ≤ C_asymp * baseFn n := by
      have h1 := mul_le_mul htail_le hX_hi hX_nn (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C₀ * P_pref)
      have hEq : 2 * C₀ * P_pref * ((c₂ / P_tail) * ((k : ℝ) ^ (k * n) *
            Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)) *
            (CAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ))) = C_asymp * baseFn n := by
        calc 2 * C₀ * P_pref * ((c₂ / P_tail) * ((k : ℝ) ^ (k * n) *
              Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
              ((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)) *
              (CAi * airyScaleB k * ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ)))
            = 2 * C₀ * P_pref * (c₂ / P_tail) * (CAi * airyScaleB k *
                (((k * n : ℕ) : ℝ) ^ ((7 * (k : ℝ) - 6) / 6) *
                  ((k * n : ℕ) : ℝ) ^ (-1 / 3 : ℝ))) *
                ((k : ℝ) ^ (k * n) *
                  Real.exp
                    (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k)) := by
              ring
          _ = C_asymp * baseFn n := by rw [hrpow_kn]; dsimp [C_asymp, baseFn]; ring
      have hLHS_eq : 2 * (C₀ * (P_pref * ∏ m ∈ Finset.Icc (iM + 1) (k * n), hatS k m) *
            hatX k η (k * n) 0) =
          2 * C₀ * P_pref *
            ((∏ m ∈ Finset.Icc (iM + 1) (k * n), hatS k m) * hatX k η (k * n) 0) := by ring
      linarith only [h2, hEq, hLHS_eq]
    have hC_asymp_le : C_asymp ≤ C₂ := by
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 (iM + 1), dyckRecurrenceD k (k * m) 0 / baseFn m :=
        Finset.sum_nonneg fun m _ ↦ hterm_nn m
      dsimp [C₂]; linarith only [hsum_nn]
    exact hdyck_kn.trans (hprod_mul.trans
      (mul_le_mul_of_nonneg_right hC_asymp_le (hbase_pos n hn).le))

private theorem isTheta_dyckRecurrenceD_mul_zero {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ dyckRecurrenceD k (k * n) 0) =Θ[atTop]
      (fun n : ℕ ↦ (k : ℝ) ^ (k * n) *
        Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
        (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6)) := by
  obtain ⟨C₁, hC₁_pos, hlo⟩ := dyckRecurrenceD_mul_zero_lower hk
  obtain ⟨C₂, hC₂_pos, hhi⟩ := dyckRecurrenceD_mul_zero_upper hk
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound C₂ (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (dyckRecurrenceD_nonneg hk (k * n) 0),
      abs_of_nonneg (by positivity)]
    exact hhi n hn
  · refine Asymptotics.IsBigO.of_bound C₁⁻¹ (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (dyckRecurrenceD_nonneg hk (k * n) 0),
      abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (hlo n hn) (inv_pos.mpr hC₁_pos).le
    have hcancel : C₁⁻¹ * (C₁ * ((k : ℝ) ^ (k * n) *
          Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
          (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6))) =
        (k : ℝ) ^ (k * n) *
          Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
          (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) := by
      field_simp [hC₁_pos.ne']
    linarith only [h1, hcancel]

/-- **Theorem 1 (`\label{theo:relaxedasymptotics}`, `main.tex:121--128`)**: for every integer
$k \ge 2$, the number of isomorphism classes of relaxed $k$-ary trees with $n$ internal nodes
(total size $n + 1$) satisfies as $n \to \infty$:
$$|\mathrm{RelaxedTreeIsoClass}(k, n)| = \Theta\left((n!)^{k - 1}
\left(\frac{k^k}{(k - 1)^{k - 1}}\right)^n
\exp\left(3 \left(\frac{k (k - 1)}{2}\right)^{1/3} a_1 n^{1/3}\right)
n^{\frac{2k - 1}{3}}\right),$$
where `a₁ = airyLargestRoot` is the largest real root of `Real.airyAi`. -/
theorem isTheta_card_relaxedTreeIsoClass {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ (Fintype.card (RelaxedTreeIsoClass k n) : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ ((n.factorial : ℝ) ^ (k - 1)) *
        ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n *
        Real.exp (3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) *
          airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ)) *
        (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk2]
  have hconst_ne : Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hk1_pos).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 : (fun n : ℕ ↦ (Fintype.card (RelaxedTreeIsoClass k n) : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦
        Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          dyckRecurrenceD k (k * n) 0) :=
    ((isEquivalent_relaxedPathCount_diag hk).congr_left
      (Eventually.of_forall fun n ↦ by rw [card_relaxedTreeIsoClass hk n])).isTheta
  have hpref : (fun n : ℕ ↦
        Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)) =Θ[atTop]
      (fun n : ℕ ↦
        ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)) := by
    refine ⟨Asymptotics.IsBigO.of_bound
        |Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2)|
        (Eventually.of_forall fun n ↦ ?_),
      Asymptotics.IsBigO.of_bound
        |Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2)|⁻¹
        (Eventually.of_forall fun n ↦ ?_)⟩
    · let c : ℝ := Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2)
      let g : ℝ := ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
        (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)
      change ‖c * ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)‖ ≤ |c| * ‖g‖
      rw [show c * ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) = c * g by dsimp [g]; ring,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul c g]
    · let c : ℝ := Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2)
      let g : ℝ := ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
        (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)
      change ‖g‖ ≤ |c|⁻¹ * ‖c * ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)‖
      rw [show c * ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) = c * g by dsimp [g]; ring,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul c g, ← mul_assoc,
        inv_mul_cancel₀ (abs_ne_zero.mpr hconst_ne), one_mul]
  have h2 := hpref.mul (isTheta_dyckRecurrenceD_mul_zero hk)
  refine h1.trans (h2.trans_eventuallyEq (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_kn : (k : ℝ) ^ (k * n) / ((k : ℝ) - 1) ^ ((k - 1) * n) =
      ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n := by
    rw [pow_mul, pow_mul, div_pow]
  have hn_pow : (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) * (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6) =
      (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
        (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) *
        ((k : ℝ) ^ (k * n) *
          Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
          (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6))
      = (n.factorial : ℝ) ^ (k - 1) * ((k : ℝ) ^ (k * n) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          Real.exp (3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
          ((n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) * (n : ℝ) ^ ((7 * (k : ℝ) - 8) / 6)) := by ring
    _ = ((n.factorial : ℝ) ^ (k - 1)) * ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n *
          Real.exp (3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) *
            airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ)) *
          (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3) := by
        rw [hpow_kn, three_mul_airyLargestRoot_mul_rpow_div_airyScaleB hk, hn_pow]

/-- Explicit positive two-sided asymptotic bounds corresponding to
`isTheta_card_relaxedTreeIsoClass`. -/
theorem exists_bounds_card_relaxedTreeIsoClass {k : ℕ} (hk : 2 ≤ k) :
    ∃ c₁ > 0, ∃ c₂ ≥ c₁, ∃ N₀ ≥ (1 : ℕ), ∀ n ≥ N₀,
      c₁ * (((n.factorial : ℝ) ^ (k - 1)) *
          ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n *
          Real.exp (3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) *
            airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ)) *
          (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3)) ≤
        (Fintype.card (RelaxedTreeIsoClass k n) : ℝ) ∧
      (Fintype.card (RelaxedTreeIsoClass k n) : ℝ) ≤
        c₂ * (((n.factorial : ℝ) ^ (k - 1)) *
          ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n *
          Real.exp (3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) *
            airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ)) *
          (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hhi, hlo⟩ := isTheta_card_relaxedTreeIsoClass hk
  rw [Asymptotics.isBigO_iff] at hhi hlo
  obtain ⟨C₂, hhi⟩ := hhi
  obtain ⟨C₁_inv, hlo⟩ := hlo
  rw [eventually_atTop] at hhi hlo
  obtain ⟨N₁, hN₁⟩ := hhi
  obtain ⟨N₂, hN₂⟩ := hlo
  let C_inv : ℝ := max C₁_inv 1
  let c₁ : ℝ := C_inv⁻¹
  let c₂ : ℝ := max c₁ (max C₂ 1)
  refine ⟨c₁, inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
    c₂, le_max_left _ _, max 1 (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have h1 := hN₁ n hnN1
  have h2 := hN₂ n hnN2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk2]
  have hrhs_nn : 0 ≤ ((n.factorial : ℝ) ^ (k - 1)) *
      ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n *
      Real.exp (3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) *
        airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ)) *
      (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg hrhs_nn] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn,
    abs_of_nonneg (Nat.cast_nonneg _)] at h2
  have hC_inv_pos : 0 < C_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlo' : c₁ * (((n.factorial : ℝ) ^ (k - 1)) *
      ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n *
      Real.exp (3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) *
        airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ)) *
      (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3)) ≤
      (Fintype.card (RelaxedTreeIsoClass k n) : ℝ) := by
    have h2' := h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₁_inv 1) (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left h2' (inv_pos.mpr hC_inv_pos).le
    have hcancel : c₁ * (C_inv * (Fintype.card (RelaxedTreeIsoClass k n) : ℝ)) =
        (Fintype.card (RelaxedTreeIsoClass k n) : ℝ) := by
      dsimp [c₁]; field_simp [hC_inv_pos.ne']
    linarith only [hmul, hcancel]
  have hhi' : (Fintype.card (RelaxedTreeIsoClass k n) : ℝ) ≤
      c₂ * (((n.factorial : ℝ) ^ (k - 1)) *
        ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) ^ n *
        Real.exp (3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) *
          airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ)) *
        (n : ℝ) ^ ((2 * (k : ℝ) - 1) / 3)) :=
    h1.trans (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) hrhs_nn)
  exact ⟨hlo', hhi'⟩

/-- Characterization of `Real.airyAi` and `airyLargestRoot` from `main.tex:127`: `Real.airyAi`
satisfies `y''(x) = x y(x)` and `lim_{x → ∞} y(x) = 0`, any twice-differentiable solution with
that decay is a unique scalar multiple of `Real.airyAi`, and `airyLargestRoot` is the largest real
zero of `Real.airyAi`. -/
theorem airyLargestRoot_isLargestRoot_and_ode_unique :
    (∀ x : ℝ, deriv (deriv Real.airyAi) x = x * Real.airyAi x) ∧
    Tendsto Real.airyAi atTop (nhds 0) ∧
    (∀ {y : ℝ → ℝ}, Differentiable ℝ y → Differentiable ℝ (deriv y) →
      (∀ x : ℝ, deriv (deriv y) x = x * y x) → Tendsto y atTop (nhds 0) →
      ∃! c : ℝ, ∀ x : ℝ, y x = c * Real.airyAi x) ∧
    Real.airyAi airyLargestRoot = 0 ∧
    (∀ {x : ℝ}, Real.airyAi x = 0 → x ≤ airyLargestRoot) :=
  ⟨Real.deriv_deriv_airyAi, Real.tendsto_airyAi_atTop,
    fun hy hy' hode htend ↦ eq_mul_airyAi_of_deriv_deriv_eq_of_tendsto_zero hy hy' hode htend,
    airyAi_airyLargestRoot, fun hx ↦ le_airyLargestRoot_of_airyAi_eq_zero hx⟩

end Papers.arxiv_2404_08415
