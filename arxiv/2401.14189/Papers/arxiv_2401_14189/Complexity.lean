module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Algorithmic Complexity Analysis of Point-Cloud Surface Contraction

Formalization of Subsection 5.1 (Complexity Analysis), together with the complexity bounds stated in
the Abstract, Section 6 (Results), and the Conclusion of Netzer Moriya, *Form Convex Hull to
Concavity: Surface Contraction Around a Point Set* (`arXiv:2401.14189v1`,
`CC11.tex:89-90, 472-506, 622-630, 658-660`).

## Main declarations

- **Total and post-hull algorithmic cost models (`CC11.tex:478-499`)**:
  - `Papers.arxiv_2401_14189.algCost`, `algCost_def`, `algCost_zero_left`, `algCost_self`,
    `algCost_nonneg`, `algCost_le_four_mul_sq`.
  - `Papers.arxiv_2401_14189.contractionPhaseCost`, `contractionPhaseCost_def`,
    `contractionPhaseCost_zero_left`, `contractionPhaseCost_self`,
    `algCost_eq_hull_add_contractionPhase`, `contractionPhaseCost_nonneg`,
    `contractionPhaseCost_le_algCost`.
- **Asymptotic `IsBigO` regimes and quadratic tightness (`CC11.tex:89-90, 501-504, 622-630,
  658-660`)**:
  - `Papers.arxiv_2401_14189.algCost_isBigO_sq`: worst-case `O(n^2)` upper bound over any
    valid hull-size sequence `m n ≤ n`.
  - `Papers.arxiv_2401_14189.sq_le_algCost_balanced`: quadratic `Ω(n^2)` tightness witness at a
    balanced interior/hull split `n = 2 * k`, `m = k`.
  - `Papers.arxiv_2401_14189.algCost_isBigO_mul_log` and
    `Papers.arxiv_2401_14189.algCost_isBigO_mul_log_of_isBigO_log`: `O(n log n)` total
    complexity under logarithmic convex-hull vertex count `m n = O(log n)`.
  - `Papers.arxiv_2401_14189.contractionPhaseCost_isBigO_of_le_const` and
    `Papers.arxiv_2401_14189.contractionPhaseCost_isBigO_sub_mul_log`: post-hull contraction
    phase `O((n - m) log (n - m))` asymptotic bound for any bounded or fixed hull vertex count
    (including `m₀ = 0`).

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  - Subsection 5.1 (`CC11.tex:472-506`): `algCost`, `contractionPhaseCost`,
    `algCost_eq_hull_add_contractionPhase`, `algCost_isBigO_sq`, `sq_le_algCost_balanced`,
    `algCost_isBigO_mul_log`, `algCost_isBigO_mul_log_of_isBigO_log`.
  - Abstract (`CC11.tex:89-90`), Section 6 (`CC11.tex:622-630`), and Conclusion
    (`CC11.tex:658-660`): `algCost_isBigO_sq`, `contractionPhaseCost_isBigO_of_le_const`,
    `contractionPhaseCost_isBigO_sub_mul_log`.

## Formalization Notes

None in this module; note that the total four-step cost `algCost n m` includes the initial `O(n log
n)` convex hull step (`CC11.tex:478-479, 498`), whereas the `O((n - m) log (n - m))` bound in
`CC11.tex:90, 627, 660` describes the post-hull contraction phase `contractionPhaseCost n m` under
bounded `m`.
-/

public section

namespace Papers.arxiv_2401_14189

open Filter Asymptotics

/-! ### 1. Total and post-hull cost expressions (`CC11.tex:478-499`) -/

section CostDefinitions

/-- Total algorithmic complexity expression `(n : ℝ) * log n + (n - m) * m + (n - m) * log (n - m)
+ (n - m)` for `n` total points and `m` convex hull vertices (`CC11.tex:498`). -/
noncomputable def algCost (n m : ℕ) : ℝ :=
  (n : ℝ) * Real.log n + ((n : ℝ) - m) * m + ((n : ℝ) - m) * Real.log ((n : ℝ) - m) +
    ((n : ℝ) - m)

/-- Definitional unfolding of `algCost`. -/
theorem algCost_def (n m : ℕ) :
    algCost n m =
      (n : ℝ) * Real.log n + ((n : ℝ) - m) * m + ((n : ℝ) - m) * Real.log ((n : ℝ) - m) +
        ((n : ℝ) - m) := by rfl

/-- At `n = 0, m = 0`, `algCost 0 0 = 0`. -/
@[simp]
theorem algCost_zero_left : algCost 0 0 = 0 := by
  simp [algCost_def]

/-- When all points lie on the convex hull (`m = n`), `algCost n n = n * Real.log n`. -/
theorem algCost_self (n : ℕ) : algCost n n = (n : ℝ) * Real.log n := by
  simp [algCost_def]

/-- Nonnegativity of `algCost n m` on the valid domain `m ≤ n`. -/
theorem algCost_nonneg {n m : ℕ} (hmn : m ≤ n) : 0 ≤ algCost n m := by
  rw [algCost_def]
  have hdiff : (0 : ℝ) ≤ (n : ℝ) - m := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  have hlog_n : 0 ≤ (n : ℝ) * Real.log n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn))
  have hlog_diff : 0 ≤ ((n : ℝ) - m) * Real.log ((n : ℝ) - m) := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hge1 : (1 : ℝ) ≤ (n : ℝ) - m := by
        have h1 : 1 ≤ n - m := Nat.sub_pos_of_lt hlt
        have h2 : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub hmn] at h2
      exact mul_nonneg hdiff (Real.log_nonneg hge1)
  have hprod : 0 ≤ ((n : ℝ) - m) * m := mul_nonneg hdiff (Nat.cast_nonneg m)
  linarith

/-- Pointwise quadratic upper bound `algCost n m ≤ 4 * n ^ 2` for `m ≤ n`. -/
theorem algCost_le_four_mul_sq {n m : ℕ} (hmn : m ≤ n) :
    algCost n m ≤ 4 * (n : ℝ) ^ 2 := by
  rw [algCost_def]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmn_r : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hdiff : (0 : ℝ) ≤ (n : ℝ) - m := sub_nonneg.mpr hmn_r
  have h1 : (n : ℝ) * Real.log n ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlog : Real.log n ≤ n :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      nlinarith
  have h2 : ((n : ℝ) - m) * m ≤ (n : ℝ) ^ 2 := by
    have hmul : ((n : ℝ) - m) * m ≤ (n : ℝ) * n := mul_le_mul (by linarith) hmn_r hm0 hn0
    linarith
  have h3 : ((n : ℝ) - m) * Real.log ((n : ℝ) - m) ≤ (n : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hpos : 0 < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      have hlog : Real.log ((n : ℝ) - m) ≤ (n : ℝ) - m :=
        (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      have hsq : ((n : ℝ) - m) * ((n : ℝ) - m) ≤ (n : ℝ) * n :=
        mul_le_mul (by linarith) (by linarith) hdiff hn0
      have hmul := mul_le_mul_of_nonneg_left hlog hdiff
      linarith
  have h4 : (n : ℝ) - m ≤ (n : ℝ) ^ 2 := by
    have hnsq : (n : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast Nat.le_mul_self n
    linarith
  linarith

/-- Post-hull contraction-phase cost `(n - m) * m + (n - m) * log (n - m) + (n - m)` representing
Steps 2–4 after initial convex-hull computation (`CC11.tex:481-493`). -/
noncomputable def contractionPhaseCost (n m : ℕ) : ℝ :=
  ((n : ℝ) - m) * m + ((n : ℝ) - m) * Real.log ((n : ℝ) - m) + ((n : ℝ) - m)

/-- Definitional unfolding of `contractionPhaseCost`. -/
theorem contractionPhaseCost_def (n m : ℕ) :
    contractionPhaseCost n m =
      ((n : ℝ) - m) * m + ((n : ℝ) - m) * Real.log ((n : ℝ) - m) + ((n : ℝ) - m) := by rfl

/-- At `n = 0, m = 0`, `contractionPhaseCost 0 0 = 0`. -/
theorem contractionPhaseCost_zero_left : contractionPhaseCost 0 0 = 0 := by
  simp [contractionPhaseCost_def]

/-- When all points already lie on the convex hull (`m = n`), the post-hull contraction phase has
zero cost. -/
@[simp]
theorem contractionPhaseCost_self (n : ℕ) : contractionPhaseCost n n = 0 := by
  simp [contractionPhaseCost_def]

/-- Decomposition of `algCost` into initial convex-hull cost `(n : ℝ) * Real.log n` plus
`contractionPhaseCost`. -/
theorem algCost_eq_hull_add_contractionPhase (n m : ℕ) :
    algCost n m = (n : ℝ) * Real.log n + contractionPhaseCost n m := by
  rw [algCost_def, contractionPhaseCost_def]; ring

/-- Nonnegativity of `contractionPhaseCost n m` on `m ≤ n`. -/
theorem contractionPhaseCost_nonneg {n m : ℕ} (hmn : m ≤ n) :
    0 ≤ contractionPhaseCost n m := by
  rw [contractionPhaseCost_def]
  have hdiff : (0 : ℝ) ≤ (n : ℝ) - m := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  have hprod : 0 ≤ ((n : ℝ) - m) * m := mul_nonneg hdiff (Nat.cast_nonneg m)
  have hlog : 0 ≤ ((n : ℝ) - m) * Real.log ((n : ℝ) - m) := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hge1 : (1 : ℝ) ≤ (n : ℝ) - m := by
        have h1 : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
        rwa [Nat.cast_sub hmn] at h1
      exact mul_nonneg hdiff (Real.log_nonneg hge1)
  linarith

/-- The post-hull contraction-phase cost never exceeds the total cost `algCost n m`. -/
theorem contractionPhaseCost_le_algCost (n m : ℕ) :
    contractionPhaseCost n m ≤ algCost n m := by
  rw [algCost_eq_hull_add_contractionPhase]
  have hlog_n : 0 ≤ (n : ℝ) * Real.log n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn))
  linarith

end CostDefinitions

/-! ### 2. Asymptotic `IsBigO` complexity regimes (`CC11.tex:89-90, 501-504, 622-630, 658-660`) -/

section AsymptoticBounds

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hx)

/-- **Worst-case `O(n^2)` asymptotic complexity** (`CC11.tex:89, 501, 624, 659`): for every
hull-size sequence `m : ℕ → ℕ` with `m n ≤ n`, `algCost n (m n) = O(n^2)` as `n → ∞`. -/
theorem algCost_isBigO_sq {m : ℕ → ℕ} (hmn : ∀ n, m n ≤ n) :
    (fun n ↦ algCost n (m n)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (algCost_nonneg (hmn n)), Real.norm_of_nonneg (sq_nonneg _)]
  exact algCost_le_four_mul_sq (hmn n)

/-- **Quadratic `Ω(n^2)` tightness witness** (`CC11.tex:501`): at a balanced hull/interior split
`n = 2 * k, m = k`, `algCost (2 * k) k ≥ k^2 = (1 / 4) * (2 * k)^2`. -/
theorem sq_le_algCost_balanced (k : ℕ) :
    (k : ℝ) ^ 2 ≤ algCost (2 * k) k ∧
      (1 / 4 : ℝ) * (2 * (k : ℝ)) ^ 2 ≤ algCost (2 * k) k := by
  have h1 : (k : ℝ) ^ 2 ≤ algCost (2 * k) k := by
    rw [algCost_eq_hull_add_contractionPhase, contractionPhaseCost_def]
    have hsub : ((2 * k : ℕ) : ℝ) - k = k := by push_cast; ring
    have hlog_n : 0 ≤ ((2 * k : ℕ) : ℝ) * Real.log (2 * k : ℕ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k)))
    have hlog_k : 0 ≤ (k : ℝ) * Real.log k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by exact_mod_cast hk))
    rw [hsub]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨h1, by nlinarith⟩

/-- **`O(n log n)` total complexity under logarithmic hull size** (`CC11.tex:502-503`): when
`m n ≤ n` and `m n ≤ C * log n` eventually, `algCost n (m n) = O(n log n)`. -/
theorem algCost_isBigO_mul_log {m : ℕ → ℕ} {C : ℝ} (hmn : ∀ n, m n ≤ n)
    (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ C * Real.log n) :
    (fun n ↦ algCost n (m n)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0 + 3, ?_⟩
  filter_upwards [hm, Filter.eventually_ge_atTop 3] with n hmnC hn3
  have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog1 : 1 ≤ Real.log n := one_le_log_of_three_le hn_r
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hm0 : (0 : ℝ) ≤ m n := Nat.cast_nonneg _
  have hdiff_le : (n : ℝ) - m n ≤ n := by linarith
  have hdiff0 : (0 : ℝ) ≤ (n : ℝ) - m n := sub_nonneg.mpr (Nat.cast_le.mpr (hmn n))
  have hCmax : (m n : ℝ) ≤ max C 0 * Real.log n :=
    hmnC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith))
  have ht2 : ((n : ℝ) - m n) * m n ≤ max C 0 * ((n : ℝ) * Real.log n) := by
    calc ((n : ℝ) - m n) * m n ≤ (n : ℝ) * (max C 0 * Real.log n) :=
          mul_le_mul hdiff_le hCmax hm0 hn0
      _ = max C 0 * ((n : ℝ) * Real.log n) := by ring
  have ht3 : ((n : ℝ) - m n) * Real.log ((n : ℝ) - m n) ≤ (n : ℝ) * Real.log n := by
    rcases le_or_gt ((n : ℝ) - m n) 1 with hle1 | hgt1
    · have hlog_nonpos : Real.log ((n : ℝ) - m n) ≤ 0 := by
        rcases eq_or_lt_of_le hdiff0 with heq0 | hpos
        · simp [← heq0]
        · exact Real.log_nonpos hpos.le hle1
      have hnp : ((n : ℝ) - m n) * Real.log ((n : ℝ) - m n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdiff0 hlog_nonpos
      nlinarith
    · exact mul_le_mul hdiff_le (Real.log_le_log (by linarith) hdiff_le)
        (Real.log_nonneg hgt1.le) hn0
  have ht4 : (n : ℝ) - m n ≤ (n : ℝ) * Real.log n := by nlinarith
  rw [Real.norm_of_nonneg (algCost_nonneg (hmn n)),
    Real.norm_of_nonneg (mul_nonneg hn0 (by linarith)), algCost_def]
  linarith

/-- `IsBigO` formulation of logarithmic-hull complexity: if `m n ≤ n` and `m n = O(log n)`, then
`algCost n (m n) = O(n log n)`. -/
theorem algCost_isBigO_mul_log_of_isBigO_log {m : ℕ → ℕ} (hmn : ∀ n, m n ≤ n)
    (hm : (fun n ↦ (m n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.log n)) :
    (fun n ↦ algCost n (m n)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hm
  refine algCost_isBigO_mul_log (C := C) hmn ?_
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog0] at hn

/-- **Post-hull contraction-phase `O((n - m) log (n - m))` bound under bounded hull size**
(`CC11.tex:90, 503, 627, 660`): whenever `m n ≤ M`, `contractionPhaseCost n (m n) =
O((n - m n) log (n - m n))` as `n → ∞`. -/
theorem contractionPhaseCost_isBigO_of_le_const {m : ℕ → ℕ} {M : ℕ} (hm : ∀ n, m n ≤ M) :
    (fun n ↦ contractionPhaseCost n (m n)) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ) - m n) * Real.log ((n : ℝ) - m n)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(M : ℝ) + 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (M + 3)] with n hn
  have hmn : m n ≤ n := (hm n).trans (by omega)
  have hmM : (m n : ℝ) ≤ M := Nat.cast_le.mpr (hm n)
  have hdiff3 : (3 : ℝ) ≤ (n : ℝ) - m n := by
    have hnM : (M : ℝ) + 3 ≤ n := by exact_mod_cast hn
    linarith
  have hdiff0 : (0 : ℝ) ≤ (n : ℝ) - m n := by linarith
  have hlog1 : 1 ≤ Real.log ((n : ℝ) - m n) := one_le_log_of_three_le hdiff3
  have ht1 : ((n : ℝ) - m n) * m n ≤
      (M : ℝ) * (((n : ℝ) - m n) * Real.log ((n : ℝ) - m n)) := by
    calc ((n : ℝ) - m n) * m n ≤ ((n : ℝ) - m n) * M := mul_le_mul_of_nonneg_left hmM hdiff0
      _ ≤ ((n : ℝ) - m n) * M * Real.log ((n : ℝ) - m n) :=
          le_mul_of_one_le_right (mul_nonneg hdiff0 (Nat.cast_nonneg M)) hlog1
      _ = (M : ℝ) * (((n : ℝ) - m n) * Real.log ((n : ℝ) - m n)) := by ring
  have ht3 : (n : ℝ) - m n ≤ ((n : ℝ) - m n) * Real.log ((n : ℝ) - m n) :=
    le_mul_of_one_le_right hdiff0 hlog1
  rw [Real.norm_of_nonneg (contractionPhaseCost_nonneg hmn),
    Real.norm_of_nonneg (mul_nonneg hdiff0 (by linarith)), contractionPhaseCost_def]
  linarith

/-- Specialization of `contractionPhaseCost_isBigO_of_le_const` to any fixed hull vertex count
`m₀ : ℕ` (including `m₀ = 0`): `contractionPhaseCost n m₀ = O((n - m₀) log (n - m₀))`
(`CC11.tex:90, 503, 627, 660`). -/
theorem contractionPhaseCost_isBigO_sub_mul_log (m₀ : ℕ) :
    (fun n : ℕ ↦ contractionPhaseCost n m₀) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ) - m₀) * Real.log ((n : ℝ) - m₀)) :=
  contractionPhaseCost_isBigO_of_le_const (fun _ ↦ le_rfl)

end AsymptoticBounds

end Papers.arxiv_2401_14189
