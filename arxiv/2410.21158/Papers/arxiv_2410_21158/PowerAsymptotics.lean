module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jinwoo Choi and Dohyeong Kim, "On a weak form of Ennola's conjecture about certain cubic number
fields", arXiv:2410.21158 (published in Research in Number Theory, 2025, DOI:
10.1007/s40993-025-00627-9), https://arxiv.org/abs/2410.21158. Original paper copyright (c)
2024-2025 Jinwoo Choi and Dohyeong Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_21158.EnnolaField

/-!
# Power-Root Asymptotics, Trace Approximations, and Degenerate Obstructions

This module develops real-analytic `m`-th root asymptotics, trace approximations, weighted-degree
multivariate polynomial Lipschitz error bounds, and the three degenerate `m`-th power obstructions
for `Ennola.ennolaUnit ε hε`, `Ennola.ennolaUnitSubOne ε hε`, and their quotient in any cubic
number field containing a root of `Ennola.ennolaPoly l`.

## Main declarations

* **Odd `m`-th root and `1 + c / l` Taylor error lemmas**:
  `Ennola.eq_sign_mul_rpow_of_pow_eq`, `Ennola.rpow_inv_approx`, `Ennola.zpow_one_add_approx`.
* **Real trace approximation**:
  `Ennola.approxRmReal`, `Ennola.approxRmReal_def`, `Ennola.maxExp`, `Ennola.maxExp_def`,
  `Ennola.abs_approxRmReal_le`, `Ennola.trace_eta_approx`.
* **Weighted-degree polynomial Lipschitz bound**:
  `Ennola.abs_aeval_sub_aeval_le_of_weightedDeg`.
* **Degenerate `m`-th power obstructions**:
  `Ennola.not_isPow_ennolaUnit`, `Ennola.not_isPow_ennolaUnitSubOne`,
  `Ennola.not_isPow_ennolaUnit_div_subOne`.

## Source correspondence

* `ennola_conjecture.tex`, `\section{Introduction}` and
  `\section{Louboutin's conjectures}`, Proposition 1 (`\label{prop1}`, lines 132--138; citing
  Proposition 19 of `\cite{Lou21}`), and Theorem 1 (`\label{thm1}`, lines 70--74):
  * Real Laurent approximation `R_{a,b,m}(T)` of the unit trace: `Ennola.approxRmReal`,
    `Ennola.maxExp`, `Ennola.abs_approxRmReal_le`, `Ennola.trace_eta_approx`.
  * Multivariate polynomial error propagation from trace approximations:
    `Ennola.abs_aeval_sub_aeval_le_of_weightedDeg`.
  * Degenerate units `ε_l`, `ε_l - 1`, `ε_l / (ε_l - 1)` failing to be `m`-th powers for large
    `l`: `Ennola.not_isPow_ennolaUnit`, `Ennola.not_isPow_ennolaUnitSubOne`,
    `Ennola.not_isPow_ennolaUnit_div_subOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21158

open scoped NumberField

namespace Ennola

/-! ### 1. Odd `m`-th Root and `1 + c / l` Taylor Error Lemmas -/

section RootAndTaylor

/-- An odd `m`-th root `x` of `s * y` (with `s ∈ {-1, 1}` and `0 < y`) equals
`s * y ^ (1 / (m : ℝ))`. -/
theorem eq_sign_mul_rpow_of_pow_eq {m : ℕ} (hm : Odd m) {x s y : ℝ}
    (hs : s ∈ ({-1, 1} : Set ℝ)) (hy : 0 < y) (hpow : x ^ m = s * y) :
    x = s * y ^ (1 / (m : ℝ)) := by
  refine hm.pow_injective ?_
  dsimp only
  rw [hpow, mul_pow]
  have hsm : s ^ m = s := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact hm.neg_one_pow
    · exact one_pow m
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  have hym : (y ^ (1 / (m : ℝ))) ^ m = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, one_div_mul_cancel hm0, Real.rpow_one]
  rw [hsm, hym]

private lemma abs_sub_le_add_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  calc |x - y| = |x + -y| := by rw [sub_eq_add_neg]
    _ ≤ |x| + |-y| := abs_add_le x (-y)
    _ = |x| + |y| := by rw [abs_neg]

private lemma one_add_pow_sub_linear_le {u : ℝ} (hu : |u| ≤ 1) (m : ℕ) :
    |(1 + u) ^ m - (1 + (m : ℝ) * u)| ≤ (2 : ℝ) ^ m * |u| ^ 2 := by
  cases m with
  | zero => simp [sq_nonneg]
  | succ m' =>
    cases m' with
    | zero => simp [sq_nonneg]
    | succ n =>
      have hsub : (1 + u) ^ (n + 2) - (1 + ((n + 2 : ℕ) : ℝ) * u) =
          ∑ x ∈ Finset.range (n + 1), u ^ (x + 2) * ((n + 2).choose (x + 2) : ℝ) := by
        rw [add_comm 1 u, add_pow u 1 (n + 2), Finset.sum_range_succ', Finset.sum_range_succ']
        have hsum_eq : (∑ x ∈ Finset.range (n + 1),
              u ^ (x + 1 + 1) * 1 ^ (n + 2 - (x + 1 + 1)) * ((n + 2).choose (x + 1 + 1) : ℝ)) =
            ∑ x ∈ Finset.range (n + 1), u ^ (x + 2) * ((n + 2).choose (x + 2) : ℝ) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [show x + 1 + 1 = x + 2 by omega, one_pow, mul_one]
        rw [hsum_eq]; simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          zero_add, pow_one, Nat.choose_one_right]; push_cast; ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ x ∈ Finset.range (n + 1),
          |u ^ (x + 2) * ((n + 2).choose (x + 2) : ℝ)| ≤
            ((n + 2).choose (x + 2) : ℝ) * |u| ^ 2 := fun x _ ↦ by
        rw [abs_mul, abs_pow, Nat.abs_cast, mul_comm (|u| ^ (x + 2)), pow_add, mul_comm (|u| ^ x)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)) (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hfull : (∑ j ∈ Finset.range (n + 3), ((n + 2).choose j : ℝ)) = (2 : ℝ) ^ (n + 2) := by
        have hp := add_pow (1 : ℝ) 1 (n + 2); norm_num at hp; exact hp.symm
      have hsplit : (∑ j ∈ Finset.range (n + 3), ((n + 2).choose j : ℝ)) =
          (∑ x ∈ Finset.range (n + 1), ((n + 2).choose (x + 2) : ℝ)) +
            ((n + 2).choose 1 : ℝ) + ((n + 2).choose 0 : ℝ) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
      linarith [show (0 : ℝ) ≤ ((n + 2).choose 1 : ℝ) from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ ((n + 2).choose 0 : ℝ) from Nat.cast_nonneg _]

/-- First-order approximation of `(1 + k / l + O(l⁻²)) ^ (1 / m)` by `1 + k / (m * l)` for
`1 ≤ m`. -/
theorem rpow_inv_approx (m : ℕ) (hm : 1 ≤ m) (k C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ ≥ 0, ∃ L₀ ≥ 5, ∀ (l : ℕ), L₀ ≤ l → ∀ (y : ℝ), 0 < y →
      |y - (1 + k / (l : ℝ))| ≤ C₀ / (l : ℝ) ^ 2 →
      |y ^ (1 / (m : ℝ)) - (1 + k / ((m : ℝ) * (l : ℝ)))| ≤ C₁ / (l : ℝ) ^ 2 := by
  refine ⟨2 ^ (m - 1) * (C₀ + 2 ^ m * k ^ 2), by positivity,
    max 5 (Nat.ceil (2 * |k|) + 1), le_max_left 5 _, fun l hl y hy hy_approx ↦ ?_⟩
  have hl5 : 5 ≤ l := (le_max_left 5 _).trans hl
  have hlk : Nat.ceil (2 * |k|) + 1 ≤ l := (le_max_right 5 _).trans hl
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2k_le : 2 * |k| ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |k|) ≤ l))
  set r : ℝ := y ^ (1 / (m : ℝ))
  set u : ℝ := k / ((m : ℝ) * (l : ℝ))
  set s : ℝ := 1 + u
  have hu_bound : |u| ≤ 1 / 2 := by
    rw [show u = k / ((m : ℝ) * (l : ℝ)) from rfl, abs_div, abs_of_pos (mul_pos hmpos hlpos)]
    exact (div_le_div_of_nonneg_left (abs_nonneg k) hlpos
      (le_mul_of_one_le_left hlpos.le (by exact_mod_cast hm))).trans
      ((div_le_iff₀ hlpos).mpr (by linarith))
  have hs_ge : 1 / 2 ≤ s := by linarith [(abs_le.mp hu_bound).1, show s = 1 + u from rfl]
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hy _
  let D : ℝ := ∑ j ∈ Finset.range m, r ^ j * s ^ (m - 1 - j)
  have hD_lo : (1 / 2 : ℝ) ^ (m - 1) ≤ D := by
    have h0 : r ^ 0 * s ^ (m - 1 - 0) ≤ D :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (pow_nonneg hr_pos.le j)
        (pow_nonneg (by linarith) _)) (Finset.mem_range.mpr hm)
    simp only [pow_zero, one_mul, Nat.sub_zero] at h0
    exact (pow_le_pow_left₀ (by positivity) hs_ge (m - 1)).trans h0
  have hrm : r ^ m = y := by
    rw [show r = y ^ (1 / (m : ℝ)) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul hy.le, one_div_mul_cancel hmpos.ne', Real.rpow_one]
  have hmu : (m : ℝ) * u = k / (l : ℝ) := by
    rw [show u = k / ((m : ℝ) * (l : ℝ)) from rfl]; field_simp [hmpos.ne', hlpos.ne']
  have hsm_err : |s ^ m - (1 + k / (l : ℝ))| ≤ 2 ^ m * k ^ 2 / (l : ℝ) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg k) (pow_pos hlpos 2)
      (pow_le_pow_left₀ hlpos.le
        (le_mul_of_one_le_left hlpos.le (by exact_mod_cast hm : (1 : ℝ) ≤ m)) 2)
    calc |s ^ m - (1 + k / (l : ℝ))|
        = |(1 + u) ^ m - (1 + (m : ℝ) * u)| := by rw [show s = 1 + u from rfl, hmu]
      _ ≤ 2 ^ m * |u| ^ 2 := one_add_pow_sub_linear_le (hu_bound.trans (by norm_num)) m
      _ ≤ 2 ^ m * (k ^ 2 / (l : ℝ) ^ 2) := by
          rw [show u = k / ((m : ℝ) * (l : ℝ)) from rfl, sq_abs, div_pow]
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 ^ m * k ^ 2 / (l : ℝ) ^ 2 := by ring
  have hpow_diff : |r ^ m - s ^ m| ≤ (C₀ + 2 ^ m * k ^ 2) / (l : ℝ) ^ 2 := by
    rw [hrm, show y - s ^ m = (y - (1 + k / (l : ℝ))) - (s ^ m - (1 + k / (l : ℝ))) by ring]
    exact ((abs_sub_le_add_abs _ _).trans (add_le_add hy_approx hsm_err)).trans_eq (by ring)
  have hmul_le : |r - s| * (1 / 2 : ℝ) ^ (m - 1) ≤ |r ^ m - s ^ m| :=
    (mul_le_mul_of_nonneg_left hD_lo (abs_nonneg _)).trans_eq
      (by rw [← abs_of_pos (lt_of_lt_of_le (by positivity) hD_lo), ← abs_mul,
        (Commute.all r s).mul_geom_sum₂ m])
  have hdiv_half : |r - s| ≤ 2 ^ (m - 1) * |r ^ m - s ^ m| := by
    rw [show (2 : ℝ) ^ (m - 1) = ((1 / 2 : ℝ) ^ (m - 1))⁻¹ by rw [one_div, inv_pow, inv_inv],
      mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m - 1))).mpr hmul_le
  exact (hdiv_half.trans (mul_le_mul_of_nonneg_left hpow_diff (by positivity))).trans_eq (by ring)

private lemma pow_one_add_approx (n : ℕ) (c C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ ≥ 0, ∃ L₀ ≥ 5, ∀ (l : ℕ), L₀ ≤ l → ∀ (x : ℝ),
      |x - (1 + c / (l : ℝ))| ≤ C₀ / (l : ℝ) ^ 2 →
      x ≠ 0 ∧ |x ^ n - (1 + (n : ℝ) * c / (l : ℝ))| ≤ C₁ / (l : ℝ) ^ 2 := by
  refine ⟨2 ^ n * (C₀ + |c|) ^ 2 + (n : ℝ) * C₀, by positivity,
    max 5 (Nat.ceil (4 * |c|) + Nat.ceil (4 * C₀) + 1), le_max_left 5 _, fun l hl x hx ↦ ?_⟩
  have hl5 : 5 ≤ l := (le_max_left 5 _).trans hl
  have hbound : Nat.ceil (4 * |c|) + Nat.ceil (4 * C₀) + 1 ≤ l := (le_max_right 5 _).trans hl
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hc_le : 4 * |c| ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * |c|) ≤ l))
  have hC_le : 4 * C₀ ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * C₀) ≤ l))
  have hC_div : C₀ / (l : ℝ) ^ 2 ≤ C₀ / (l : ℝ) :=
    div_le_div_of_nonneg_left hC₀ hlpos (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ l))
      (by norm_num))
  have hx1 : |x - 1| ≤ (C₀ + |c|) / (l : ℝ) := by
    have htri := abs_add_le (x - (1 + c / (l : ℝ))) (c / (l : ℝ))
    rw [show x - (1 + c / (l : ℝ)) + c / (l : ℝ) = x - 1 by ring, abs_div,
      abs_of_pos hlpos] at htri
    linarith [htri, hx, hC_div, show (C₀ + |c|) / (l : ℝ) = C₀ / (l : ℝ) + |c| / (l : ℝ) by ring]
  have hx_half : |x - 1| ≤ 1 / 2 := hx1.trans ((div_le_iff₀ hlpos).mpr (by linarith))
  refine ⟨by linarith [(abs_le.mp hx_half).1], ?_⟩
  have hbin := one_add_pow_sub_linear_le (hx_half.trans (by norm_num)) n
  rw [show 1 + (x - 1) = x by ring] at hbin
  have h1 : |x ^ n - (1 + (n : ℝ) * (x - 1))| ≤ 2 ^ n * (C₀ + |c|) ^ 2 / (l : ℝ) ^ 2 :=
    hbin.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx1 2)
      (by positivity)).trans_eq (by ring))
  have h2 : |(1 + (n : ℝ) * (x - 1)) - (1 + (n : ℝ) * c / (l : ℝ))| ≤
      (n : ℝ) * C₀ / (l : ℝ) ^ 2 := by
    rw [show (1 + (n : ℝ) * (x - 1)) - (1 + (n : ℝ) * c / (l : ℝ)) =
        (n : ℝ) * (x - (1 + c / (l : ℝ))) by ring, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)).trans_eq (by ring)
  have htri := abs_add_le (x ^ n - (1 + (n : ℝ) * (x - 1)))
    ((1 + (n : ℝ) * (x - 1)) - (1 + (n : ℝ) * c / (l : ℝ)))
  rw [show (x ^ n - (1 + (n : ℝ) * (x - 1))) +
      ((1 + (n : ℝ) * (x - 1)) - (1 + (n : ℝ) * c / (l : ℝ))) =
      x ^ n - (1 + (n : ℝ) * c / (l : ℝ)) by ring] at htri
  linarith [htri, h1, h2, show (2 ^ n * (C₀ + |c|) ^ 2 + (n : ℝ) * C₀) / (l : ℝ) ^ 2 =
    2 ^ n * (C₀ + |c|) ^ 2 / (l : ℝ) ^ 2 + (n : ℝ) * C₀ / (l : ℝ) ^ 2 by ring]

/-- First-order approximation of `(1 + c / l + O(l⁻²)) ^ d` by `1 + d * c / l` for any
`d : ℤ`. -/
theorem zpow_one_add_approx (d : ℤ) (c C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ ≥ 0, ∃ L₀ ≥ 5, ∀ (l : ℕ), L₀ ≤ l → ∀ (x : ℝ),
      |x - (1 + c / (l : ℝ))| ≤ C₀ / (l : ℝ) ^ 2 →
      x ≠ 0 ∧ |x ^ d - (1 + (d : ℝ) * c / (l : ℝ))| ≤ C₁ / (l : ℝ) ^ 2 := by
  by_cases hd : 0 ≤ d
  · obtain ⟨C₁, hC₁, L₀, hL₀, hpow⟩ := pow_one_add_approx d.natAbs c C₀ hC₀
    refine ⟨C₁, hC₁, L₀, hL₀, fun l hl x hx ↦ ?_⟩
    have hdn : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    rw [← hdn, zpow_natCast, Int.cast_natCast]
    exact hpow l hl x hx
  · have hd_neg : d ≤ 0 := le_of_not_ge hd
    let L_inv : ℕ := max 5 (Nat.ceil (4 * |c|) + Nat.ceil (4 * C₀) + 1)
    let C₀' : ℝ := 2 * c ^ 2 + 4 * C₀
    obtain ⟨C₁, hC₁, L₁, hL₁, hpow⟩ := pow_one_add_approx d.natAbs (-c) C₀' (by positivity)
    refine ⟨C₁, hC₁, max L_inv L₁, (le_max_left 5 _).trans (le_max_left _ _), fun l hl x hx ↦ ?_⟩
    have hl_inv : L_inv ≤ l := (le_max_left _ _).trans hl
    have hl5 : 5 ≤ l := (le_max_left 5 _).trans hl_inv
    have hbound : Nat.ceil (4 * |c|) + Nat.ceil (4 * C₀) + 1 ≤ l := (le_max_right 5 _).trans hl_inv
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    have hc_le : 4 * |c| ≤ (l : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * |c|) ≤ l))
    have hC_le : 4 * C₀ ≤ (l : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * C₀) ≤ l))
    have hc_quarter : |c| / (l : ℝ) ≤ 1 / 4 := (div_le_iff₀ hlpos).mpr (by linarith)
    have hC_quarter : C₀ / (l : ℝ) ^ 2 ≤ 1 / 4 :=
      (div_le_div_of_nonneg_left hC₀ hlpos (le_self_pow₀
        (by exact_mod_cast (by omega : 1 ≤ l)) (by norm_num))).trans
        ((div_le_iff₀ hlpos).mpr (by linarith))
    have hx_half : |x - 1| ≤ 1 / 2 := by
      have htri := abs_add_le (x - (1 + c / (l : ℝ))) (c / (l : ℝ))
      rw [show x - (1 + c / (l : ℝ)) + c / (l : ℝ) = x - 1 by ring, abs_div,
        abs_of_pos hlpos] at htri
      linarith
    have hx_pos : 0 < x := by linarith [(abs_le.mp hx_half).1]
    have hxinv_le : |x⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr hx_pos)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [(abs_le.mp hx_half).1])
    have h1c_le : |1 - c / (l : ℝ)| ≤ 2 := by
      have htri := abs_sub_le_add_abs 1 (c / (l : ℝ))
      rw [abs_one, abs_div, abs_of_pos hlpos] at htri; linarith
    have hxinv_approx : |x⁻¹ - (1 + (-c) / (l : ℝ))| ≤ C₀' / (l : ℝ) ^ 2 := by
      rw [show x⁻¹ - (1 + (-c) / (l : ℝ)) =
          x⁻¹ * ((c / (l : ℝ)) ^ 2 - (x - (1 + c / (l : ℝ))) * (1 - c / (l : ℝ))) by
            field_simp [hx_pos.ne', hlpos.ne']; ring, abs_mul]
      have hnum : |(c / (l : ℝ)) ^ 2 - (x - (1 + c / (l : ℝ))) * (1 - c / (l : ℝ))| ≤
          (c ^ 2 + 2 * C₀) / (l : ℝ) ^ 2 := by
        calc |(c / (l : ℝ)) ^ 2 - (x - (1 + c / (l : ℝ))) * (1 - c / (l : ℝ))|
            ≤ |(c / (l : ℝ)) ^ 2| + |(x - (1 + c / (l : ℝ))) * (1 - c / (l : ℝ))| :=
              abs_sub_le_add_abs _ _
          _ = c ^ 2 / (l : ℝ) ^ 2 + |x - (1 + c / (l : ℝ))| * |1 - c / (l : ℝ)| := by
              rw [abs_pow, sq_abs, div_pow, abs_mul]
          _ ≤ c ^ 2 / (l : ℝ) ^ 2 + (C₀ / (l : ℝ) ^ 2) * 2 :=
              add_le_add le_rfl (mul_le_mul hx h1c_le (abs_nonneg _) (by positivity))
          _ = (c ^ 2 + 2 * C₀) / (l : ℝ) ^ 2 := by ring
      exact (mul_le_mul hxinv_le hnum (abs_nonneg _) (by positivity)).trans_eq
        (by simp only [C₀']; ring)
    obtain ⟨_, hbd⟩ := hpow l ((le_max_right _ _).trans hl) x⁻¹ hxinv_approx
    have hdn : -(d.natAbs : ℤ) = d := by omega
    rw [← hdn, zpow_neg, zpow_natCast, ← inv_pow, Int.cast_neg, Int.cast_natCast]
    exact ⟨hx_pos.ne', by simpa [mul_neg, neg_div] using hbd⟩

end RootAndTaylor

/-! ### 2. Real Trace Approximation of `m`-th Roots -/

section TraceApprox

open Polynomial

/-- Leading-plus-subleading real Laurent approximation `R_{a,b,m}(T)` to the trace of an `m`-th
root of `(-1)^(a+b) * ε^a * (ε - 1)^b` at `T = l ^ (1 / m)`. -/
@[expose] noncomputable def approxRmReal (a b m : ℤ) (T : ℝ) : ℝ :=
  T ^ (-a) + (-1 : ℝ) ^ (a + b) * T ^ (-b) + T ^ (a + b) +
    ((b - a : ℝ) / m) * T ^ (-a - m) +
    ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m) +
    ((b : ℝ) / m) * T ^ (a + b - m)

/-- Definitional unfolding of `Ennola.approxRmReal`. -/
theorem approxRmReal_def (a b m : ℤ) (T : ℝ) :
    approxRmReal a b m T =
      T ^ (-a) + (-1 : ℝ) ^ (a + b) * T ^ (-b) + T ^ (a + b) +
        ((b - a : ℝ) / m) * T ^ (-a - m) +
        ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m) +
        ((b : ℝ) / m) * T ^ (a + b - m) := rfl

/-- Dominant exponent `max (-a) (max (-b) (a + b))` of `Ennola.approxRmReal a b m T`. -/
@[expose] def maxExp (a b : ℤ) : ℤ :=
  max (-a) (max (-b) (a + b))

/-- Definitional unfolding of `Ennola.maxExp`. -/
theorem maxExp_def (a b : ℤ) : maxExp a b = max (-a) (max (-b) (a + b)) := rfl

/-- `-a ≤ Ennola.maxExp a b`. -/
theorem neg_left_le_maxExp (a b : ℤ) : -a ≤ maxExp a b := le_max_left _ _

/-- `-b ≤ Ennola.maxExp a b`. -/
theorem neg_right_le_maxExp (a b : ℤ) : -b ≤ maxExp a b :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `a + b ≤ Ennola.maxExp a b`. -/
theorem add_le_maxExp (a b : ℤ) : a + b ≤ maxExp a b :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- For `0 ≤ m` and `T ≥ 1`, `|Ennola.approxRmReal a b m T|` is bounded by `C₀ * T ^ maxExp a b`. -/
theorem abs_approxRmReal_le (a b m : ℤ) (hm : 0 ≤ m) :
    ∃ C₀ > 0, ∀ T ≥ 1, |approxRmReal a b m T| ≤ C₀ * T ^ maxExp a b := by
  let C₀ : ℝ := 3 + |(b - a : ℝ) / m| + |(a - 2 * b : ℝ) / m| + |(b : ℝ) / m|
  refine ⟨C₀, by positivity, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have h1 := zpow_le_zpow_right₀ hT (neg_left_le_maxExp a b)
  have h2 := zpow_le_zpow_right₀ hT (neg_right_le_maxExp a b)
  have h3 := zpow_le_zpow_right₀ hT (add_le_maxExp a b)
  have h4 := zpow_le_zpow_right₀ hT (by linarith [neg_left_le_maxExp a b] : -a - m ≤ maxExp a b)
  have h5 := zpow_le_zpow_right₀ hT (by linarith [neg_right_le_maxExp a b] : -b - m ≤ maxExp a b)
  have h6 := zpow_le_zpow_right₀ hT (by linarith [add_le_maxExp a b] : a + b - m ≤ maxExp a b)
  have hsgn : |(-1 : ℝ) ^ (a + b)| = 1 := by
    rcases Int.even_or_odd (a + b) with he | ho
    · rw [he.neg_one_zpow, abs_one]
    · rw [ho.neg_one_zpow, abs_neg, abs_one]
  have h5_abs : |(-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m| = |(a - 2 * b : ℝ) / m| := by
    rw [mul_div_assoc, abs_mul, hsgn, one_mul]
  rw [approxRmReal_def]
  have htri : |T ^ (-a) + (-1 : ℝ) ^ (a + b) * T ^ (-b) + T ^ (a + b) +
        ((b - a : ℝ) / m) * T ^ (-a - m) +
        ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m) +
        ((b : ℝ) / m) * T ^ (a + b - m)| ≤
      |T ^ (-a)| + |(-1 : ℝ) ^ (a + b) * T ^ (-b)| + |T ^ (a + b)| +
        |((b - a : ℝ) / m) * T ^ (-a - m)| +
        |((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m)| +
        |((b : ℝ) / m) * T ^ (a + b - m)| := by
    linarith [abs_add_le (T ^ (-a) + (-1 : ℝ) ^ (a + b) * T ^ (-b) + T ^ (a + b) +
        ((b - a : ℝ) / m) * T ^ (-a - m) +
        ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m))
        (((b : ℝ) / m) * T ^ (a + b - m)),
      abs_add_le (T ^ (-a) + (-1 : ℝ) ^ (a + b) * T ^ (-b) + T ^ (a + b) +
        ((b - a : ℝ) / m) * T ^ (-a - m))
        (((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m)),
      abs_add_le (T ^ (-a) + (-1 : ℝ) ^ (a + b) * T ^ (-b) + T ^ (a + b))
        (((b - a : ℝ) / m) * T ^ (-a - m)),
      abs_add_le (T ^ (-a) + (-1 : ℝ) ^ (a + b) * T ^ (-b)) (T ^ (a + b)),
      abs_add_le (T ^ (-a)) ((-1 : ℝ) ^ (a + b) * T ^ (-b))]
  refine htri.trans ?_
  simp only [abs_mul, hsgn, one_mul, abs_of_pos (zpow_pos hT_pos _), h5_abs]
  calc T ^ (-a) + T ^ (-b) + T ^ (a + b) + |(b - a : ℝ) / m| * T ^ (-a - m) +
        |(a - 2 * b : ℝ) / m| * T ^ (-b - m) + |(b : ℝ) / m| * T ^ (a + b - m)
      ≤ T ^ maxExp a b + T ^ maxExp a b + T ^ maxExp a b +
        |(b - a : ℝ) / m| * T ^ maxExp a b + |(a - 2 * b : ℝ) / m| * T ^ maxExp a b +
        |(b : ℝ) / m| * T ^ maxExp a b := by gcongr
    _ = C₀ * T ^ maxExp a b := by simp only [C₀]; ring

private lemma mul_one_add_approx (c₁ c₂ C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C₃ ≥ 0, ∃ L₀ ≥ 5, ∀ (l : ℕ), L₀ ≤ l → ∀ (u v : ℝ),
      |u - (1 + c₁ / (l : ℝ))| ≤ C₁ / (l : ℝ) ^ 2 →
      |v - (1 + c₂ / (l : ℝ))| ≤ C₂ / (l : ℝ) ^ 2 →
      |u * v - (1 + (c₁ + c₂) / (l : ℝ))| ≤ C₃ / (l : ℝ) ^ 2 := by
  refine ⟨2 * C₂ + 2 * C₁ + |c₁ * c₂|, by positivity,
    max 5 (Nat.ceil (2 * |c₁|) + Nat.ceil (2 * C₁) + Nat.ceil (2 * |c₂|) + 1),
    le_max_left 5 _, fun l hl u v hu hv ↦ ?_⟩
  have hl5 : 5 ≤ l := (le_max_left 5 _).trans hl
  have hbound : Nat.ceil (2 * |c₁|) + Nat.ceil (2 * C₁) + Nat.ceil (2 * |c₂|) + 1 ≤ l :=
    (le_max_right 5 _).trans hl
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hc1_le : 2 * |c₁| ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |c₁|) ≤ l))
  have hC1_le : 2 * C₁ ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * C₁) ≤ l))
  have hc2_le : 2 * |c₂| ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |c₂|) ≤ l))
  have hc1_half : |c₁| / (l : ℝ) ≤ 1 / 2 := (div_le_iff₀ hlpos).mpr (by linarith)
  have hC1_half : C₁ / (l : ℝ) ^ 2 ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left hC₁ hlpos (le_self_pow₀
      (by exact_mod_cast (by omega : 1 ≤ l)) (by norm_num))).trans
      ((div_le_iff₀ hlpos).mpr (by linarith))
  have hc2_half : |c₂| / (l : ℝ) ≤ 1 / 2 := (div_le_iff₀ hlpos).mpr (by linarith)
  have hu_le : |u| ≤ 2 := by
    have htri := abs_add_le (u - (1 + c₁ / (l : ℝ))) (1 + c₁ / (l : ℝ))
    have htri2 := abs_add_le (1 : ℝ) (c₁ / (l : ℝ))
    rw [show u - (1 + c₁ / (l : ℝ)) + (1 + c₁ / (l : ℝ)) = u by ring] at htri
    rw [abs_one, abs_div, abs_of_pos hlpos] at htri2; linarith
  have h1c2_le : |1 + c₂ / (l : ℝ)| ≤ 2 := by
    have htri := abs_add_le (1 : ℝ) (c₂ / (l : ℝ))
    rw [abs_one, abs_div, abs_of_pos hlpos] at htri; linarith
  calc |u * v - (1 + (c₁ + c₂) / (l : ℝ))|
      = |u * (v - (1 + c₂ / (l : ℝ))) + (u - (1 + c₁ / (l : ℝ))) * (1 + c₂ / (l : ℝ)) +
          (c₁ * c₂) / (l : ℝ) ^ 2| := by congr 1; field_simp [hlpos.ne']; ring
    _ ≤ |u * (v - (1 + c₂ / (l : ℝ)))| + |(u - (1 + c₁ / (l : ℝ))) * (1 + c₂ / (l : ℝ))| +
          |(c₁ * c₂) / (l : ℝ) ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |u| * |v - (1 + c₂ / (l : ℝ))| + |u - (1 + c₁ / (l : ℝ))| * |1 + c₂ / (l : ℝ)| +
          |c₁ * c₂| / (l : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hlpos 2)]
    _ ≤ 2 * (C₂ / (l : ℝ) ^ 2) + (C₁ / (l : ℝ) ^ 2) * 2 + |c₁ * c₂| / (l : ℝ) ^ 2 :=
        add_le_add (add_le_add (mul_le_mul hu_le hv (abs_nonneg _) (by positivity))
          (mul_le_mul hu h1c2_le (abs_nonneg _) (by positivity))) le_rfl
    _ = (2 * C₂ + 2 * C₁ + |c₁ * c₂|) / (l : ℝ) ^ 2 := by ring

private lemma embedding_root_approx (a b : ℤ) (m : ℕ) (hm : Odd m) (c₁ c₂ C₁ C₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C' ≥ 0, ∃ L₀ ≥ 5, ∀ (l : ℕ), L₀ ≤ l →
      ∀ (s : ℝ), s ∈ ({-1, 1} : Set ℝ) → ∀ (e : ℤ) (x u v : ℝ),
        0 < u → 0 < v → x ^ m = s * (l : ℝ) ^ e * (u ^ a * v ^ b) →
        |u - (1 + c₁ / (l : ℝ))| ≤ C₁ / (l : ℝ) ^ 2 →
        |v - (1 + c₂ / (l : ℝ))| ≤ C₂ / (l : ℝ) ^ 2 →
        let T : ℝ := (l : ℝ) ^ (1 / (m : ℝ))
        |x - (s * T ^ e + (s * ((a : ℝ) * c₁ + (b : ℝ) * c₂) / (m : ℝ)) * T ^ (e - (m : ℤ)))| ≤
          C' * T ^ (e - 2 * (m : ℤ)) := by
  obtain ⟨Ca, hCa, La, hLa, ha_approx⟩ := zpow_one_add_approx a c₁ C₁ hC₁
  obtain ⟨Cb, hCb, Lb, hLb, hb_approx⟩ := zpow_one_add_approx b c₂ C₂ hC₂
  obtain ⟨Cab, hCab, Lab, hLab, hab_approx⟩ :=
    mul_one_add_approx ((a : ℝ) * c₁) ((b : ℝ) * c₂) Ca Cb hCa hCb
  obtain ⟨Cm, hCm, Lm, hLm, hm_approx⟩ :=
    rpow_inv_approx m hm.pos ((a : ℝ) * c₁ + (b : ℝ) * c₂) Cab hCab
  refine ⟨Cm, hCm, max La (max Lb (max Lab Lm)), hLa.trans (le_max_left _ _),
    fun l hl s hs e x u v hu hv hpow hu_app hv_app ↦ ?_⟩
  dsimp only
  have hlLa : La ≤ l := (le_max_left _ _).trans hl
  have hlLb : Lb ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hlLab : Lab ≤ l :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hl)
  have hlLm : Lm ≤ l :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hl)
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.pos
  set T : ℝ := (l : ℝ) ^ (1 / (m : ℝ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hlpos _
  have hTm : T ^ (m : ℤ) = (l : ℝ) := by
    rw [zpow_natCast, show T = (l : ℝ) ^ (1 / (m : ℝ)) from rfl,
      ← Real.rpow_natCast, ← Real.rpow_mul hlpos.le, one_div_mul_cancel hmpos.ne', Real.rpow_one]
  have hy_pos : 0 < (l : ℝ) ^ e * (u ^ a * v ^ b) :=
    mul_pos (zpow_pos hlpos e) (mul_pos (zpow_pos hu a) (zpow_pos hv b))
  have hx_eq : x = s * ((l : ℝ) ^ e * (u ^ a * v ^ b)) ^ (1 / (m : ℝ)) :=
    eq_sign_mul_rpow_of_pow_eq hm hs hy_pos (by rw [hpow, mul_assoc])
  have hx_split : x = s * T ^ e * (u ^ a * v ^ b) ^ (1 / (m : ℝ)) := by
    rw [hx_eq, Real.mul_rpow (zpow_pos hlpos e).le (mul_pos (zpow_pos hu a) (zpow_pos hv b)).le,
      show ((l : ℝ) ^ e) ^ (1 / (m : ℝ)) = T ^ e by
        rw [show T = (l : ℝ) ^ (1 / (m : ℝ)) from rfl, Real.rpow_zpow_comm hlpos.le _ e],
      mul_assoc]
  have hroot := hm_approx l hlLm (u ^ a * v ^ b) (mul_pos (zpow_pos hu a) (zpow_pos hv b))
    (hab_approx l hlLab (u ^ a) (v ^ b)
      (ha_approx l hlLa u hu_app).2 (hb_approx l hlLb v hv_app).2)
  have hs_abs : |s| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> norm_num
  have hTe_sub : T ^ e * (1 / (l : ℝ)) = T ^ (e - (m : ℤ)) := by
    rw [← hTm, one_div, ← zpow_neg, ← zpow_add₀ hT_pos.ne', sub_eq_add_neg]
  have hTe_sub2 : T ^ e / (l : ℝ) ^ 2 = T ^ (e - 2 * (m : ℤ)) := by
    rw [div_eq_mul_inv, ← hTm, zpow_natCast, ← pow_mul, ← zpow_natCast T, ← zpow_neg,
      ← zpow_add₀ hT_pos.ne']
    congr 2; push_cast; ring
  have hlin : s * T ^ e + (s * ((a : ℝ) * c₁ + (b : ℝ) * c₂) / (m : ℝ)) * T ^ (e - (m : ℤ)) =
      s * T ^ e * (1 + ((a : ℝ) * c₁ + (b : ℝ) * c₂) / ((m : ℝ) * (l : ℝ))) := by
    rw [← hTe_sub]; ring
  rw [hx_split, hlin, ← mul_sub, abs_mul, abs_mul, hs_abs, one_mul,
    abs_of_pos (zpow_pos hT_pos e)]
  calc T ^ e * |(u ^ a * v ^ b) ^ (1 / (m : ℝ)) -
        (1 + ((a : ℝ) * c₁ + (b : ℝ) * c₂) / ((m : ℝ) * (l : ℝ)))|
      ≤ T ^ e * (Cm / (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hroot (zpow_pos hT_pos e).le
    _ = Cm * T ^ (e - 2 * (m : ℤ)) := by rw [← hTe_sub2]; ring

private lemma neg_one_zpow_mem_pair (k : ℤ) : ((-1 : ℝ) ^ k) ∈ ({-1, 1} : Set ℝ) := by
  rcases Int.even_or_odd k with he | ho
  · simp [he.neg_one_zpow]
  · simp [ho.neg_one_zpow]

private lemma neg_one_zpow_cancel (a b : ℤ) :
    (-1 : ℝ) ^ (a + b) * (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    show a + b + a + b = 2 * (a + b) by ring, zpow_mul]
  norm_num

private lemma sig_unit_pow_eval {l : ℤ} {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℝ) (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0)
    (a b : ℤ) (m : ℕ) (η : (𝓞 K)ˣ)
    (hη : η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
      ennolaUnitSubOne ε hε ^ b) :
    (σ ((η : 𝓞 K) : K)) ^ m =
      (-1 : ℝ) ^ (a + b) * (σ (ε : K)) ^ a * (σ (ε : K) - 1) ^ b := by
  let f : 𝓞 K →+* ℝ := σ.comp (algebraMap (𝓞 K) K)
  let φ : (𝓞 K)ˣ →* ℝˣ := Units.map f.toMonoidHom
  have h1 : φ (-1 : (𝓞 K)ˣ) = (-1 : ℝˣ) := by ext; simp [φ, f]
  have h2 : ((φ (ennolaUnit ε hε) : ℝˣ) : ℝ) = σ (ε : K) := by
    change σ (algebraMap (𝓞 K) K ((ennolaUnit ε hε : 𝓞 K))) = _
    rw [coe_ennolaUnit]
  have h3 : ((φ (ennolaUnitSubOne ε hε) : ℝˣ) : ℝ) = σ (ε : K) - 1 := by
    change σ (algebraMap (𝓞 K) K ((ennolaUnitSubOne ε hε : 𝓞 K))) = _
    rw [coe_ennolaUnitSubOne, map_sub, map_one, map_sub, map_one]
  have hmap := congrArg (fun u : (𝓞 K)ˣ ↦ ((φ u : ℝˣ) : ℝ)) hη
  rw [map_pow, Units.val_pow_eq_pow_val] at hmap
  simp only [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, h1, h2, h3] at hmap
  simpa [φ, f] using hmap

private lemma isRoot_map_real_of_embedding {l : ℤ} {K : Type*} [Field K]
    (σ : K →+* ℝ) {ε : 𝓞 K} (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot (σ (ε : K)) := by
  rw [IsRoot.def, eval_map]
  have hring : σ.comp (algebraMap ℤ K) = Int.castRingHom ℝ := RingHom.ext_int _ _
  rw [← hring, ← Polynomial.hom_eval₂, ← aeval_def, hε, map_zero]

private lemma trace_eta_approx_single (a b : ℤ) (m : ℕ) (hm : Odd m) :
    ∃ C > 0, ∃ L₀ ≥ 5, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) (η : (𝓞 K)ˣ),
          η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
            ennolaUnitSubOne ε hε ^ b →
          let T : ℝ := (l : ℝ) ^ (1 / (m : ℝ))
          |(Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) - approxRmReal a b m T| ≤
            C * T ^ (maxExp a b - 2 * (m : ℤ)) := by
  obtain ⟨C₁, hC₁, L₁, hL₁, hE1⟩ :=
    embedding_root_approx a b m hm 1 (-2) 4 10 (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, L₂, hL₂, hE2⟩ :=
    embedding_root_approx a b m hm (-1) 1 10 3 (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, L₃, hL₃, hE3⟩ :=
    embedding_root_approx a b m hm 0 1 11 11 (by norm_num) (by norm_num)
  refine ⟨C₁ + C₂ + C₃ + 1, by positivity, max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _),
    fun l hl K _ _ hfin ε hε η hη ↦ ?_⟩
  dsimp only
  have hl1 : L₁ ≤ l := (le_max_left _ _).trans hl
  have hl2 : L₂ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hl3 : L₃ ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have hl5 : 5 ≤ l := hL₁.trans hl1
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hl1_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
  set T : ℝ := (l : ℝ) ^ (1 / (m : ℝ))
  have hT_ge1 : 1 ≤ T := Real.one_le_rpow hl1_real (by positivity)
  obtain ⟨σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, htr, -⟩ :=
    realEmbeddings_of_aeval (by exact_mod_cast (by omega : 3 ≤ l)) hfin hε
  obtain ⟨ha₁, ha₂, ha₃⟩ := ennolaPoly_real_roots_approx (by exact_mod_cast hl5) hσ₁ hσ₂ hσ₃
    (isRoot_map_real_of_embedding σ₁ hε) (isRoot_map_real_of_embedding σ₂ hε)
    (isRoot_map_real_of_embedding σ₃ hε)
  simp only [Int.cast_natCast] at ha₁ ha₂ ha₃ hσ₃
  have h10_5 : 10 / (l : ℝ) ^ 3 ≤ 2 / (l : ℝ) ^ 2 := by
    have hl5r : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl5
    rw [show 10 / (l : ℝ) ^ 3 = (10 / (l : ℝ)) / (l : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hlpos).mpr (by linarith)) (by positivity)
  have h1_le : 1 / (l : ℝ) ^ 3 ≤ 1 / (l : ℝ) ^ 2 := by
    rw [show 1 / (l : ℝ) ^ 3 = (1 / (l : ℝ)) / (l : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right ((div_le_one hlpos).mpr hl1_real) (by positivity)
  have h1_res := hE1 l hl1 ((-1 : ℝ) ^ (a + b)) (neg_one_zpow_mem_pair (a + b)) (-b)
    (σ₁ ((η : 𝓞 K) : K)) (σ₁ (ε : K)) ((l : ℝ) * (σ₁ (ε : K) - 1))
    (by linarith [hσ₁.1]) (mul_pos hlpos (by linarith [hσ₁.1]))
    (by
      have hcancel : (l : ℝ) ^ (-b) * (l : ℝ) ^ b = 1 := by
        rw [← zpow_add₀ hlpos.ne', neg_add_cancel, zpow_zero]
      rw [sig_unit_pow_eval σ₁ ε hε a b m η hη, mul_zpow]
      calc (-1 : ℝ) ^ (a + b) * σ₁ (ε : K) ^ a * (σ₁ (ε : K) - 1) ^ b
          = (-1 : ℝ) ^ (a + b) * (σ₁ (ε : K) ^ a *
              (((l : ℝ) ^ (-b) * (l : ℝ) ^ b) * (σ₁ (ε : K) - 1) ^ b)) := by rw [hcancel]; ring
        _ = _ := by ring)
    (by
      have htri := abs_sub_le_add_abs (σ₁ (ε : K) - (1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2))
        (2 / (l : ℝ) ^ 2)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 / (l : ℝ) ^ 2 by positivity)] at htri
      rw [show σ₁ (ε : K) - (1 + 1 / (l : ℝ)) =
          σ₁ (ε : K) - (1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2) - 2 / (l : ℝ) ^ 2 by ring]
      exact (htri.trans (add_le_add (ha₁.trans h10_5) le_rfl)).trans_eq (by ring))
    (by
      rw [show (l : ℝ) * (σ₁ (ε : K) - 1) - (1 + (-2 : ℝ) / (l : ℝ)) =
          (l : ℝ) * (σ₁ (ε : K) - (1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2)) by
            field_simp [hlpos.ne']; ring, abs_mul, abs_of_pos hlpos]
      exact (mul_le_mul_of_nonneg_left ha₁ hlpos.le).trans_eq (by field_simp [hlpos.ne']))
  have h2_res := hE2 l hl2 1 (by simp) (-a)
    (σ₂ ((η : 𝓞 K) : K)) ((l : ℝ) * (-σ₂ (ε : K))) (1 - σ₂ (ε : K))
    (mul_pos hlpos (by linarith [hσ₂.2])) (by linarith [hσ₂.2])
    (by
      have h2a : σ₂ (ε : K) ^ a =
          (-1 : ℝ) ^ a * (l : ℝ) ^ (-a) * ((l : ℝ) * (-σ₂ (ε : K))) ^ a := by
        calc σ₂ (ε : K) ^ a
            = (((-1 : ℝ) * (l : ℝ)⁻¹) * ((l : ℝ) * (-σ₂ (ε : K)))) ^ a := by
              congr 1; field_simp [hlpos.ne']
          _ = (-1 : ℝ) ^ a * (l : ℝ) ^ (-a) * ((l : ℝ) * (-σ₂ (ε : K))) ^ a := by
              rw [mul_zpow, mul_zpow, inv_zpow, ← zpow_neg]
      have h2b : (σ₂ (ε : K) - 1) ^ b = (-1 : ℝ) ^ b * (1 - σ₂ (ε : K)) ^ b := by
        rw [show σ₂ (ε : K) - 1 = (-1 : ℝ) * (1 - σ₂ (ε : K)) by ring, mul_zpow]
      rw [sig_unit_pow_eval σ₂ ε hε a b m η hη, h2a, h2b]
      calc (-1 : ℝ) ^ (a + b) * ((-1 : ℝ) ^ a * (l : ℝ) ^ (-a) *
              ((l : ℝ) * (-σ₂ (ε : K))) ^ a) * ((-1 : ℝ) ^ b * (1 - σ₂ (ε : K)) ^ b)
          = ((-1 : ℝ) ^ (a + b) * (-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (l : ℝ) ^ (-a) *
              (((l : ℝ) * (-σ₂ (ε : K))) ^ a * (1 - σ₂ (ε : K)) ^ b) := by ring
        _ = _ := by rw [neg_one_zpow_cancel])
    (by
      rw [show (l : ℝ) * (-σ₂ (ε : K)) - (1 + (-1 : ℝ) / (l : ℝ)) =
          -(l : ℝ) * (σ₂ (ε : K) - (-1 / (l : ℝ) + 1 / (l : ℝ) ^ 2)) by
            field_simp [hlpos.ne']; ring, abs_mul, abs_neg, abs_of_pos hlpos]
      exact (mul_le_mul_of_nonneg_left ha₂ hlpos.le).trans_eq (by field_simp [hlpos.ne']))
    (by
      have htri := abs_sub_le_add_abs (-(σ₂ (ε : K) - (-1 / (l : ℝ) + 1 / (l : ℝ) ^ 2)))
        (1 / (l : ℝ) ^ 2)
      rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (l : ℝ) ^ 2 by positivity)] at htri
      rw [show (1 - σ₂ (ε : K)) - (1 + (1 : ℝ) / (l : ℝ)) =
          -(σ₂ (ε : K) - (-1 / (l : ℝ) + 1 / (l : ℝ) ^ 2)) - 1 / (l : ℝ) ^ 2 by ring]
      exact (htri.trans (add_le_add (ha₂.trans h10_5) le_rfl)).trans_eq (by ring))
  have h3_u_app : |(-σ₃ (ε : K)) / (l : ℝ) - (1 + (0 : ℝ) / (l : ℝ))| ≤ 11 / (l : ℝ) ^ 2 := by
    rw [show (-σ₃ (ε : K)) / (l : ℝ) - (1 + (0 : ℝ) / (l : ℝ)) =
        -(σ₃ (ε : K) - (-(l : ℝ) + 1 / (l : ℝ) ^ 2)) / (l : ℝ) - 1 / (l : ℝ) ^ 3 by
          field_simp [hlpos.ne']; ring]
    have hdiv_ha3 : |-(σ₃ (ε : K) - (-(l : ℝ) + 1 / (l : ℝ) ^ 2)) / (l : ℝ)| ≤
        10 / (l : ℝ) ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hlpos]
      calc |σ₃ (ε : K) - (-(l : ℝ) + 1 / (l : ℝ) ^ 2)| / (l : ℝ)
          ≤ (10 / (l : ℝ) ^ 3) / (l : ℝ) := div_le_div_of_nonneg_right ha₃ hlpos.le
        _ = (10 / (l : ℝ) ^ 2) / (l : ℝ) ^ 2 := by ring
        _ ≤ 10 / (l : ℝ) ^ 2 := div_le_self (by positivity) (one_le_pow₀ hl1_real)
    have htri := abs_sub_le_add_abs (-(σ₃ (ε : K) - (-(l : ℝ) + 1 / (l : ℝ) ^ 2)) / (l : ℝ))
      (1 / (l : ℝ) ^ 3)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / (l : ℝ) ^ 3 by positivity)] at htri
    exact (htri.trans (add_le_add hdiv_ha3 h1_le)).trans_eq (by ring)
  have h3_res := hE3 l hl3 1 (by simp) (a + b)
    (σ₃ ((η : 𝓞 K) : K)) ((-σ₃ (ε : K)) / (l : ℝ)) ((1 - σ₃ (ε : K)) / (l : ℝ))
    (div_pos (by linarith [hσ₃.2]) hlpos) (div_pos (by linarith [hσ₃.2]) hlpos)
    (by
      have h3a : σ₃ (ε : K) ^ a =
          (-1 : ℝ) ^ a * (l : ℝ) ^ a * ((-σ₃ (ε : K)) / (l : ℝ)) ^ a := by
        calc σ₃ (ε : K) ^ a
            = (((-1 : ℝ) * (l : ℝ)) * ((-σ₃ (ε : K)) / (l : ℝ))) ^ a := by
              congr 1; field_simp [hlpos.ne']
          _ = (-1 : ℝ) ^ a * (l : ℝ) ^ a * ((-σ₃ (ε : K)) / (l : ℝ)) ^ a := by
              rw [mul_zpow, mul_zpow]
      have h3b : (σ₃ (ε : K) - 1) ^ b =
          (-1 : ℝ) ^ b * (l : ℝ) ^ b * ((1 - σ₃ (ε : K)) / (l : ℝ)) ^ b := by
        calc (σ₃ (ε : K) - 1) ^ b
            = (((-1 : ℝ) * (l : ℝ)) * ((1 - σ₃ (ε : K)) / (l : ℝ))) ^ b := by
              congr 1; field_simp [hlpos.ne']; ring
          _ = (-1 : ℝ) ^ b * (l : ℝ) ^ b * ((1 - σ₃ (ε : K)) / (l : ℝ)) ^ b := by
              rw [mul_zpow, mul_zpow]
      rw [sig_unit_pow_eval σ₃ ε hε a b m η hη, h3a, h3b, zpow_add₀ hlpos.ne']
      calc (-1 : ℝ) ^ (a + b) * ((-1 : ℝ) ^ a * (l : ℝ) ^ a * ((-σ₃ (ε : K)) / (l : ℝ)) ^ a) *
            ((-1 : ℝ) ^ b * (l : ℝ) ^ b * ((1 - σ₃ (ε : K)) / (l : ℝ)) ^ b)
          = ((-1 : ℝ) ^ (a + b) * (-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * ((l : ℝ) ^ a * (l : ℝ) ^ b) *
              (((-σ₃ (ε : K)) / (l : ℝ)) ^ a * ((1 - σ₃ (ε : K)) / (l : ℝ)) ^ b) := by ring
        _ = _ := by rw [neg_one_zpow_cancel])
    h3_u_app
    (by
      rw [show (1 - σ₃ (ε : K)) / (l : ℝ) - (1 + (1 : ℝ) / (l : ℝ)) =
          (-σ₃ (ε : K)) / (l : ℝ) - (1 + (0 : ℝ) / (l : ℝ)) by field_simp [hlpos.ne']; ring]
      exact h3_u_app)
  have hbd1 : |σ₁ ((η : 𝓞 K) : K) - ((-1 : ℝ) ^ (a + b) * T ^ (-b) +
      ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m))| ≤
      C₁ * T ^ (maxExp a b - 2 * (m : ℤ)) :=
    (by convert h1_res using 2; ring : |σ₁ ((η : 𝓞 K) : K) - _| ≤ _).trans
      (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ hT_ge1 (by linarith [neg_right_le_maxExp a b])) hC₁)
  have hbd2 : |σ₂ ((η : 𝓞 K) : K) - (T ^ (-a) + ((b - a : ℝ) / m) * T ^ (-a - m))| ≤
      C₂ * T ^ (maxExp a b - 2 * (m : ℤ)) :=
    (by convert h2_res using 2; ring : |σ₂ ((η : 𝓞 K) : K) - _| ≤ _).trans
      (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ hT_ge1 (by linarith [neg_left_le_maxExp a b])) hC₂)
  have hbd3 : |σ₃ ((η : 𝓞 K) : K) - (T ^ (a + b) + ((b : ℝ) / m) * T ^ (a + b - m))| ≤
      C₃ * T ^ (maxExp a b - 2 * (m : ℤ)) :=
    (by convert h3_res using 2; ring : |σ₃ ((η : 𝓞 K) : K) - _| ≤ _).trans
      (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ hT_ge1 (by linarith [add_le_maxExp a b])) hC₃)
  have hcomb : (Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) - approxRmReal a b m T =
      (σ₁ ((η : 𝓞 K) : K) - ((-1 : ℝ) ^ (a + b) * T ^ (-b) +
        ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m))) +
      (σ₂ ((η : 𝓞 K) : K) - (T ^ (-a) + ((b - a : ℝ) / m) * T ^ (-a - m))) +
      (σ₃ ((η : 𝓞 K) : K) - (T ^ (a + b) + ((b : ℝ) / m) * T ^ (a + b - m))) := by
    rw [htr ((η : 𝓞 K) : K), approxRmReal_def]; push_cast; ring
  have htri : |(Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) - approxRmReal a b m T| ≤
      (C₁ + C₂ + C₃) * T ^ (maxExp a b - 2 * (m : ℤ)) := by
    rw [hcomb]; linarith [abs_add_le
      ((σ₁ ((η : 𝓞 K) : K) - ((-1 : ℝ) ^ (a + b) * T ^ (-b) +
          ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m))) +
        (σ₂ ((η : 𝓞 K) : K) - (T ^ (-a) + ((b - a : ℝ) / m) * T ^ (-a - m))))
      (σ₃ ((η : 𝓞 K) : K) - (T ^ (a + b) + ((b : ℝ) / m) * T ^ (a + b - m))),
      abs_add_le (σ₁ ((η : 𝓞 K) : K) - ((-1 : ℝ) ^ (a + b) * T ^ (-b) +
        ((-1 : ℝ) ^ (a + b) * (a - 2 * b : ℝ) / m) * T ^ (-b - m)))
        (σ₂ ((η : 𝓞 K) : K) - (T ^ (-a) + ((b - a : ℝ) / m) * T ^ (-a - m)))]
  exact htri.trans (mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg (by linarith) _))

/-- Real trace approximation for both an odd `m`-th root `η` of
`(-1)^(a+b) * ε^a * (ε - 1)^b` and its inverse `η⁻¹`. -/
theorem trace_eta_approx (a b : ℤ) (m : ℕ) (hm : Odd m) :
    ∃ C > 0, ∃ L₀ ≥ 5, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) (η : (𝓞 K)ˣ),
          η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
            ennolaUnitSubOne ε hε ^ b →
          let T : ℝ := (l : ℝ) ^ (1 / (m : ℝ))
          |(Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) - approxRmReal a b m T| ≤
              C * T ^ (maxExp a b - 2 * (m : ℤ)) ∧
            |(Algebra.trace ℚ K (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) : ℝ) -
                approxRmReal (-a) (-b) m T| ≤
              C * T ^ (maxExp (-a) (-b) - 2 * (m : ℤ)) := by
  obtain ⟨C₁, hC₁, L₁, hL₁, hp1⟩ := trace_eta_approx_single a b m hm
  obtain ⟨C₂, hC₂, L₂, hL₂, hp2⟩ := trace_eta_approx_single (-a) (-b) m hm
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), max L₁ L₂,
    hL₁.trans (le_max_left _ _), fun l hl K _ _ hfin ε hε η hη ↦ ?_⟩
  have hl1 : L₁ ≤ l := (le_max_left _ _).trans hl
  have hl2 : L₂ ≤ l := (le_max_right _ _).trans hl
  have hT_nn : 0 ≤ ((l : ℝ) ^ (1 / (m : ℝ))) ^ (maxExp a b - 2 * (m : ℤ)) :=
    zpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg l) _) _
  have hT_nn' : 0 ≤ ((l : ℝ) ^ (1 / (m : ℝ))) ^ (maxExp (-a) (-b) - 2 * (m : ℤ)) :=
    zpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg l) _) _
  have hη_inv : (η⁻¹) ^ m = (-1 : (𝓞 K)ˣ) ^ (-a + -b) * ennolaUnit ε hε ^ (-a) *
      ennolaUnitSubOne ε hε ^ (-b) := by
    rw [inv_pow, hη, mul_inv, mul_inv, ← zpow_neg, ← zpow_neg, ← zpow_neg,
      show -(a + b) = -a + -b by ring]
  refine ⟨(hp1 l hl1 hfin ε hε η hη).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hT_nn),
    (hp2 l hl2 hfin ε hε η⁻¹ hη_inv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hT_nn')⟩

end TraceApprox

/-! ### 3. Weighted-Degree Multivariate Polynomial Lipschitz Bound -/

section PolynomialLipschitz

open MvPolynomial

private lemma abs_pow_sub_pow_mul_le {p : ℕ} {T X₀ δX C_X E_X : ℝ} {dX : ℤ} {m : ℕ}
    (hT : 1 ≤ T) (hEX : 0 ≤ E_X) (hX₀ : |X₀| ≤ C_X * T ^ dX)
    (hδX : |δX| ≤ E_X * T ^ (dX - 2 * (m : ℤ))) :
    |(X₀ + δX) ^ p - X₀ ^ p| ≤
      E_X * (p : ℝ) * (C_X + E_X) ^ (p - 1) * T ^ ((p : ℤ) * dX - 2 * (m : ℤ)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp
  · have hTX_le : T ^ (dX - 2 * (m : ℤ)) ≤ T ^ dX := zpow_le_zpow_right₀ hT (by omega)
    have hA_le : |X₀ + δX| ≤ (C_X + E_X) * T ^ dX := by
      calc |X₀ + δX| ≤ |X₀| + |δX| := abs_add_le _ _
        _ ≤ C_X * T ^ dX + E_X * T ^ (dX - 2 * (m : ℤ)) := add_le_add hX₀ hδX
        _ ≤ C_X * T ^ dX + E_X * T ^ dX := add_le_add le_rfl (mul_le_mul_of_nonneg_left hTX_le hEX)
        _ = (C_X + E_X) * T ^ dX := by ring
    have hmax : max |X₀ + δX| |X₀| ≤ (C_X + E_X) * T ^ dX :=
      max_le hA_le (hX₀.trans (mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hT_pos _).le))
    have hpx := abs_pow_sub_pow_le (X₀ + δX) X₀ p
    rw [add_sub_cancel_left] at hpx
    calc |(X₀ + δX) ^ p - X₀ ^ p|
        ≤ (E_X * T ^ (dX - 2 * (m : ℤ))) * (p : ℝ) * ((C_X + E_X) * T ^ dX) ^ (p - 1) :=
          hpx.trans (mul_le_mul (mul_le_mul hδX le_rfl (Nat.cast_nonneg _) (by positivity))
            (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _)
            (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity))
      _ = E_X * (p : ℝ) * (C_X + E_X) ^ (p - 1) *
            (T ^ (dX - 2 * (m : ℤ)) * (T ^ dX) ^ (p - 1)) := by rw [mul_pow]; ring
      _ = E_X * (p : ℝ) * (C_X + E_X) ^ (p - 1) * T ^ ((p : ℤ) * dX - 2 * (m : ℤ)) := by
          rw [← zpow_natCast (T ^ dX) (p - 1), ← zpow_mul, ← zpow_add₀ hT_pos.ne']
          congr 2
          have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          rw [hp1]; ring

private lemma abs_add_pow_le {q : ℕ} {T Y₀ δY C_Y E_Y : ℝ} {dY : ℤ} {m : ℕ}
    (hT : 1 ≤ T) (hEY : 0 ≤ E_Y) (hY₀ : |Y₀| ≤ C_Y * T ^ dY)
    (hδY : |δY| ≤ E_Y * T ^ (dY - 2 * (m : ℤ))) :
    |(Y₀ + δY) ^ q| ≤ (C_Y + E_Y) ^ q * T ^ ((q : ℤ) * dY) := by
  have hTY_le : T ^ (dY - 2 * (m : ℤ)) ≤ T ^ dY := zpow_le_zpow_right₀ hT (by omega)
  have hB_le : |Y₀ + δY| ≤ (C_Y + E_Y) * T ^ dY := by
    calc |Y₀ + δY| ≤ |Y₀| + |δY| := abs_add_le _ _
      _ ≤ C_Y * T ^ dY + E_Y * T ^ (dY - 2 * (m : ℤ)) := add_le_add hY₀ hδY
      _ ≤ C_Y * T ^ dY + E_Y * T ^ dY := add_le_add le_rfl (mul_le_mul_of_nonneg_left hTY_le hEY)
      _ = (C_Y + E_Y) * T ^ dY := by ring
  rw [abs_pow]
  calc |Y₀ + δY| ^ q ≤ ((C_Y + E_Y) * T ^ dY) ^ q := pow_le_pow_left₀ (abs_nonneg _) hB_le _
    _ = (C_Y + E_Y) ^ q * T ^ ((q : ℤ) * dY) := by
        rw [mul_pow, ← zpow_natCast (T ^ dY) q, ← zpow_mul, mul_comm dY (q : ℤ)]

/-- Weighted-degree Lipschitz bound for evaluating `F : MvPolynomial (Fin 2) ℤ` over `ℝ`. -/
theorem abs_aeval_sub_aeval_le_of_weightedDeg (F : MvPolynomial (Fin 2) ℤ)
    (dX dY M : ℤ) (hdeg : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M)
    (C_X C_Y E_X E_Y : ℝ) (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y)
    (hEX : 0 ≤ E_X) (hEY : 0 ≤ E_Y) :
    ∃ C_F ≥ 0, ∀ (m : ℕ) (T X₀ Y₀ δX δY : ℝ), 1 ≤ T →
      |X₀| ≤ C_X * T ^ dX → |Y₀| ≤ C_Y * T ^ dY →
      |δX| ≤ E_X * T ^ (dX - 2 * (m : ℤ)) →
      |δY| ≤ E_Y * T ^ (dY - 2 * (m : ℤ)) →
      |aeval ![X₀ + δX, Y₀ + δY] F - aeval ![X₀, Y₀] F| ≤
        C_F * T ^ (M - 2 * (m : ℤ)) := by
  let termC (α : Fin 2 →₀ ℕ) : ℝ :=
    |(F.coeff α : ℝ)| *
      (E_X * (α 0 : ℝ) * (C_X + E_X) ^ (α 0 - 1) * (C_Y + E_Y) ^ (α 1) +
       C_X ^ (α 0) * E_Y * (α 1 : ℝ) * (C_Y + E_Y) ^ (α 1 - 1))
  let C_F : ℝ := ∑ α ∈ F.support, termC α
  refine ⟨C_F, Finset.sum_nonneg fun α _ ↦ by dsimp only [termC]; positivity,
    fun m T X₀ Y₀ δX δY hT hX₀ hY₀ hδX hδY ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have heval_sum (x y : ℝ) :
      aeval ![x, y] F = ∑ α ∈ F.support, (F.coeff α : ℝ) * (x ^ α 0 * y ^ α 1) := by
    conv_lhs => rw [F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp
  rw [heval_sum, heval_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ α ∈ F.support,
      |(F.coeff α : ℝ) * ((X₀ + δX) ^ α 0 * (Y₀ + δY) ^ α 1) -
          (F.coeff α : ℝ) * (X₀ ^ α 0 * Y₀ ^ α 1)| ≤
        termC α * T ^ (M - 2 * (m : ℤ)) := by
    intro α hα
    have hα_deg : (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := hdeg α hα
    have hT_exp : T ^ ((α 0 : ℤ) * dX + (α 1 : ℤ) * dY - 2 * (m : ℤ)) ≤
        T ^ (M - 2 * (m : ℤ)) := zpow_le_zpow_right₀ hT (by linarith)
    rw [← mul_sub, abs_mul]
    have hdiff_powX : |(X₀ + δX) ^ α 0 - X₀ ^ α 0| * |(Y₀ + δY) ^ α 1| ≤
        (E_X * (α 0 : ℝ) * (C_X + E_X) ^ (α 0 - 1) * (C_Y + E_Y) ^ α 1) *
          T ^ (M - 2 * (m : ℤ)) := by
      have hm := mul_le_mul (abs_pow_sub_pow_mul_le (p := α 0) hT hEX hX₀ hδX)
        (abs_add_pow_le (q := α 1) hT hEY hY₀ hδY) (abs_nonneg _) (by positivity)
      refine hm.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hT_exp (by positivity)))
      calc (E_X * (α 0 : ℝ) * (C_X + E_X) ^ (α 0 - 1) * T ^ ((α 0 : ℤ) * dX - 2 * (m : ℤ))) *
            ((C_Y + E_Y) ^ α 1 * T ^ ((α 1 : ℤ) * dY))
          = (E_X * (α 0 : ℝ) * (C_X + E_X) ^ (α 0 - 1) * (C_Y + E_Y) ^ α 1) *
              (T ^ ((α 0 : ℤ) * dX - 2 * (m : ℤ)) * T ^ ((α 1 : ℤ) * dY)) := by ring
        _ = _ := by rw [← zpow_add₀ hT_pos.ne']; ring_nf
    have hdiff_powY : |X₀ ^ α 0| * |(Y₀ + δY) ^ α 1 - Y₀ ^ α 1| ≤
        (C_X ^ α 0 * E_Y * (α 1 : ℝ) * (C_Y + E_Y) ^ (α 1 - 1)) * T ^ (M - 2 * (m : ℤ)) := by
      have hx0 : |X₀ ^ α 0| ≤ C_X ^ α 0 * T ^ ((α 0 : ℤ) * dX) := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hX₀ _).trans_eq (by
          rw [mul_pow, ← zpow_natCast (T ^ dX) (α 0), ← zpow_mul, mul_comm dX (α 0 : ℤ)])
      have hm := mul_le_mul hx0 (abs_pow_sub_pow_mul_le (p := α 1) hT hEY hY₀ hδY)
        (abs_nonneg _) (by positivity)
      refine hm.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hT_exp (by positivity)))
      calc (C_X ^ α 0 * T ^ ((α 0 : ℤ) * dX)) *
            (E_Y * (α 1 : ℝ) * (C_Y + E_Y) ^ (α 1 - 1) * T ^ ((α 1 : ℤ) * dY - 2 * (m : ℤ)))
          = (C_X ^ α 0 * E_Y * (α 1 : ℝ) * (C_Y + E_Y) ^ (α 1 - 1)) *
              (T ^ ((α 0 : ℤ) * dX) * T ^ ((α 1 : ℤ) * dY - 2 * (m : ℤ))) := by ring
        _ = _ := by rw [← zpow_add₀ hT_pos.ne']; ring_nf
    have hprod_diff : |(X₀ + δX) ^ α 0 * (Y₀ + δY) ^ α 1 - X₀ ^ α 0 * Y₀ ^ α 1| ≤
        |(X₀ + δX) ^ α 0 - X₀ ^ α 0| * |(Y₀ + δY) ^ α 1| +
          |X₀ ^ α 0| * |(Y₀ + δY) ^ α 1 - Y₀ ^ α 1| := by
      rw [show (X₀ + δX) ^ α 0 * (Y₀ + δY) ^ α 1 - X₀ ^ α 0 * Y₀ ^ α 1 =
          ((X₀ + δX) ^ α 0 - X₀ ^ α 0) * (Y₀ + δY) ^ α 1 +
          X₀ ^ α 0 * ((Y₀ + δY) ^ α 1 - Y₀ ^ α 1) by ring, ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    exact (mul_le_mul_of_nonneg_left (hprod_diff.trans (add_le_add hdiff_powX hdiff_powY))
      (abs_nonneg _)).trans_eq (by dsimp only [termC]; ring)
  exact (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul])

end PolynomialLipschitz

/-! ### 4. The Three Degenerate `m`-th Power Obstructions -/

section DegenerateObstructions

open Polynomial

private lemma abs_int_cast_not_in_Ioo {n : ℤ} (hpos : 0 < |(n : ℝ)|) (hlt : |(n : ℝ)| < 1) :
    False := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast hn)]; exact_mod_cast (by omega : 1 ≤ -n)
    linarith
  · simp at hpos
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_of_pos (by exact_mod_cast hn)]; exact_mod_cast (by omega : 1 ≤ n)
    linarith

private lemma trace_combo_is_int {K : Type*} [Field K] [NumberField K]
    (u v : (𝓞 K)ˣ) (s c : ℤ) :
    ∃ n : ℤ, (n : ℝ) =
      (Algebra.trace ℚ K ((u : 𝓞 K) : K) : ℝ) +
        (s : ℝ) * (Algebra.trace ℚ K ((v : 𝓞 K) : K) : ℝ) + (c : ℝ) := by
  refine ⟨Algebra.trace ℤ (𝓞 K) (u : 𝓞 K) + s * Algebra.trace ℤ (𝓞 K) (v : 𝓞 K) + c, ?_⟩
  have hu : ((Algebra.trace ℤ (𝓞 K) (u : 𝓞 K) : ℤ) : ℝ) =
      (Algebra.trace ℚ K ((u : 𝓞 K) : K) : ℝ) := by
    exact_mod_cast Algebra.coe_trace_int (u : 𝓞 K)
  have hv : ((Algebra.trace ℤ (𝓞 K) (v : 𝓞 K) : ℤ) : ℝ) =
      (Algebra.trace ℚ K ((v : 𝓞 K) : K) : ℝ) := by
    exact_mod_cast Algebra.coe_trace_int (v : 𝓞 K)
  push_cast; rw [hu, hv]

private lemma not_isPow_of_trace_window
    (a b s c : ℤ) (hs : s = 1 ∨ s = -1) (hmax1 : maxExp a b ≤ 1)
    (hmax2 : maxExp (-a) (-b) ≤ 1) (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (happrox : ∀ (T : ℝ), 2 ≤ T →
      let val := approxRmReal a b m T + (s : ℝ) * approxRmReal (-a) (-b) m T + (c : ℝ)
      c_lo * T ^ (1 - (m : ℤ)) ≤ |val| ∧ |val| ≤ c_hi * T ^ (1 - (m : ℤ))) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
              ennolaUnitSubOne ε hε ^ b := by
  obtain ⟨C, hC, L₁, hL₁, htr_app⟩ := trace_eta_approx a b m hm
  let M_real : ℝ := max 2 (max (4 * C / c_lo) (max (4 * c_hi) (8 * C)))
  have hM2 : 2 ≤ M_real := le_max_left _ _
  refine ⟨max L₁ (Nat.ceil (M_real ^ m) + 1),
    (by omega : 3 ≤ 5).trans (hL₁.trans (le_max_left _ _)), fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ ?_⟩
  have hl1 : L₁ ≤ l := (le_max_left _ _).trans hl
  have hlM : Nat.ceil (M_real ^ m) + 1 ≤ l := (le_max_right _ _).trans hl
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.pos
  set T : ℝ := (l : ℝ) ^ (1 / (m : ℝ))
  have hTm : T ^ m = (l : ℝ) := by
    rw [show T = (l : ℝ) ^ (1 / (m : ℝ)) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul hlpos.le, one_div_mul_cancel hmpos.ne', Real.rpow_one]
  have hM_le_T : M_real ≤ T := by
    refine le_of_pow_le_pow_left₀ hm.pos.ne' (Real.rpow_nonneg hlpos.le _) ?_
    rw [hTm]; exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (M_real ^ m) ≤ l))
  have hT2 : 2 ≤ T := hM2.trans hM_le_T
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  obtain ⟨h_eta, h_eta_inv⟩ := htr_app l hl1 hfin ε hε η hη
  have h_eta' : |(Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) - approxRmReal a b m T| ≤
      C * T ^ (1 - 2 * (m : ℤ)) :=
    h_eta.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT1 (by omega)) hC.le)
  have h_eta_inv' :
      |(Algebra.trace ℚ K (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) : ℝ) - approxRmReal (-a) (-b) m T| ≤
        C * T ^ (1 - 2 * (m : ℤ)) :=
    h_eta_inv.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT1 (by omega)) hC.le)
  have hs_abs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨n, hn⟩ := trace_combo_is_int η η⁻¹ s c
  let val : ℝ := approxRmReal a b m T + (s : ℝ) * approxRmReal (-a) (-b) m T + (c : ℝ)
  have hdiff : |(n : ℝ) - val| ≤ 2 * C * T ^ (1 - 2 * (m : ℤ)) := by
    rw [show (n : ℝ) - val =
        ((Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) - approxRmReal a b m T) +
        (s : ℝ) * ((Algebra.trace ℚ K (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) : ℝ) -
          approxRmReal (-a) (-b) m T) by rw [hn]; dsimp only [val]; ring]
    calc _ ≤ |(Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) - approxRmReal a b m T| +
          |(s : ℝ) * ((Algebra.trace ℚ K (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) : ℝ) -
            approxRmReal (-a) (-b) m T)| := abs_add_le _ _
      _ ≤ 2 * C * T ^ (1 - 2 * (m : ℤ)) := by rw [abs_mul, hs_abs, one_mul]; linarith
  obtain ⟨hval_lo, hval_hi⟩ := happrox T hT2
  have herr_lo : 2 * C * T ^ (1 - 2 * (m : ℤ)) ≤ (c_lo / 2) * T ^ (1 - (m : ℤ)) := by
    have hsplit : T ^ (1 - 2 * (m : ℤ)) = T ^ (-(m : ℤ)) * T ^ (1 - (m : ℤ)) := by
      rw [← zpow_add₀ hT_pos.ne']; congr 1; ring
    have hTinv_le : T ^ (-1 : ℤ) ≤ c_lo / (4 * C) := by
      rw [zpow_neg_one, ← one_div, div_le_iff₀ hT_pos]
      have hle : 4 * C / c_lo ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_T
      calc 1 = (c_lo / (4 * C)) * (4 * C / c_lo) := by field_simp [hC.ne', hc_lo.ne']
        _ ≤ (c_lo / (4 * C)) * T := mul_le_mul_of_nonneg_left hle (by positivity)
    calc 2 * C * T ^ (1 - 2 * (m : ℤ))
        = (2 * C * T ^ (-(m : ℤ))) * T ^ (1 - (m : ℤ)) := by rw [hsplit]; ring
      _ ≤ (2 * C * (c_lo / (4 * C))) * T ^ (1 - (m : ℤ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((zpow_le_zpow_right₀ hT1 (by omega)).trans hTinv_le) (by positivity))
            (zpow_pos hT_pos _).le
      _ = (c_lo / 2) * T ^ (1 - (m : ℤ)) := by field_simp [hC.ne']; ring
  have hn_pos : 0 < |(n : ℝ)| := by
    have hrev := abs_sub_abs_le_abs_sub val (n : ℝ)
    rw [abs_sub_comm] at hrev
    exact lt_of_lt_of_le (mul_pos (half_pos hc_lo) (zpow_pos hT_pos (1 - (m : ℤ)))) (by linarith)
  have hT_inv_hi : c_hi * T ^ (1 - (m : ℤ)) ≤ 1 / 4 := by
    have hle : 4 * c_hi ≤ T :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM_le_T
    calc c_hi * T ^ (1 - (m : ℤ)) ≤ c_hi * T ^ (-1 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT1 (by omega : 1 - (m : ℤ) ≤ -1))
            hc_hi.le
      _ = c_hi / T := by rw [zpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
  have hT_inv_err : 2 * C * T ^ (1 - 2 * (m : ℤ)) ≤ 1 / 4 := by
    have hle : 8 * C ≤ T :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM_le_T
    calc 2 * C * T ^ (1 - 2 * (m : ℤ)) ≤ 2 * C * T ^ (-1 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT1 (by omega : 1 - 2 * (m : ℤ) ≤ -1))
            (by positivity)
      _ = 2 * C / T := by rw [zpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
  have hn_lt : |(n : ℝ)| < 1 := by
    have htri := abs_add_le val ((n : ℝ) - val)
    rw [show val + ((n : ℝ) - val) = (n : ℝ) by ring] at htri; linarith
  exact abs_int_cast_not_in_Ioo hn_pos hn_lt

/-- For every odd `m ≥ 3` and sufficiently large `l`, `Ennola.ennolaUnit ε hε` is not an `m`-th
power in `(𝓞 K)ˣ`. -/
theorem not_isPow_ennolaUnit (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ, η ^ m = ennolaUnit ε hε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨L₀, hL₀, hnot⟩ := not_isPow_of_trace_window 1 0 (-1) 0 (Or.inr rfl)
    (by decide) (by decide) m hm3 hm (1 / (m : ℝ)) (4 / (m : ℝ)) (by positivity) (by positivity)
    (fun T hT ↦ by
      dsimp only
      have hT1 : 1 ≤ T := by linarith
      have hT_pos : 0 < T := by linarith
      have hid : approxRmReal 1 0 m T + ((-1 : ℤ) : ℝ) * approxRmReal (-1) (-0) m T +
            ((0 : ℤ) : ℝ) =
          -((1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) + (2 / (m : ℝ)) * T ^ (-(m : ℤ)) +
            (1 / (m : ℝ)) * T ^ (-1 - (m : ℤ))) := by
        simp only [approxRmReal_def]; push_cast; norm_num; ring
      have h_eq1 : T ^ (-(m : ℤ)) ≤ T ^ (1 - (m : ℤ)) := zpow_le_zpow_right₀ hT1 (by omega)
      have h_eq2 : T ^ (-1 - (m : ℤ)) ≤ T ^ (1 - (m : ℤ)) := zpow_le_zpow_right₀ hT1 (by omega)
      have hnn : 0 ≤ (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) + (2 / (m : ℝ)) * T ^ (-(m : ℤ)) +
          (1 / (m : ℝ)) * T ^ (-1 - (m : ℤ)) := by positivity
      rw [hid, abs_neg, abs_of_nonneg hnn]
      have hp2 : 0 < (2 / (m : ℝ)) * T ^ (-(m : ℤ)) :=
        mul_pos (by positivity) (zpow_pos hT_pos (-(m : ℤ)))
      have hp3 : 0 < (1 / (m : ℝ)) * T ^ (-1 - (m : ℤ)) :=
        mul_pos (by positivity) (zpow_pos hT_pos (-1 - (m : ℤ)))
      refine ⟨by linarith, ?_⟩
      calc (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) + (2 / (m : ℝ)) * T ^ (-(m : ℤ)) +
            (1 / (m : ℝ)) * T ^ (-1 - (m : ℤ))
          ≤ (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) + (2 / (m : ℝ)) * T ^ (1 - (m : ℤ)) +
            (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) := by gcongr
        _ = (4 / (m : ℝ)) * T ^ (1 - (m : ℤ)) := by ring)
  refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ hnot l hl hfin ε hε ⟨-η, ?_⟩⟩
  rw [neg_eq_neg_one_mul, mul_pow, hm.neg_one_pow, hη]; norm_num

/-- For every odd `m ≥ 3` and sufficiently large `l`, `Ennola.ennolaUnitSubOne ε hε` is not an
`m`-th power in `(𝓞 K)ˣ`. -/
theorem not_isPow_ennolaUnitSubOne (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ, η ^ m = ennolaUnitSubOne ε hε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨L₀, hL₀, hnot⟩ := not_isPow_of_trace_window 0 1 1 (-2) (Or.inl rfl)
    (by decide) (by decide) m hm3 hm (3 / (4 * (m : ℝ))) (1 / (m : ℝ)) (by positivity)
    (by positivity)
    (fun T hT ↦ by
      dsimp only
      have hT_pos : 0 < T := by linarith
      have hsub : T ^ (-1 - (m : ℤ)) = T ^ (1 - (m : ℤ)) * T ^ (-2 : ℤ) := by
        rw [← zpow_add₀ hT_pos.ne']; congr 1; ring
      have hid : approxRmReal 0 1 m T + ((1 : ℤ) : ℝ) * approxRmReal (-0) (-1) m T +
            ((-2 : ℤ) : ℝ) =
          -((1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) * (1 - T ^ (-2 : ℤ))) := by
        simp only [approxRmReal_def, neg_zero, zero_add, sub_zero, zero_sub,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul, zpow_zero]
        rw [hsub]; push_cast; ring
      have hT2_le : T ^ (-2 : ℤ) ≤ 1 / 4 := by
        rw [show T ^ (-2 : ℤ) = 1 / T ^ 2 by rw [zpow_neg, zpow_two, one_div, sq],
          div_le_iff₀ (pow_pos hT_pos 2)]
        nlinarith
      have hT2_pos : 0 < T ^ (-2 : ℤ) := zpow_pos hT_pos _
      rw [hid, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      refine ⟨?_, ?_⟩
      · calc (3 / (4 * (m : ℝ))) * T ^ (1 - (m : ℤ))
            = (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) * (3 / 4) := by ring
          _ ≤ (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) * (1 - T ^ (-2 : ℤ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (mul_one _))
  refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ hnot l hl hfin ε hε ⟨-η, ?_⟩⟩
  rw [neg_eq_neg_one_mul, mul_pow, hm.neg_one_pow, hη]; norm_num

/-- For every odd `m ≥ 3` and sufficiently large `l`,
`Ennola.ennolaUnit ε hε / Ennola.ennolaUnitSubOne ε hε` is not an `m`-th power in `(𝓞 K)ˣ`. -/
theorem not_isPow_ennolaUnit_div_subOne (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ, η ^ m = ennolaUnit ε hε / ennolaUnitSubOne ε hε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨L₀, hL₀, hnot⟩ := not_isPow_of_trace_window 1 (-1) (-1) 0 (Or.inr rfl)
    (by decide) (by decide) m hm3 hm (1 / (4 * (m : ℝ))) (1 / (m : ℝ)) (by positivity)
    (by positivity)
    (fun T hT ↦ by
      dsimp only
      have hT_pos : 0 < T := by linarith
      have hsub1 : T ^ (-(m : ℤ)) = T ^ (1 - (m : ℤ)) * T ^ (-1 : ℤ) := by
        rw [← zpow_add₀ hT_pos.ne']; congr 1; ring
      have hsub2 : T ^ (-1 - (m : ℤ)) = T ^ (1 - (m : ℤ)) * (T ^ (-1 : ℤ)) ^ 2 := by
        rw [← zpow_natCast (T ^ (-1 : ℤ)) 2, ← zpow_mul, ← zpow_add₀ hT_pos.ne']; congr 1; ring
      have hid : approxRmReal 1 (-1) m T + ((-1 : ℤ) : ℝ) * approxRmReal (-1) (-(-1)) m T +
            ((0 : ℤ) : ℝ) =
          (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) * (1 - T ^ (-1 : ℤ)) ^ 2 := by
        simp only [approxRmReal_def, neg_neg, add_zero, add_neg_cancel, neg_add_cancel,
          zpow_zero, zero_sub, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_natCast]
        rw [hsub1, hsub2]; ring
      have hT1_le : T ^ (-1 : ℤ) ≤ 1 / 2 := by
        rw [zpow_neg_one, ← one_div, div_le_iff₀ hT_pos]; linarith
      have hT1_pos : 0 < T ^ (-1 : ℤ) := zpow_pos hT_pos _
      rw [hid, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      refine ⟨?_, ?_⟩
      · calc (1 / (4 * (m : ℝ))) * T ^ (1 - (m : ℤ))
            = (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) * (1 / 4) := by ring
          _ ≤ (1 / (m : ℝ)) * T ^ (1 - (m : ℤ)) * (1 - T ^ (-1 : ℤ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      · exact (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)).trans_eq (mul_one _))
  refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ hnot l hl hfin ε hε ⟨η, ?_⟩⟩
  rw [hη]; norm_num [div_eq_mul_inv]

end DegenerateObstructions

end Ennola

end Papers.arxiv_2410_21158
