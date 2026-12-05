module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.LowerBound
public import Papers.arxiv_2407_15533.UpperBound

/-!
# Self-Repellent Branching Random Walk: Main Cost and Spatial Spreading Theorems

Complete proofs of the main theorems of `arXiv:2407.15533` (`explosion-arxiv.tex`, Section 1.3
`\label{main.1}` and `\label{main.3}`, and Section 4 `\label{ss.bdspreading}`): two-sided
$(\beta\varepsilon)^{2/3} 2^{4N/3}$ scaling of the minimal total energy and lower, maximal, and
tail spatial spread bounds for global minimizers. Formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_15533.main_cost_bounds`,
  `Papers.arxiv_2407_15533.main_cost_bounds_of_fixed_params`: Theorem `\label{main.1}`
  (`c * (β * ε) ^ (2 / 3) * 2 ^ (4 * N / 3) ≤ totalCost hStar β ε N ≤
  C * (β * ε) ^ (2 / 3) * 2 ^ (4 * N / 3)` with explicit constants `c = 1 / 128` and `C = 3`).
* `Papers.arxiv_2407_15533.main_spreadLength_ge`,
  `Papers.arxiv_2407_15533.main_spreadLength_ge_of_fixed_params`: Theorem `\label{main.3}(i)`
  (`(1 / 64) * (β * ε) ^ (1 / 3) * 2 ^ (2 * N / 3) ≤ spreadLength hStar N`).
* `Papers.arxiv_2407_15533.main_max_abs_le`,
  `Papers.arxiv_2407_15533.main_max_abs_le_of_fixed_params`: Theorem `\label{main.3}(ii)`
  (`|hStar z| ≤ 2 ^ (2 * N / 3) * (β * ε) ^ (1 / 3) * √(2 * N * C)` for rooted minimizers
  `hStar [] = 0`).
* `Papers.arxiv_2407_15533.main_tail_card_le`,
  `Papers.arxiv_2407_15533.main_tail_card_le_of_fixed_params`: Theorem `\label{main.3}(iii)`
  (at most `δ * 2 ^ N` particles outside `[-(2 * √3 + 1) * 2 ^ (2 * N / 3) * (β * ε) ^ (1 / 3) / δ,
  (2 * √3 + 1) * 2 ^ (2 * N / 3) * (β * ε) ^ (1 / 3) / δ]` for rooted minimizers).

## Source correspondence

* Theorem `\label{main.1}` (`\label{main.2}`, lines 403–416 and 1284–1286):
  `main_cost_bounds`, `main_cost_bounds_of_fixed_params`.
* Theorem `\label{main.3}(i)` (`\label{main.4}`, lines 422–426 and 1298):
  `main_spreadLength_ge`, `main_spreadLength_ge_of_fixed_params`.
* Theorem `\label{main.3}(ii)` (lines 427–431 and 1301–1305):
  `main_max_abs_le`, `main_max_abs_le_of_fixed_params`.
* Theorem `\label{main.3}(iii)` (lines 432–438 and 1307–1450):
  `main_tail_card_le`, `main_tail_card_le_of_fixed_params`.

## Formalization Notes

* Theorem `\label{main.1}` omits the parameter-window condition
  $2^{-2N} \le \beta/\varepsilon^2 \le 2^{N-9}$ (for large $\beta/\varepsilon^2$, total cost
  scales as $O(\varepsilon^2 2^N)$ rather than $(\beta\varepsilon)^{2/3} 2^{4N/3}$); we prove both
  the explicit window form and the large-$N$ fixed-$(\beta, \varepsilon)$ form.
* Theorem `\label{main.3}(i)` requires $\beta/\varepsilon^2 \ge 2^{11 - 2N}$ so that the
  all-at-origin collision penalty $\beta \cdot 2^N(2^N - 1)$ strictly exceeds the upper bound
  $3(\beta\varepsilon)^{2/3}2^{4N/3}$.
* Theorem `\label{main.3}(ii)`–`(iii)` requires the root normalization $h^*(\emptyset) = 0$
  (by translation invariance of $S(h, \mathbb{T}^{(N)})$), and `\label{main.3}(iii)` (line 435)
  contains a stray unbound symbol $\gamma$ in $c'' 2^{2N/3}(\beta\varepsilon)^{1/3}\gamma/\delta$.
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Theorem 1: Two-sided scaling of minimal total energy -/

/-- Theorem `\label{main.1}` (non-asymptotic window form): for `N ≥ 4` and `0 < β`, `0 < ε` in the
window `2 ^ (-(2 * N : ℤ)) ≤ β / ε ^ 2 ≤ 2 ^ ((N : ℤ) - 9)`, every global cost minimizer `hStar`
satisfies `(1 / 128) * (β * ε) ^ (2 / 3) * 2 ^ (4 * N / 3) ≤ totalCost hStar β ε N ≤
3 * (β * ε) ^ (2 / 3) * 2 ^ (4 * N / 3)`. -/
theorem main_cost_bounds {hStar : List Bool → ℝ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N : ℕ} (hN : 4 ≤ N) (hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ ((N : ℤ) - 9))
    (hmin : IsCostMinimizer hStar β ε N) :
    (1 / 128 : ℝ) * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) ≤
      totalCost hStar β ε N ∧
    totalCost hStar β ε N ≤
      3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  have hhi' : β / ε ^ 2 ≤ (2 : ℝ) ^ (N : ℤ) :=
    hhi.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact ⟨totalCost_ge_const_mul hStar hβ hε hN hlo hhi,
    totalCost_min_le_const_mul hβ hε (by omega : 1 ≤ N) hlo hhi' hmin⟩

/-- Theorem `\label{main.1}` (asymptotic large-`N` form for fixed positive parameters
`β, ε > 0`). -/
theorem main_cost_bounds_of_fixed_params {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hStar : List Bool → ℝ, IsCostMinimizer hStar β ε N →
      (1 / 128 : ℝ) * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) ≤
        totalCost hStar β ε N ∧
      totalCost hStar β ε N ≤
        3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  obtain ⟨N₁, hN₁⟩ := totalCost_ge_of_fixed_params hβ hε
  obtain ⟨N₂, hN₂⟩ := totalCost_min_le_of_fixed_params hβ hε
  refine ⟨max N₁ N₂, fun N hN hStar hmin ↦ ?_⟩
  exact ⟨hN₁ N (le_trans (le_max_left _ _) hN) hStar,
    hN₂ N (le_trans (le_max_right _ _) hN) hStar hmin⟩

/-! ### Theorem 2(i): Lower bound on spatial spreading length -/

private lemma rpow_scale_cubed_sp {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 =
      (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := by
  have h1 : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ (2 * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) * (N : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, h1, h2]

private lemma eps_mul_rpow_scale {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ε * ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) =
      (β * ε) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) := by
  rw [← mul_assoc]
  congr 1
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  have hlhs : (ε * (β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β * ε := by
    have hcube : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [mul_pow, hcube]
    field_simp [hε.ne']
  have hrhs : ((β * ε) ^ ((1 : ℝ) / 3)) ^ 3 = β * ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  dsimp only
  rw [hlhs, hrhs]

private lemma eps_sq_mul_rpow_scale_sq_sp {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 =
      (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  have hpow2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [mul_pow, hpow2, ← mul_assoc]
  congr 1
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  have hlhs : (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (β * ε) ^ 2 := by
    have hcube : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3
        = (ε ^ 2) ^ 3 * (((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 := by ring
      _ = (ε ^ 2) ^ 3 * (β / ε ^ 2) ^ 2 := by rw [hcube]
      _ = (β * ε) ^ 2 := by field_simp [hε.ne']
  have hrhs : ((β * ε) ^ ((2 : ℝ) / 3)) ^ 3 = (β * ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  dsimp only
  rw [hlhs, hrhs]

/-- Theorem `\label{main.3}(i)` (non-asymptotic window form): for `N ≥ 7` and `0 < β`, `0 < ε` in
the window `2 ^ (11 - 2 * (N : ℤ)) ≤ β / ε ^ 2 ≤ 2 ^ ((N : ℤ) - 9)`, every global cost minimizer
`hStar` satisfies `(1 / 64) * (β * ε) ^ (1 / 3) * 2 ^ (2 * N / 3) ≤ spreadLength hStar N`. -/
theorem main_spreadLength_ge {hStar : List Bool → ℝ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N : ℕ} (hN : 7 ≤ N) (hlo : (2 : ℝ) ^ (11 - 2 * (N : ℤ)) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ ((N : ℤ) - 9))
    (hmin : IsCostMinimizer hStar β ε N) :
    (1 / 64 : ℝ) * (β * ε) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) ≤
      spreadLength hStar N := by
  have hlo₀ : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hlo
  have hhi₀ : β / ε ^ 2 ≤ (2 : ℝ) ^ (N : ℤ) :=
    hhi.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hcost_upper := totalCost_min_le_const_mul hβ hε (by omega : 1 ≤ N) hlo₀ hhi₀ hmin
  let x : ℝ := (β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hx3 : x ^ 3 = (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := rpow_scale_cubed_sp hβ hε N
  have hbx : β * (2 : ℝ) ^ (2 * N) = ε ^ 2 * x ^ 3 := by
    rw [hx3]
    field_simp [hε.ne']
  have hx_gt_twelve : 12 < x := by
    have h1 : (12 : ℝ) ^ 3 < x ^ 3 := by
      rw [hx3]
      have hmul := mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * N))
      have hpow : (2 : ℝ) ^ (11 - 2 * (N : ℤ)) * (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (11 : ℕ) := by
        rw [← zpow_natCast (2 : ℝ) (2 * N), ← zpow_add₀ (by norm_num),
          show (11 - 2 * (N : ℤ)) + ((2 * N : ℕ) : ℤ) = (11 : ℕ) by omega, zpow_natCast]
      rw [hpow] at hmul
      norm_num at hmul ⊢
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp h1
  have hx_le_pow : x ≤ (2 : ℝ) ^ (N - 3) := by
    have h1 : x ^ 3 ≤ ((2 : ℝ) ^ (N - 3)) ^ 3 := by
      rw [hx3]
      have hmul := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * N))
      have hpow : (2 : ℝ) ^ ((N : ℤ) - 9) * (2 : ℝ) ^ (2 * N) = ((2 : ℝ) ^ (N - 3)) ^ 3 := by
        rw [← zpow_natCast (2 : ℝ) (2 * N), ← zpow_add₀ (by norm_num),
          ← zpow_natCast (2 : ℝ) (N - 3), ← zpow_natCast ((2 : ℝ) ^ ((N - 3 : ℕ) : ℤ)) 3,
          ← zpow_mul]
        congr 1
        omega
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h1
  have hscale1 : ε * x = (β * ε) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) :=
    eps_mul_rpow_scale hβ hε N
  have hscale2 : ε ^ 2 * x ^ 2 = (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    eps_sq_mul_rpow_scale_sq_sp hβ hε N
  by_contra hlt
  push Not at hlt
  rw [mul_assoc, ← hscale1] at hlt
  by_cases hx32 : x ≤ 32
  · have hspr : spreadLength hStar N < ε * ((2 ^ (0 : ℕ) : ℕ) : ℝ) := by
      simp
      nlinarith
    have hcol := collisionCountAt_ge_of_spreadLength_lt hε (B := 2 ^ (0 : ℕ)) (by positivity) hspr
    have hrep := (collisionCountAt_le_totalCollisionTime hStar ε (le_rfl : N ≤ N))
    have hrep_cost : β * (collisionCountAt hStar ε N : ℝ) ≤ totalCost hStar β ε N := by
      have h1 : β * (collisionCountAt hStar ε N : ℝ) ≤ repulsionCost hStar β ε N := by
        rw [repulsionCost_def]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrep) hβ.le
      exact h1.trans (repulsionCost_le_totalCost hStar β ε N)
    have h2N_split : (2 : ℝ) ^ (2 * N) = 2 * (2 : ℝ) ^ (2 * N - 1) := by
      conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, pow_succ']
    have hN_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 * N - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_zero, Nat.cast_one, div_one] at hcol
    have hcol_ge : (2 : ℝ) ^ (2 * N - 1) ≤ (collisionCountAt hStar ε N : ℝ) := by linarith
    have hcost_ge : 6 * (ε ^ 2 * x ^ 2) < totalCost hStar β ε N := by
      have h1 : β * (2 : ℝ) ^ (2 * N - 1) ≤ totalCost hStar β ε N :=
        (mul_le_mul_of_nonneg_left hcol_ge hβ.le).trans hrep_cost
      have h2 : 2 * (β * (2 : ℝ) ^ (2 * N - 1)) = ε ^ 2 * x ^ 3 := by
        rw [← hbx, h2N_split]
        ring
      have h3 : 12 * (ε ^ 2 * x ^ 2) < ε ^ 2 * x ^ 3 := by
        have hsq : 0 < ε ^ 2 * x ^ 2 := by positivity
        nlinarith
      linarith
    rw [mul_assoc, ← hscale2] at hcost_upper
    have hsq : 0 ≤ ε ^ 2 * x ^ 2 := by positivity
    linarith
  · push Not at hx32
    classical
    have hex : ∃ m : ℕ, 1 ≤ m ∧ x / 32 ≤ (2 : ℝ) ^ m := by
      refine ⟨N, by omega, ?_⟩
      have h1 : (2 : ℝ) ^ (N - 3) ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    let K : ℕ := Nat.find hex
    have hK_spec : 1 ≤ K ∧ x / 32 ≤ (2 : ℝ) ^ K := Nat.find_spec hex
    have hK1 : 1 ≤ K := hK_spec.1
    have hx_le_K : x / 32 ≤ (2 : ℝ) ^ K := hK_spec.2
    have hK_pred_lt : (2 : ℝ) ^ (K - 1) < x / 32 := by
      rcases eq_or_lt_of_le hK1 with h1 | hgt1
      · rw [← h1, Nat.sub_self, pow_zero]
        linarith
      · have hnot := Nat.find_min hex (by omega : K - 1 < K)
        push Not at hnot
        exact hnot (by omega)
    have hK_le_N1 : K ≤ N - 1 := by
      have hpow_lt : (2 : ℝ) ^ (K - 1) < (2 : ℝ) ^ (N - 2) := by
        have hp : (2 : ℝ) ^ (N - 3) ≤ 32 * (2 : ℝ) ^ (N - 2) := by
          have : (2 : ℝ) ^ (N - 3) ≤ (2 : ℝ) ^ (N - 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 2) := by positivity
          linarith
        linarith
      have hnat_lt : 2 ^ (K - 1) < 2 ^ (N - 2) := by exact_mod_cast hpow_lt
      have hexp_lt : K - 1 < N - 2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hnat_lt
      omega
    have hspr : spreadLength hStar N < ε * ((2 ^ K : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      nlinarith
    have hcol := collisionCountAt_ge_of_spreadLength_lt hε (B := 2 ^ K) (by positivity) hspr
    have hrep := (collisionCountAt_le_totalCollisionTime hStar ε (le_rfl : N ≤ N))
    have hrep_cost : β * (collisionCountAt hStar ε N : ℝ) ≤ totalCost hStar β ε N := by
      have h1 : β * (collisionCountAt hStar ε N : ℝ) ≤ repulsionCost hStar β ε N := by
        rw [repulsionCost_def]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrep) hβ.le
      exact h1.trans (repulsionCost_le_totalCost hStar β ε N)
    have h2K_le : (2 : ℝ) ^ K ≤ x / 16 := by
      have hp : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      linarith
    have hcol_ge : 8 * ((2 : ℝ) ^ (2 * N) / x) ≤ (collisionCountAt hStar ε N : ℝ) := by
      have hB_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
      have hdiv1 : 16 * ((2 : ℝ) ^ (2 * N) / x) ≤ (2 : ℝ) ^ (2 * N) / ((2 ^ K : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
        have h1 : 16 * ((2 : ℝ) ^ (2 * N) / x) * (2 : ℝ) ^ K ≤
            16 * ((2 : ℝ) ^ (2 * N) / x) * (x / 16) :=
          mul_le_mul_of_nonneg_left h2K_le (by positivity)
        have h2 : 16 * ((2 : ℝ) ^ (2 * N) / x) * (x / 16) = (2 : ℝ) ^ (2 * N) := by
          field_simp [hx_pos.ne']
        linarith
      have hdiv2 : (2 : ℝ) ^ N ≤ 8 * ((2 : ℝ) ^ (2 * N) / x) := by
        rw [mul_div_assoc', le_div_iff₀ hx_pos]
        have hpow2N : (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by
          rw [← pow_add, show N + N = 2 * N by omega]
        have hN3_le : (2 : ℝ) ^ (N - 3) ≤ 8 * (2 : ℝ) ^ N := by
          have : (2 : ℝ) ^ (N - 3) ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
          linarith
        have h1 : (2 : ℝ) ^ N * x ≤ (2 : ℝ) ^ N * (8 * (2 : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left (hx_le_pow.trans hN3_le) (by positivity)
        linarith
      linarith
    have hrel : β * ((2 : ℝ) ^ (2 * N) / x) = ε ^ 2 * x ^ 2 := by
      apply mul_left_cancel₀ hx_pos.ne'
      calc x * (β * ((2 : ℝ) ^ (2 * N) / x))
          = β * (2 : ℝ) ^ (2 * N) := by field_simp [hx_pos.ne']
        _ = ε ^ 2 * x ^ 3 := hbx
        _ = x * (ε ^ 2 * x ^ 2) := by ring
    have hcost_ge : 8 * (ε ^ 2 * x ^ 2) ≤ totalCost hStar β ε N := by
      have h1 : β * (8 * ((2 : ℝ) ^ (2 * N) / x)) ≤ totalCost hStar β ε N :=
        (mul_le_mul_of_nonneg_left hcol_ge hβ.le).trans hrep_cost
      linarith [show β * (8 * ((2 : ℝ) ^ (2 * N) / x)) = 8 * (ε ^ 2 * x ^ 2) by
        rw [← hrel]; ring]
    rw [mul_assoc, ← hscale2] at hcost_upper
    have hsq : 0 < ε ^ 2 * x ^ 2 := by positivity
    linarith

/-- Theorem `\label{main.3}(i)` (asymptotic large-`N` form for fixed positive parameters
`β, ε > 0`). -/
theorem main_spreadLength_ge_of_fixed_params {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hStar : List Bool → ℝ, IsCostMinimizer hStar β ε N →
      (1 / 64 : ℝ) * (β * ε) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) ≤
        spreadLength hStar N := by
  have hr_pos : 0 < β / ε ^ 2 := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((2 : ℝ) ^ (11 : ℕ) * (β / ε ^ 2)⁻¹)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (β / ε ^ 2)
  refine ⟨max 7 (max M₁ (M₂ + 9)), fun N hN hStar hmin ↦ ?_⟩
  have hN7 : 7 ≤ N := le_trans (le_max_left _ _) hN
  have hNM₁ : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM₂ : M₂ + 9 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlo : (2 : ℝ) ^ (11 - 2 * (N : ℤ)) ≤ β / ε ^ 2 := by
    have hpow : (2 : ℝ) ^ (11 : ℕ) * (β / ε ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * N) := by
      have h1 : (M₁ : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
        have hnat : M₁ ≤ 2 ^ (2 * N) :=
          le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hnat
      linarith
    have hdiv : (β / ε ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * (N : ℤ) - 11) := by
      rw [show (2 : ℝ) ^ (2 * (N : ℤ) - 11) = (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ (11 : ℕ) by
        rw [← zpow_natCast (2 : ℝ) (2 * N), ← zpow_natCast (2 : ℝ) 11,
          zpow_sub₀ (by norm_num)]
        push_cast
        rfl]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hinv := inv_anti₀ (inv_pos.mpr hr_pos) hdiv
    rw [inv_inv, ← zpow_neg, show -(2 * (N : ℤ) - 11) = 11 - 2 * (N : ℤ) by omega] at hinv
    exact hinv
  have hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ ((N : ℤ) - 9) := by
    have hnat : M₂ ≤ 2 ^ (N - 9) :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
    have hreal : (M₂ : ℝ) ≤ (2 : ℝ) ^ (N - 9) := by exact_mod_cast hnat
    have hzpow : (2 : ℝ) ^ (N - 9) = (2 : ℝ) ^ ((N : ℤ) - 9) := by
      rw [← zpow_natCast (2 : ℝ) (N - 9)]
      congr 1
      omega
    linarith
  exact main_spreadLength_ge hβ hε hN7 hlo hhi hmin

/-! ### Theorem 2(ii)–(iii): Maximum displacement and tail concentration -/

/-- Theorem `\label{main.3}(ii)` (non-asymptotic window form): for `N ≥ 4` and `0 < β`, `0 < ε` in
the window `2 ^ (-(2 * N : ℤ)) ≤ β / ε ^ 2 ≤ 2 ^ ((N : ℤ) - 9)`, every rooted global cost
minimizer `hStar` (`hStar [] = 0`) satisfies
`|hStar z| ≤ 2 ^ (2 * N / 3) * (β * ε) ^ (1 / 3) * √(2 * N * 3)` for all `z ∈ binGen N`. -/
theorem main_max_abs_le {hStar : List Bool → ℝ} (hroot : hStar [] = 0)
    {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N : ℕ} (hN : 4 ≤ N) (hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ ((N : ℤ) - 9))
    (hmin : IsCostMinimizer hStar β ε N) {z : List Bool} (hz : z ∈ binGen N) :
    |hStar z| ≤
      (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) * √(2 * (N : ℝ) * 3) := by
  have hcost := (main_cost_bounds hβ hε hN hlo hhi hmin).2
  have hspr : spreadCost hStar N ≤
      3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    (spreadCost_le_totalCost hStar hβ.le ε N).trans hcost
  have habs := abs_sub_root_le_sqrt_two_mul_spreadCost hStar hz le_rfl
  rw [hroot, sub_zero] at habs
  have hsq_rad :
      2 * (N : ℝ) * (3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) =
      ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) * √(2 * (N : ℝ) * 3)) ^ 2 := by
    have hpow2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hpowbe : ((β * ε) ^ ((1 : ℝ) / 3)) ^ 2 = (β * ε) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hsq_sqrt : √(2 * (N : ℝ) * 3) ^ 2 = 2 * (N : ℝ) * 3 := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, hpow2, hpowbe, hsq_sqrt]
    ring
  have hnonneg : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) *
      √(2 * (N : ℝ) * 3) := by positivity
  calc |hStar z| ≤ √(2 * (N : ℝ) * spreadCost hStar N) := habs
    _ ≤ √(2 * (N : ℝ) * (3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hspr (by positivity))
    _ = (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) * √(2 * (N : ℝ) * 3) := by
        rw [hsq_rad, Real.sqrt_sq hnonneg]

/-- Theorem `\label{main.3}(ii)` (asymptotic large-`N` form for fixed positive parameters
`β, ε > 0`). -/
theorem main_max_abs_le_of_fixed_params {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hStar : List Bool → ℝ, hStar [] = 0 →
      IsCostMinimizer hStar β ε N → ∀ z ∈ binGen N,
        |hStar z| ≤
          (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) * √(2 * (N : ℝ) * 3) := by
  obtain ⟨N₀, hN₀⟩ := main_cost_bounds_of_fixed_params hβ hε
  refine ⟨N₀, fun N hN hStar hroot hmin z hz ↦ ?_⟩
  have hcost := (hN₀ N hN hStar hmin).2
  have hspr : spreadCost hStar N ≤
      3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    (spreadCost_le_totalCost hStar hβ.le ε N).trans hcost
  have habs := abs_sub_root_le_sqrt_two_mul_spreadCost hStar hz le_rfl
  rw [hroot, sub_zero] at habs
  have hsq_rad :
      2 * (N : ℝ) * (3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) =
      ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) * √(2 * (N : ℝ) * 3)) ^ 2 := by
    have hpow2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hpowbe : ((β * ε) ^ ((1 : ℝ) / 3)) ^ 2 = (β * ε) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hsq_sqrt : √(2 * (N : ℝ) * 3) ^ 2 = 2 * (N : ℝ) * 3 := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, hpow2, hpowbe, hsq_sqrt]
    ring
  have hnonneg : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) *
      √(2 * (N : ℝ) * 3) := by positivity
  calc |hStar z| ≤ √(2 * (N : ℝ) * spreadCost hStar N) := habs
    _ ≤ √(2 * (N : ℝ) * (3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hspr (by positivity))
    _ = (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((1 : ℝ) / 3) * √(2 * (N : ℝ) * 3) := by
        rw [hsq_rad, Real.sqrt_sq hnonneg]

/-- Theorem `\label{main.3}(iii)` (non-asymptotic window form): for `N ≥ 4`, `0 < β`, `0 < ε`,
`0 < δ`, and `2 ^ (-(2 * N : ℤ)) ≤ β / ε ^ 2 ≤ 2 ^ ((N : ℤ) - 9)`, every rooted global cost
minimizer `hStar` (`hStar [] = 0`) has at most `δ * 2 ^ N` particles at distance strictly
greater than `(2 * √3 + 1) * 2 ^ (2 * N / 3) * (β * ε) ^ (1 / 3) / δ` from the origin. -/
theorem main_tail_card_le {hStar : List Bool → ℝ} (hroot : hStar [] = 0)
    {β ε δ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hδ_pos : 0 < δ)
    {N : ℕ} (hN : 4 ≤ N) (hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ ((N : ℤ) - 9))
    (hmin : IsCostMinimizer hStar β ε N) :
    (((binGen N).filter
        (fun z ↦ (2 * √3 + 1) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) *
          (β * ε) ^ ((1 : ℝ) / 3) / δ < |hStar z|)).card : ℝ) ≤
      δ * (2 : ℝ) ^ N := by
  have hcost := (main_cost_bounds hβ hε hN hlo hhi hmin).2
  have hspr : spreadCost hStar N ≤
      3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    (spreadCost_le_totalCost hStar hβ.le ε N).trans hcost
  exact card_abs_gt_le_of_spreadCost_le hroot N hδ_pos (by norm_num : (0 : ℝ) < 3) hβ hε hspr

/-- Theorem `\label{main.3}(iii)` (asymptotic large-`N` form for fixed positive parameters
`β, ε > 0`). -/
theorem main_tail_card_le_of_fixed_params {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hStar : List Bool → ℝ, hStar [] = 0 →
      IsCostMinimizer hStar β ε N → ∀ {δ : ℝ}, 0 < δ →
        (((binGen N).filter
            (fun z ↦ (2 * √3 + 1) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) *
              (β * ε) ^ ((1 : ℝ) / 3) / δ < |hStar z|)).card : ℝ) ≤
          δ * (2 : ℝ) ^ N := by
  obtain ⟨N₀, hN₀⟩ := main_cost_bounds_of_fixed_params hβ hε
  refine ⟨N₀, fun N hN hStar hroot hmin δ hδ_pos ↦ ?_⟩
  have hcost := (hN₀ N hN hStar hmin).2
  have hspr : spreadCost hStar N ≤
      3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    (spreadCost_le_totalCost hStar hβ.le ε N).trans hcost
  exact card_abs_gt_le_of_spreadCost_le hroot N hδ_pos (by norm_num : (0 : ℝ) < 3) hβ hε hspr

end Papers.arxiv_2407_15533
