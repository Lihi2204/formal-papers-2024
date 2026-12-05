module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.ExplicitBoundsBounded
public import Papers.arxiv_2404_08415.ExplicitBoundsLarge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combined Explicit Airy Bounds (`arXiv:2404.08415`)

Unifies the bounded-$z_0$ (`ExplicitBoundsBounded`) and large-$z_0$ (`ExplicitBoundsLarge`) Airy
residual estimates to prove Lemma `lem:RelaxedXLower` (`tildeX_rec_le`), its global truncated
extension `max_tildeX_rec_le` (`X_{i, j} = \max\{\tilde{X}_{i, j}, 0\}`), Lemma `lem:RelaxedXUpper`
(`hatX_rec_ge`), strict positivity of `hatX` (`hatX_pos`), and compiled-source erratum
counterexamples for the swapped recurrence indices in `main.tex:710` and `main.tex:736`.

## Main declarations

- `tildeX_rec_le`: Lemma `lem:RelaxedXLower` (`main.tex:691--713`) on
  $0 \le j \le i^{2/3 - \varepsilon}$.
- `tildeX_nonpos_of_rpow_seven_twelfths_le`, `max_tildeX_rec_le`: nonpositivity of `tildeX` for
  $j \ge i^{7/12}$ and global recurrence inequality for $\max(\tilde{X}_{i, j}, 0)$ across all
  $j : \mathbb{N}$ (`main.tex:757`).
- `hatX_rec_ge`, `hatX_pos`: Lemma `lem:RelaxedXUpper` (`main.tex:715--739`) on
  $0 \le j \le i^{1 - \varepsilon}$ and uniform strict positivity `0 < hatX k η i j`.
- `not_lem_RelaxedXLower_literal`, `not_lem_RelaxedXUpper_literal`: compiling counterexamples to
  the literal swapped-shift inequalities written at `main.tex:710` and `main.tex:736`.

## Formalization Notes

- In `arXiv:2404.08415v1`, Section 3.3 (`main.tex:710`, `main.tex:728`, `main.tex:736`):
  1. `main.tex:710` writes $\tilde{X}_{i,j}\tilde{s}_i \leq U(i,j)\tilde{X}_{i-1,j+1} +
     \tilde{X}_{i-1,j-1}$ instead of $U(i,j)\tilde{X}_{i-1,j-1} + \tilde{X}_{i-1,j+k-1}$;
     `not_lem_RelaxedXLower_literal` disproves this literal inequality at $k = 2, j = 2$ for all
     sufficiently large $i$.
  2. `main.tex:728` writes $+\eta \frac{m^4}{n^2}$ for the intended $+\eta \frac{j^4}{i^2}$, and
     `main.tex:736` writes $\hat{X}_{i,j}\hat{s}_i \geq U(i,j)\hat{X}_{i-1,j+1} +
     \hat{X}_{i-1,j-1}$ instead of $U(i,j)\hat{X}_{i-1,j-1} + \hat{X}_{i-1,j+k-1}$;
     `not_lem_RelaxedXUpper_literal` disproves this literal inequality at $k = 3, j = 0$ for all
     sufficiently large $i$.
-/

public section

namespace Papers.arxiv_2404_08415

/-! ### 1. Combined Lower and Upper Airy Recurrences -/

/-- **Lemma (`\label{lem:RelaxedXLower}`, `main.tex:691--713`)**: for every integer $k \ge 2$ and
$\varepsilon > 0$, there exists $i_0 \ge 2$ such that for all $i \ge i_0$ and all $j : \mathbb{N}$
with $j \le i^{2/3 - \varepsilon}$,
$\tilde{X}_{k, i, j} \tilde{s}_{k, i} \le U(i, j) \tilde{X}_{k, i - 1, j - 1} +
\tilde{X}_{k, i - 1, j + k - 1}$. -/
theorem tildeX_rec_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i → (j : ℝ) ≤ (i : ℝ) ^ (2 / 3 - ε) →
      tildeX k i j * tildeS k i ≤
        dyckWeightU k i j * tildeX k (i - 1) ((j : ℤ) - 1) +
          tildeX k (i - 1) ((j : ℤ) + k - 1) := by
  obtain ⟨i₁, hi₁, hbd⟩ := bounded_z0_tildeX_rec_le hk
  obtain ⟨i₂, hi₂, hlg⟩ := tilde_large_z0_residual_le hk hε
  refine ⟨max i₁ i₂, le_trans hi₁ (le_max_left _ _), fun {i j} hi hj ↦ ?_⟩
  rcases le_or_gt (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ)) 2
      with hz₀ | hz₀
  · exact hbd ((le_max_left _ _).trans hi) hz₀
  · exact hlg ((le_max_right _ _).trans hi) hz₀.le hj

/-- **Lemma (`\label{lem:RelaxedXUpper}`, `main.tex:715--739`)**: for every integer $k \ge 2$,
fixed $\eta > \frac{(k + 2)^2}{72 (k - 1)^2}$, and $\varepsilon > 0$, there exists $i_0 \ge 2$
such that for all $i \ge i_0$ and all $j : \mathbb{N}$ with $j \le i^{1 - \varepsilon}$,
$\hat{X}_{k, \eta, i, j} \hat{s}_{k, i} \ge U(i, j) \hat{X}_{k, \eta, i - 1, j - 1} +
\hat{X}_{k, \eta, i - 1, j + k - 1}$. -/
theorem hatX_rec_ge {k : ℕ} (hk : 2 ≤ k) {η : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i → (j : ℝ) ≤ (i : ℝ) ^ (1 - ε) →
      hatX k η i j * hatS k i ≥
        dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
          hatX k η (i - 1) ((j : ℤ) + k - 1) := by
  have hη_pos : 0 < η := lt_of_le_of_lt (div_nonneg (sq_nonneg ((k : ℝ) + 2)) (by positivity)) hη
  obtain ⟨i₁, hi₁, hbd⟩ := bounded_z0_hatX_rec_ge hk hη_pos.le
  obtain ⟨i₂, hi₂, hlg⟩ := hat_large_z0_residual_ge hk hη hε
  refine ⟨max i₁ i₂, le_trans hi₁ (le_max_left _ _), fun {i j} hi hj ↦ ?_⟩
  rcases le_or_gt (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ)) 2
      with hz₀ | hz₀
  · exact hbd ((le_max_left _ _).trans hi) hz₀
  · exact hlg ((le_max_right _ _).trans hi) hz₀.le hj

/-- Uniform strict positivity of `hatX k η i j` for sufficiently large `i` and all `j : ℕ`
whenever `k ≥ 2` and `η > (k + 2)^2 / (72 * (k - 1)^2)`. -/
theorem hatX_pos {k : ℕ} (hk : 2 ≤ k) {η : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i : ℕ}, i₀ ≤ i → ∀ j : ℕ, 0 < hatX k η i j := by
  obtain ⟨iP, hiP, hP_pos⟩ := polyP_hat_pos hk hη
  refine ⟨iP, hiP, fun {i} hi j ↦ ?_⟩
  have hi_pos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast (by omega : 0 < i)
  rw [hatX_eq_polyP hk η hi_pos (j : ℤ)]
  simp only [Int.cast_natCast]
  have hB_pos : 0 < airyScaleB k := airyScaleB_pos hk
  have ht_pos : 0 < (i : ℝ) ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hi_pos) _
  have harg_pos : 0 < airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ) :=
    mul_pos (mul_pos hB_pos (by positivity)) ht_pos
  have hAi_pos : 0 < Real.airyAi (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) *
      (i : ℝ) ^ (-1 / 3 : ℝ)) :=
    airyAi_pos_of_gt_airyLargestRoot (by linarith)
  have hP := hP_pos i hi (j : ℝ) (Nat.cast_nonneg j)
  exact mul_pos (by linarith) hAi_pos

/-- Nonnegativity of `hatX k η i ((j : ℤ) - 1)` for all `j : ℕ` (combining `hatX_neg_one = 0` at
`j = 0` with `hatX_pos` at `j ≥ 1`). -/
theorem hatX_nonneg_of_int_sub_one {k : ℕ} (hk : 2 ≤ k) {η : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i : ℕ}, i₀ ≤ i → ∀ j : ℕ, 0 ≤ hatX k η i ((j : ℤ) - 1) := by
  obtain ⟨i₀, hi₀, hpos⟩ := hatX_pos hk hη
  refine ⟨i₀, hi₀, fun {i} hi j ↦ ?_⟩
  cases j with
  | zero => simp
  | succ j =>
    simpa [Nat.cast_add, Nat.cast_one] using (hpos hi j).le

/-! ### 2. Large-`j` Nonpositivity of `tildeX` and Global `max (tildeX k i j) 0` Recurrence -/

private lemma polyP_zero_nonpos_alg {c₁ c_dom c₃ c₄ c₅ j t : ℝ} (_hc_dom : 0 < c_dom)
    (hj0 : 0 ≤ j) (ht0 : 0 < t) (h1 : 1 ≤ t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3))
    (hj_t2 : j * t ^ 2 ≤ t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3))
    (hj_t3 : j * t ^ 3 ≤ t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3))
    (hj2_t4 : j ^ 2 * t ^ 4 ≤ t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3))
    (hc5_np : c₅ ≤ 0)
    (ht_dom : (1 + |c₁| + |c₃| + |c₄|) * t ^ (1 / 2 : ℝ) ≤ c_dom) :
    1 - c₁ * j * t ^ 2 - c_dom * j ^ 2 * t ^ 3 + c₃ * j * t ^ 3 + c₄ * j ^ 2 * t ^ 4 +
      c₅ * j ^ 3 * t ^ 5 ≤ 0 := by
  have hj2t3_nn : 0 ≤ j ^ 2 * t ^ 3 := by positivity
  have h5_np : c₅ * j ^ 3 * t ^ 5 ≤ 0 := by
    have : 0 ≤ j ^ 3 * t ^ 5 := by positivity
    nlinarith
  have p1 : -c₁ * j * t ^ 2 ≤ |c₁| * (t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3)) := by
    rw [show -c₁ * j * t ^ 2 = -(c₁ * (j * t ^ 2)) by ring]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg hj0 (sq_nonneg t))]
    exact mul_le_mul_of_nonneg_left hj_t2 (abs_nonneg _)
  have p3 : c₃ * j * t ^ 3 ≤ |c₃| * (t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3)) := by
    have h := le_abs_self (c₃ * (j * t ^ 3))
    rw [abs_mul, abs_of_nonneg (mul_nonneg hj0 (pow_nonneg ht0.le 3))] at h
    exact (by linarith only [h] : c₃ * j * t ^ 3 ≤ |c₃| * (j * t ^ 3)).trans
      (mul_le_mul_of_nonneg_left hj_t3 (abs_nonneg _))
  have p4 : c₄ * j ^ 2 * t ^ 4 ≤ |c₄| * (t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3)) := by
    have h := le_abs_self (c₄ * (j ^ 2 * t ^ 4))
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg j) (pow_nonneg ht0.le 4))] at h
    exact (by linarith only [h] : c₄ * j ^ 2 * t ^ 4 ≤ |c₄| * (j ^ 2 * t ^ 4)).trans
      (mul_le_mul_of_nonneg_left hj2_t4 (abs_nonneg _))
  have hcomb : (1 + |c₁| + |c₃| + |c₄|) * (t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3)) ≤
      c_dom * (j ^ 2 * t ^ 3) := by
    calc (1 + |c₁| + |c₃| + |c₄|) * (t ^ (1 / 2 : ℝ) * (j ^ 2 * t ^ 3))
        = ((1 + |c₁| + |c₃| + |c₄|) * t ^ (1 / 2 : ℝ)) * (j ^ 2 * t ^ 3) := by ring
      _ ≤ c_dom * (j ^ 2 * t ^ 3) := mul_le_mul_of_nonneg_right ht_dom hj2t3_nn
  linarith only [h1, h5_np, p1, p3, p4, hcomb]

/-- Nonpositivity of `tildeX k i j` whenever `i` is sufficiently large and `i ^ (7 / 12) ≤ j`. -/
theorem tildeX_nonpos_of_rpow_seven_twelfths_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i → (i : ℝ) ^ (7 / 12 : ℝ) ≤ (j : ℝ) →
      tildeX k i j ≤ 0 := by
  let B := airyScaleB k
  let a₁ := airyLargestRoot
  have hB_pos : 0 < B := airyScaleB_pos hk
  have ha1_neg : a₁ < 0 := airyLargestRoot_neg
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let c₁ : ℝ := a₁ * ((k : ℝ) - 2) * B ^ 2 / 6
  let c_dom : ℝ := ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))
  let c₃ : ℝ := (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1))
  let c₄ : ℝ := a₁ ^ 2 * ((k : ℝ) - 2) ^ 2 * B ^ 4 / 72
  let c₅ : ℝ := a₁ * ((k : ℝ) ^ 2 - 4) ^ 2 * B ^ 5 / 72
  have hc_dom_pos : 0 < c_dom := by dsimp [c_dom]; positivity
  have hc5_np : c₅ ≤ 0 := by
    dsimp [c₅]
    have hp : 0 ≤ ((k : ℝ) ^ 2 - 4) ^ 2 * B ^ 5 / 72 := by positivity
    have hmul : a₁ * (((k : ℝ) ^ 2 - 4) ^ 2 * B ^ 5 / 72) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha1_neg.le hp
    linarith only [hmul]
  let M : ℝ := 1 + |c₁| + |c₃| + |c₄|
  have hM_pos : 0 < M := by dsimp [M]; positivity
  obtain ⟨i₀, hi₀, hi₀_spec⟩ := rpow_neg_one_third_half_le_of_ge
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hc_dom_pos hM_pos))
  refine ⟨max i₀ 8, le_trans (by omega) (le_max_left _ _), fun {i j} hi hj ↦ ?_⟩
  have hi_i0 : i₀ ≤ i := (le_max_left _ _).trans hi
  have hi8 : 8 ≤ i := (le_max_right _ _).trans hi
  have hi2 : 2 ≤ i := hi₀.trans hi_i0
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hi_pos _
  obtain ⟨ht_le, ht_half⟩ := hi₀_spec hi_i0
  have ht1 : t < 1 := (ht_le.trans (min_le_left _ _)).trans_lt (by norm_num)
  have ht_dom : M * t ^ (1 / 2 : ℝ) ≤ c_dom := by
    have h := ht_half.trans (min_le_right _ _)
    calc M * t ^ (1 / 2 : ℝ) ≤ M * (c_dom / M) := mul_le_mul_of_nonneg_left h hM_pos.le
      _ = c_dom := mul_div_cancel₀ c_dom hM_pos.ne'
  have hj_rpow : t ^ (-7 / 4 : ℝ) ≤ (j : ℝ) := by
    have heq : (i : ℝ) ^ (7 / 12 : ℝ) = t ^ (-7 / 4 : ℝ) := by
      dsimp [t]; rw [← Real.rpow_mul hi_pos.le]; congr 1; norm_num
    exact heq ▸ hj
  have hj2t3 : t ^ (-1 / 2 : ℝ) ≤ (j : ℝ) ^ 2 * t ^ 3 := by
    have hj_nn : 0 ≤ t ^ (-7 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
    have hj_sq : (t ^ (-7 / 4 : ℝ)) ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ hj_nn hj_rpow 2
    calc t ^ (-1 / 2 : ℝ) = t ^ ((-7 / 4 : ℝ) * (2 : ℕ) + (3 : ℕ)) := by norm_num
      _ = t ^ ((-7 / 4 : ℝ) * (2 : ℕ)) * t ^ ((3 : ℕ) : ℝ) := Real.rpow_add ht0 _ _
      _ = (t ^ (-7 / 4 : ℝ)) ^ 2 * t ^ 3 := by
          rw [Real.rpow_mul ht0.le, Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ (j : ℝ) ^ 2 * t ^ 3 := mul_le_mul_of_nonneg_right hj_sq (pow_nonneg ht0.le 3)
  have h1 : 1 ≤ t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) := by
    calc (1 : ℝ) = t ^ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_add ht0]; norm_num
      _ ≤ t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) :=
          mul_le_mul_of_nonneg_left hj2t3 (Real.rpow_nonneg ht0.le _)
  have hjt_lo : t ^ (-3 / 4 : ℝ) ≤ (j : ℝ) * t := by
    calc t ^ (-3 / 4 : ℝ) = t ^ (-7 / 4 : ℝ) * t ^ (1 : ℝ) := by
          rw [← Real.rpow_add ht0]; norm_num
      _ = t ^ (-7 / 4 : ℝ) * t := by rw [Real.rpow_one]
      _ ≤ (j : ℝ) * t := mul_le_mul_of_nonneg_right hj_rpow ht0.le
  have hjt2 : (j : ℝ) * t ^ 2 ≤ t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) := by
    have hjt_pos : 0 < (j : ℝ) * t := lt_of_lt_of_le (Real.rpow_pos_of_pos ht0 _) hjt_lo
    have hmul : (j : ℝ) * t ^ 2 * t ^ (-3 / 4 : ℝ) ≤ (j : ℝ) * t ^ 2 * ((j : ℝ) * t) :=
      mul_le_mul_of_nonneg_left hjt_lo (by positivity)
    have ht34_le : t ^ (3 / 4 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by norm_num)
    calc (j : ℝ) * t ^ 2 = (j : ℝ) * t ^ 2 * t ^ (-3 / 4 : ℝ) * t ^ (3 / 4 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add ht0, show (-3 / 4 : ℝ) + 3 / 4 = 0 by norm_num,
            Real.rpow_zero, mul_one]
      _ ≤ ((j : ℝ) * t ^ 2 * ((j : ℝ) * t)) * t ^ (1 / 2 : ℝ) :=
          mul_le_mul hmul ht34_le (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) := by ring
  have hjt3 : (j : ℝ) * t ^ 3 ≤ t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) := by
    calc (j : ℝ) * t ^ 3 = ((j : ℝ) * t ^ 2) * t := by ring
      _ ≤ ((j : ℝ) * t ^ 2) * 1 := mul_le_mul_of_nonneg_left ht1.le (by positivity)
      _ = (j : ℝ) * t ^ 2 := mul_one _
      _ ≤ t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) := hjt2
  have hj2t4 : (j : ℝ) ^ 2 * t ^ 4 ≤ t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) := by
    have ht_le_half : t ≤ t ^ (1 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    calc (j : ℝ) ^ 2 * t ^ 4 = t * ((j : ℝ) ^ 2 * t ^ 3) := by ring
      _ ≤ t ^ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * t ^ 3) :=
          mul_le_mul_of_nonneg_right ht_le_half (by positivity)
  have hP_np : polyP k 0 (j : ℝ) t ≤ 0 := by
    rw [polyP_def, zero_mul, zero_mul, add_zero]
    exact polyP_zero_nonpos_alg hc_dom_pos (Nat.cast_nonneg j) ht0 h1 hjt2 hjt3 hj2t4 hc5_np
      ht_dom
  have hAi_pos : 0 < Real.airyAi (a₁ + B * ((j : ℝ) + 1) * t) :=
    airyAi_pos_of_gt_airyLargestRoot (by linarith [show 0 < B * ((j : ℝ) + 1) * t by positivity])
  rw [tildeX_eq_polyP hk (by exact_mod_cast (by omega : 0 < i)) (j : ℤ)]
  exact mul_nonpos_of_nonpos_of_nonneg hP_np hAi_pos.le

/-- Global lower-bound recurrence (`main.tex:757`) for `max (tildeX k i j) 0`: holds for all
sufficiently large `i` and **all** `j : ℕ`. -/
theorem max_tildeX_rec_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i →
      max (tildeX k i j) 0 * tildeS k i ≤
        dyckWeightU k i j * max (tildeX k (i - 1) ((j : ℤ) - 1)) 0 +
          max (tildeX k (i - 1) ((j : ℤ) + k - 1)) 0 := by
  obtain ⟨i₁, hi₁, hrec⟩ := tildeX_rec_le hk (by norm_num : (0 : ℝ) < 1 / 12)
  obtain ⟨i₂, hi₂, hnp⟩ := tildeX_nonpos_of_rpow_seven_twelfths_le hk
  refine ⟨max i₁ (max (i₂ + 1) 8), le_trans hi₁ (le_max_left _ _), fun {i j} hi ↦ ?_⟩
  have hi_i1 : i₁ ≤ i := (le_max_left _ _).trans hi
  have hi_i2 : i₂ ≤ i := le_trans (by omega) ((le_max_right _ _).trans hi)
  have hi_pred_i2 : i₂ ≤ i - 1 := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hi)
    omega
  have hi8 : 8 ≤ i := (le_max_right _ _).trans ((le_max_right _ _).trans hi)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_rpow_le : (i : ℝ) ^ (7 / 12 : ℝ) ≤ (i : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ i))
      (by norm_num : (7 / 12 : ℝ) ≤ 1)
  rcases le_or_gt (tildeX k i j) 0 with hle | hgt
  · rw [max_eq_right hle, zero_mul]
    rcases le_or_gt j i with hji | hij
    · have hU := dyckWeightU_nonneg (k := k) (i := (i : ℤ)) (j := (j : ℤ)) hk
        (by exact_mod_cast (by omega : 1 ≤ i)) (Int.natCast_nonneg j)
        (by exact_mod_cast (by omega : j ≤ i + k))
      exact add_nonneg (mul_nonneg hU (le_max_right _ _)) (le_max_right _ _)
    · cases j with
      | zero => omega
      | succ j' =>
        have hp_le : ((i - 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) ≤ (j' : ℝ) := by
          have h1 : ((i - 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) ≤ (i : ℝ) ^ (7 / 12 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le i 1) (by norm_num)
          have h2 : (i : ℝ) ≤ (j' : ℝ) := by exact_mod_cast (by omega : i ≤ j')
          exact h1.trans (hi_rpow_le.trans h2)
        have hnp' := hnp hi_pred_i2 hp_le
        rw [show ((i : ℕ) : ℤ) - 1 = (((i - 1 : ℕ) : ℕ) : ℤ) by omega,
          show ((j'.succ : ℕ) : ℤ) - 1 = (j' : ℤ) by omega,
          max_eq_right hnp', mul_zero, zero_add]
        exact le_max_right _ _
  · have hj_lt : (j : ℝ) < (i : ℝ) ^ (7 / 12 : ℝ) := by
      by_contra! hge
      linarith [hnp hi_i2 hge]
    have hji : j ≤ i := by
      have : (j : ℝ) < (i : ℝ) := hj_lt.trans_le hi_rpow_le
      exact_mod_cast this.le
    have hU := dyckWeightU_nonneg (k := k) (i := (i : ℤ)) (j := (j : ℤ)) hk
      (by exact_mod_cast (by omega : 1 ≤ i)) (Int.natCast_nonneg j)
      (by exact_mod_cast (by omega : j ≤ i + k))
    have hj_exp : (j : ℝ) ≤ (i : ℝ) ^ (2 / 3 - (1 / 12 : ℝ)) := by
      simpa only [show (2 / 3 : ℝ) - 1 / 12 = 7 / 12 by norm_num] using hj_lt.le
    rw [max_eq_left hgt.le]
    refine (hrec hi_i1 hj_exp).trans (add_le_add ?_ (le_max_left _ _))
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hU

/-! ### 3. Compiled-Source Discrepancy Counterexamples (`main.tex:710`, `736`) -/

private lemma abs_airyAi_add_sub_mul_deriv_le :
    ∃ C > 0, ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      |Real.airyAi (airyLargestRoot + δ) - δ * deriv Real.airyAi airyLargestRoot| ≤
        C * δ ^ 2 := by
  let a₁ := airyLargestRoot
  obtain ⟨C₀, hC₀_pos, hTay⟩ := exists_abs_airyAi_sub_taylor5_le_of_abs_le |a₁|
  let R_sin : ℝ := |a₁| / 6 + 1 / 12 + a₁ ^ 2 / 120
  let C_Aip : ℝ := |deriv Real.airyAi a₁|
  let C : ℝ := C₀ + R_sin * C_Aip + 1
  refine ⟨C, by dsimp [C]; positivity, fun {δ} hδ0 hδ1 ↦ ?_⟩
  have habs_δ : |δ| ≤ 1 := by rw [abs_of_nonneg hδ0]; exact hδ1
  have h5 := hTay (z₀ := a₁) (δ := δ) le_rfl habs_δ
  rw [airyAi_airyLargestRoot, mul_zero, zero_add] at h5
  have hcos_sub : airyTaylorSin5 a₁ δ - δ =
      δ ^ 3 * (a₁ / 6 + 1 / 12 * δ + a₁ ^ 2 / 120 * δ ^ 2) := by
    rw [airyTaylorSin5_def]; ring
  have hsin_diff : |airyTaylorSin5 a₁ δ - δ| ≤ R_sin * δ ^ 2 := by
    rw [hcos_sub, abs_mul, abs_pow, abs_of_nonneg hδ0]
    have htri : |a₁ / 6 + 1 / 12 * δ + a₁ ^ 2 / 120 * δ ^ 2| ≤ R_sin := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans ?_) ?_
      · refine add_le_add ?_ ?_
        · rw [abs_div, show |(6 : ℝ)| = 6 by norm_num]
        · rw [abs_mul, abs_of_nonneg hδ0, show |(1 / 12 : ℝ)| = 1 / 12 by norm_num]
          linarith
      · rw [abs_mul, abs_pow, abs_of_nonneg hδ0,
          abs_of_nonneg (by positivity : 0 ≤ a₁ ^ 2 / 120)]
        nlinarith [sq_nonneg a₁, pow_le_one₀ (n := 2) hδ0 hδ1]
    have hδ3 : δ ^ 3 ≤ δ ^ 2 := by nlinarith
    exact (mul_le_mul hδ3 htri (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hδ6 : |δ| ^ 6 ≤ δ ^ 2 := by
    rw [abs_of_nonneg hδ0]
    have h1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0 hδ1
    calc δ ^ 6 = δ ^ 2 * δ ^ 4 := by ring
      _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)
      _ = δ ^ 2 := mul_one _
  have hsplit : Real.airyAi (a₁ + δ) - δ * deriv Real.airyAi a₁ =
      (Real.airyAi (a₁ + δ) - airyTaylorSin5 a₁ δ * deriv Real.airyAi a₁) +
        (airyTaylorSin5 a₁ δ - δ) * deriv Real.airyAi a₁ := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hrem1 : |Real.airyAi (a₁ + δ) - airyTaylorSin5 a₁ δ * deriv Real.airyAi a₁| ≤ C₀ * δ ^ 2 :=
    h5.trans (mul_le_mul_of_nonneg_left hδ6 hC₀_pos.le)
  have hrem2 : |(airyTaylorSin5 a₁ δ - δ) * deriv Real.airyAi a₁| ≤ R_sin * C_Aip * δ ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hsin_diff (abs_nonneg _)).trans_eq (by ring)
  calc _ ≤ C₀ * δ ^ 2 + R_sin * C_Aip * δ ^ 2 := add_le_add hrem1 hrem2
    _ ≤ C * δ ^ 2 := by dsimp [C]; nlinarith [sq_nonneg δ]

/-- **Erratum witness (`main.tex:710`)**: literal Lemma `lem:RelaxedXLower` writes
$\tilde{X}_{i, j} \tilde{s}_i \le U(i, j) \tilde{X}_{i - 1, j + 1} + \tilde{X}_{i - 1, j - 1}$,
which reverses the shift indices relative to `\eqref{eq:Dyckrecurelaxed}`. Even for $k = 2$ and
$j = 2$, this reversed inequality fails for all sufficiently large $i$. -/
theorem not_lem_RelaxedXLower_literal :
    ¬ ∃ i₀ : ℕ, ∀ {i j : ℕ}, i₀ ≤ i → (j : ℝ) < (i : ℝ) ^ (2 / 3 - (1 / 3 : ℝ)) →
      tildeX 2 i j * tildeS 2 i ≤
        dyckWeightU 2 i j * tildeX 2 (i - 1) ((j : ℤ) + 1) +
          tildeX 2 (i - 1) ((j : ℤ) - 1) := by
  rintro ⟨i₀, hlit⟩
  let B := airyScaleB 2
  let a₁ := airyLargestRoot
  have hB_pos : 0 < B := airyScaleB_pos (by omega)
  have hd_pos : 0 < deriv Real.airyAi a₁ := deriv_airyAi_airyLargestRoot_pos
  obtain ⟨i₁, hi₁, hbd⟩ := bounded_z0_residual_bound (k := 2) (by omega) (η := 0) le_rfl
  obtain ⟨C_lin, hC_lin_pos, hAi_lin⟩ :=
    exists_abs_airyAi_le_linear_Icc (a := a₁ - 1) (b := 3) (by linarith)
      (by linarith [airyLargestRoot_neg])
  obtain ⟨C_t, hC_t_pos, hTay2⟩ := abs_airyAi_add_sub_mul_deriv_le
  let C_rem : ℝ := 12 * B * C_lin
  let C_diff : ℝ := 80 * B ^ 2 * C_t + 288 * B * C_lin + 1
  let c₀ : ℝ := 2 * B * deriv Real.airyAi a₁
  have hC_rem_pos : 0 < C_rem := by dsimp [C_rem]; positivity
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let c_thr : ℝ := min (1 / (8 * B + 1)) (min (c₀ / (2 * C_diff)) (c₀ / (2 * C_rem + 1)))
  have hc_thr_pos : 0 < c_thr := by
    dsimp [c_thr]
    exact lt_min (by positivity) (lt_min (div_pos hc₀_pos (by dsimp [C_diff]; positivity))
      (div_pos hc₀_pos (by positivity)))
  obtain ⟨i₂, hi₂, hi₂_spec⟩ := rpow_neg_one_third_half_le_of_ge hc_thr_pos
  let i : ℕ := max (max i₀ i₁) (max i₂ 27)
  have hi_i0 : i₀ ≤ i := (le_max_left _ _).trans (le_max_left _ _)
  have hi_i1 : i₁ ≤ i := (le_max_right _ _).trans (le_max_left _ _)
  have hi_i2 : i₂ ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hi27 : 27 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  have hi2 : 2 ≤ i := by omega
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
  let t₁ : ℝ := ((i - 1 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
  obtain ⟨ht0, ht1, ht1_sub_nn, ht1_diff, _, _⟩ := rpow_sub_one_neg_one_third_bounds hi2
  change 0 < t at ht0
  change t < 1 at ht1
  change 0 ≤ t₁ - t at ht1_sub_nn
  change t₁ - t ≤ 2 * t ^ 4 at ht1_diff
  obtain ⟨ht_le_thr, ht_half_le_thr⟩ := hi₂_spec hi_i2
  change t ≤ c_thr at ht_le_thr
  change t ^ (1 / 2 : ℝ) ≤ c_thr at ht_half_le_thr
  have h8Bt : 8 * B * t ≤ 1 := by
    have h := ht_le_thr.trans (min_le_left _ _)
    calc 8 * B * t ≤ 8 * B * (1 / (8 * B + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 8 * B / (8 * B + 1) := mul_one_div _ _
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only)
  have ht_diff : C_diff * t ≤ c₀ / 2 := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_diff * t ≤ C_diff * (c₀ / (2 * C_diff)) :=
          mul_le_mul_of_nonneg_left h (by dsimp [C_diff]; positivity)
      _ = c₀ / 2 := by field_simp [show C_diff ≠ 0 by dsimp [C_diff]; positivity]
  have hhalf_rem : C_rem * t ^ (1 / 2 : ℝ) < c₀ / 2 := by
    have h := ht_half_le_thr.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc C_rem * t ^ (1 / 2 : ℝ) ≤ C_rem * (c₀ / (2 * C_rem + 1)) :=
          mul_le_mul_of_nonneg_left h hC_rem_pos.le
      _ < C_rem * (c₀ / (2 * C_rem)) := by
          refine mul_lt_mul_of_pos_left ?_ hC_rem_pos
          exact div_lt_div_of_pos_left hc₀_pos (by positivity) (by linarith only)
      _ = c₀ / 2 := by field_simp [hC_rem_pos.ne']
  have hj_lt : (2 : ℝ) < (i : ℝ) ^ (2 / 3 - (1 / 3 : ℝ)) := by
    rw [show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by norm_num]
    have h27 : (27 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi27
    have h3 : (3 : ℝ) ≤ (i : ℝ) ^ (1 / 3 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) h27 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h27_eq : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith only [hp, h27_eq]
    linarith only [h3]
  have hlit_2 := hlit hi_i0 hj_lt
  have hz₀_le2 : a₁ + B * ((2 : ℝ) + 1) * t ≤ 2 := by
    have ha1_neg : a₁ < 0 := airyLargestRoot_neg
    linarith only [ha1_neg, h8Bt]
  obtain ⟨hdenom_pos, _, _, herr⟩ := hbd hi_i1 hz₀_le2
  change 0 < ((2 : ℝ) - 1) + (2 : ℝ) * t ^ 3 at hdenom_pos
  have hres := hatX_cleared_residual_eq (k := 2) (by omega) 0 (-1) hi2 2
  have hs : (2 : ℝ) * (1 + a₁ / B * t ^ 2 + (7 * (2 : ℝ) - 6) / 6 * t ^ 3) +
      (-1) * (2 : ℝ) * t ^ (7 / 2 : ℝ) = tildeS 2 i := by
    rw [tildeS_eq_s0_sub hi2]; ring
  have hres_lo : -(((2 : ℝ) * (((2 : ℝ) - 1) + (2 : ℝ) * t ^ 3) * polyP 2 0 2 t * t ^ (7 / 2 : ℝ) *
        Real.airyAi (a₁ + B * ((2 : ℝ) + 1) * t)) * 2) ≤
      (((2 : ℝ) - 1) + (2 : ℝ) * t ^ 3) *
        (tildeX 2 i 2 * tildeS 2 i -
          (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 1 + tildeX 2 (i - 1) 3)) := by
    have h_aux : -((((2 : ℕ) : ℝ) * ((((2 : ℕ) : ℝ) - 1) + ((2 : ℕ) : ℝ) * t ^ 3) *
        polyP 2 0 ((2 : ℕ) : ℝ) t * t ^ (7 / 2 : ℝ) *
        Real.airyAi (a₁ + B * (((2 : ℕ) : ℝ) + 1) * t)) * 2) ≤
      ((((2 : ℕ) : ℝ) - 1) + ((2 : ℕ) : ℝ) * t ^ 3) *
        (hatX 2 0 i ((2 : ℕ) : ℤ) *
          (((2 : ℕ) : ℝ) * (1 + a₁ / B * t ^ 2 + (7 * ((2 : ℕ) : ℝ) - 6) / 6 * t ^ 3) +
            (-1) * ((2 : ℕ) : ℝ) * t ^ (7 / 2 : ℝ)) -
          (dyckWeightU 2 i ((2 : ℕ) : ℤ) * hatX 2 0 (i - 1) (((2 : ℕ) : ℤ) - 1) +
            hatX 2 0 (i - 1) (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) - 1))) := by
      rw [hres]
      dsimp only [t, t₁, B, a₁]
      linarith only [(abs_le.mp herr).1]
    rw [← hs]
    simpa only [tildeX_eq_hatX_zero, Nat.cast_ofNat, Int.cast_ofNat,
      show (2 : ℤ) - 1 = 1 by decide,
      show (2 : ℤ) + 2 - 1 = 3 by decide] using h_aux
  have hP202_le : polyP 2 0 2 t ≤ 1 := by
    rw [polyP_def]; norm_num
    have hnn : 0 ≤ t ^ 3 := by positivity
    linarith only [hnn]
  have hz₀_mem : a₁ + B * ((2 : ℝ) + 1) * t ∈ Set.Icc (a₁ - 1) 3 := by
    have hnn : 0 ≤ B * ((2 : ℝ) + 1) * t := by positivity
    exact ⟨by linarith only [hnn], hz₀_le2.trans (by norm_num)⟩
  have hAi_z0_pos : 0 ≤ Real.airyAi (a₁ + B * ((2 : ℝ) + 1) * t) :=
    (airyAi_pos_of_gt_airyLargestRoot
      (by linarith only [show 0 < B * ((2 : ℝ) + 1) * t by positivity])).le
  have hAi_z0_le : Real.airyAi (a₁ + B * ((2 : ℝ) + 1) * t) ≤ 3 * B * C_lin * t := by
    have h1 := hAi_lin _ hz₀_mem
    rw [abs_of_nonneg hAi_z0_pos, show a₁ + B * ((2 : ℝ) + 1) * t - a₁ = 3 * B * t by ring,
      abs_of_nonneg (by positivity)] at h1
    linarith only [h1]
  have hres_true_lo : -(C_rem * t ^ (9 / 2 : ℝ)) ≤
      tildeX 2 i 2 * tildeS 2 i -
        (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 1 + tildeX 2 (i - 1) 3) := by
    have hpow92 : t ^ (7 / 2 : ℝ) * t = t ^ (9 / 2 : ℝ) := by
      calc t ^ (7 / 2 : ℝ) * t = t ^ (7 / 2 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (9 / 2 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
    have hdiv_le : -((4 : ℝ) * polyP 2 0 2 t * t ^ (7 / 2 : ℝ) *
          Real.airyAi (a₁ + B * ((2 : ℝ) + 1) * t)) ≤
        tildeX 2 i 2 * tildeS 2 i -
          (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 1 + tildeX 2 (i - 1) 3) := by
      have hmul : (((2 : ℝ) - 1) + (2 : ℝ) * t ^ 3) * (-((4 : ℝ) * polyP 2 0 2 t *
            t ^ (7 / 2 : ℝ) * Real.airyAi (a₁ + B * ((2 : ℝ) + 1) * t))) ≤
          (((2 : ℝ) - 1) + (2 : ℝ) * t ^ 3) *
            (tildeX 2 i 2 * tildeS 2 i -
              (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 1 + tildeX 2 (i - 1) 3)) := by
        linarith only [hres_lo]
      exact le_of_mul_le_mul_left hmul hdenom_pos
    have hnum : 4 * polyP 2 0 2 t * t ^ (7 / 2 : ℝ) * Real.airyAi (a₁ + B * ((2 : ℝ) + 1) * t) ≤
        C_rem * t ^ (9 / 2 : ℝ) := by
      have ht72_nn : 0 ≤ t ^ (7 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
      calc 4 * polyP 2 0 2 t * t ^ (7 / 2 : ℝ) * Real.airyAi (a₁ + B * ((2 : ℝ) + 1) * t)
          ≤ 4 * 1 * t ^ (7 / 2 : ℝ) * (3 * B * C_lin * t) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hP202_le]) ht72_nn)
              hAi_z0_le hAi_z0_pos (by positivity)
        _ = C_rem * (t ^ (7 / 2 : ℝ) * t) := by dsimp [C_rem]; ring
        _ = C_rem * t ^ (9 / 2 : ℝ) := by rw [hpow92]
    linarith only [hdiv_le, hnum]
  have ht1_le_2t : t₁ ≤ 2 * t := by
    have ht3_eq : t ^ 3 = (i : ℝ)⁻¹ := (rpow_neg_one_third_powers hi2).2.2.2.1
    have ht4_le : 2 * t ^ 4 ≤ t := by
      have h2t3 : 2 * t ^ 3 ≤ 1 := by
        rw [ht3_eq, ← div_eq_mul_inv, div_le_one hi_pos]; exact_mod_cast hi2
      calc 2 * t ^ 4 = (2 * t ^ 3) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2t3 ht0.le
        _ = t := one_mul t
    linarith only [ht1_diff, ht4_le]
  have ht1_nn : 0 ≤ t₁ := by linarith only [ht1_sub_nn, ht0]
  have h1mU : t ^ 3 ≤ 1 - dyckWeightU 2 i 2 := by
    have ht3_eq : t ^ 3 = (i : ℝ)⁻¹ := (rpow_neg_one_third_powers hi2).2.2.2.1
    have heq : 1 - dyckWeightU 2 i 2 = 2 / ((i : ℝ) + 2) := by
      rw [dyckWeightU_def]
      norm_num
      field_simp [show (i : ℝ) + 2 ≠ 0 by positivity]
      ring
    rw [ht3_eq, heq, ← one_div, div_le_div_iff₀ hi_pos (by positivity)]
    have hi_ge2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
    linarith only [hi_ge2]
  have hi1_pos : (0 : ℤ) < ((i - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < i - 1)
  have h4Bt1 : 4 * B * t₁ ≤ 1 := by
    calc 4 * B * t₁ ≤ 4 * B * (2 * t) := mul_le_mul_of_nonneg_left ht1_le_2t (by positivity)
      _ = 8 * B * t := by ring
      _ ≤ 1 := h8Bt
  have h2Bt1 : 2 * B * t₁ ≤ 1 := by
    have hnn : 0 ≤ 2 * B * t₁ := by positivity
    linarith only [h4Bt1, hnn]
  have ht1_sq : t₁ ^ 2 ≤ 4 * t ^ 2 := by nlinarith only [ht1_nn, ht1_le_2t]
  have hAi3 : 4 * B * t₁ * deriv Real.airyAi a₁ - 64 * B ^ 2 * C_t * t ^ 2 ≤
      Real.airyAi (a₁ + 4 * B * t₁) := by
    have hT := (abs_le.mp (hTay2 (by positivity) h4Bt1)).1
    have hsub : (4 * B * t₁) ^ 2 * C_t ≤ 64 * B ^ 2 * C_t * t ^ 2 := by
      calc (4 * B * t₁) ^ 2 * C_t = 16 * B ^ 2 * C_t * t₁ ^ 2 := by ring
        _ ≤ 16 * B ^ 2 * C_t * (4 * t ^ 2) := mul_le_mul_of_nonneg_left ht1_sq (by positivity)
        _ = 64 * B ^ 2 * C_t * t ^ 2 := by ring
    linarith only [hT, hsub]
  have hAi1 : Real.airyAi (a₁ + 2 * B * t₁) ≤
      2 * B * t₁ * deriv Real.airyAi a₁ + 16 * B ^ 2 * C_t * t ^ 2 := by
    have hT := (abs_le.mp (hTay2 (by positivity) h2Bt1)).2
    have hsub : (2 * B * t₁) ^ 2 * C_t ≤ 16 * B ^ 2 * C_t * t ^ 2 := by
      calc (2 * B * t₁) ^ 2 * C_t = 4 * B ^ 2 * C_t * t₁ ^ 2 := by ring
        _ ≤ 4 * B ^ 2 * C_t * (4 * t ^ 2) := mul_le_mul_of_nonneg_left ht1_sq (by positivity)
        _ = 16 * B ^ 2 * C_t * t ^ 2 := by ring
    linarith only [hT, hsub]
  have hAi3_mem : a₁ + 4 * B * t₁ ∈ Set.Icc (a₁ - 1) 3 := by
    have ha1_neg : a₁ < 0 := airyLargestRoot_neg
    have hnn : 0 ≤ 4 * B * t₁ := by positivity
    exact ⟨by linarith only [hnn], by linarith only [ha1_neg, h4Bt1]⟩
  have hAi3_pos : 0 ≤ Real.airyAi (a₁ + 4 * B * t₁) :=
    (airyAi_pos_of_gt_airyLargestRoot
      (by linarith only [show 0 < 4 * B * t₁ by nlinarith only [hB_pos, ht1_sub_nn, ht0]])).le
  have hAi3_le : Real.airyAi (a₁ + 4 * B * t₁) ≤ 8 * B * C_lin * t := by
    have h1 := hAi_lin _ hAi3_mem
    rw [abs_of_nonneg hAi3_pos, show a₁ + 4 * B * t₁ - a₁ = 4 * B * t₁ by ring,
      abs_of_nonneg (by positivity)] at h1
    have h2 : C_lin * (4 * B * t₁) ≤ 8 * B * C_lin * t := by
      calc C_lin * (4 * B * t₁) = 4 * B * C_lin * t₁ := by ring
        _ ≤ 4 * B * C_lin * (2 * t) := mul_le_mul_of_nonneg_left ht1_le_2t (by positivity)
        _ = 8 * B * C_lin * t := by ring
    linarith only [h1, h2]
  have ht1_3_le : t₁ ^ 3 ≤ 8 * t := by
    have ht1_le1 : t₁ ≤ 1 := (rpow_sub_one_neg_one_third_bounds (by omega : 2 ≤ i - 1)).2.1.le
    have htsq : t₁ ^ 3 ≤ t₁ := by
      calc t₁ ^ 3 = t₁ * t₁ ^ 2 := by ring
        _ ≤ t₁ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht1_nn ht1_le1) ht1_nn
        _ = t₁ := mul_one _
    linarith only [htsq, ht1_le_2t, ht0]
  have hX3 : tildeX 2 (i - 1) 3 ≥
      4 * B * t₁ * deriv Real.airyAi a₁ - (64 * B ^ 2 * C_t + 288 * B * C_lin) * t ^ 2 := by
    rw [show ((i : ℕ) - 1 : ℤ) = (((i - 1 : ℕ) : ℕ) : ℤ) by omega,
      tildeX_eq_polyP (by omega) hi1_pos 3]
    simp only [Int.cast_natCast, Int.cast_ofNat]
    change polyP 2 0 3 t₁ * Real.airyAi (a₁ + B * ((3 : ℝ) + 1) * t₁) ≥ _
    have hP3 : polyP 2 0 3 t₁ = 1 - 9 / 2 * t₁ ^ 3 := by rw [polyP_def]; norm_num; ring
    have hring : B * ((3 : ℝ) + 1) * t₁ = 4 * B * t₁ := by ring
    rw [hP3, hring, sub_mul, one_mul]
    have hrem : 9 / 2 * t₁ ^ 3 * Real.airyAi (a₁ + 4 * B * t₁) ≤ 288 * B * C_lin * t ^ 2 := by
      calc 9 / 2 * t₁ ^ 3 * Real.airyAi (a₁ + 4 * B * t₁)
          ≤ 9 / 2 * (8 * t) * (8 * B * C_lin * t) :=
            mul_le_mul (by linarith only [ht1_3_le]) hAi3_le hAi3_pos (by positivity)
        _ = 288 * B * C_lin * t ^ 2 := by ring
    linarith only [hAi3, hrem]
  have hX1 : tildeX 2 (i - 1) 1 ≤
      2 * B * t₁ * deriv Real.airyAi a₁ + 16 * B ^ 2 * C_t * t ^ 2 := by
    rw [show ((i : ℕ) - 1 : ℤ) = (((i - 1 : ℕ) : ℕ) : ℤ) by omega,
      tildeX_eq_polyP (by omega) hi1_pos 1]
    simp only [Int.cast_natCast, Int.cast_one]
    change polyP 2 0 1 t₁ * Real.airyAi (a₁ + B * ((1 : ℝ) + 1) * t₁) ≤ _
    have hP1 : polyP 2 0 1 t₁ ≤ 1 := by
      rw [polyP_def]; norm_num
      have hnn : 0 ≤ t₁ ^ 3 := by positivity
      linarith only [hnn]
    have harg1 : 0 < B * ((1 : ℝ) + 1) * t₁ := by nlinarith only [hB_pos, ht1_sub_nn, ht0]
    have hAi1_pos : 0 ≤ Real.airyAi (a₁ + B * ((1 : ℝ) + 1) * t₁) :=
      (airyAi_pos_of_gt_airyLargestRoot (by linarith only [harg1])).le
    have hring : B * ((1 : ℝ) + 1) * t₁ = 2 * B * t₁ := by ring
    rw [hring] at hAi1_pos ⊢
    exact (mul_le_mul_of_nonneg_right hP1 hAi1_pos).trans (by simpa only [one_mul] using hAi1)
  have hX_diff : c₀ / 2 * t ≤ tildeX 2 (i - 1) 3 - tildeX 2 (i - 1) 1 := by
    have hmain : c₀ * t ≤ 2 * B * t₁ * deriv Real.airyAi a₁ := by
      have h1 : t ≤ t₁ := by linarith only [ht1_sub_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * B * deriv Real.airyAi a₁)
      linarith only [h2, show c₀ * t = 2 * B * deriv Real.airyAi a₁ * t from rfl]
    have hrem : C_diff * t ^ 2 ≤ c₀ / 2 * t := by
      calc C_diff * t ^ 2 = (C_diff * t) * t := by ring
        _ ≤ (c₀ / 2) * t := mul_le_mul_of_nonneg_right ht_diff ht0.le
        _ = c₀ / 2 * t := by ring
    have h80 : (80 * B ^ 2 * C_t + 288 * B * C_lin) * t ^ 2 ≤ C_diff * t ^ 2 := by
      have heq : C_diff = 80 * B ^ 2 * C_t + 288 * B * C_lin + 1 := rfl
      rw [heq]
      nlinarith only [sq_nonneg t]
    linarith only [hX3, hX1, hmain, hrem, h80]
  have hrhs_diff : c₀ / 2 * t ^ 4 ≤
      (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 1 + tildeX 2 (i - 1) 3) -
        (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 3 + tildeX 2 (i - 1) 1) := by
    have heq : (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 1 + tildeX 2 (i - 1) 3) -
        (dyckWeightU 2 i 2 * tildeX 2 (i - 1) 3 + tildeX 2 (i - 1) 1) =
        (1 - dyckWeightU 2 i 2) * (tildeX 2 (i - 1) 3 - tildeX 2 (i - 1) 1) := by ring
    rw [heq]
    calc c₀ / 2 * t ^ 4 = t ^ 3 * (c₀ / 2 * t) := by ring
      _ ≤ (1 - dyckWeightU 2 i 2) * (tildeX 2 (i - 1) 3 - tildeX 2 (i - 1) 1) :=
          mul_le_mul h1mU hX_diff (by positivity) ((by positivity : 0 ≤ t ^ 3).trans h1mU)
  have hrem_strict : C_rem * t ^ (9 / 2 : ℝ) < c₀ / 2 * t ^ 4 := by
    have hpow : t ^ (9 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * t ^ 4 := by
      rw [← Real.rpow_natCast t 4, ← Real.rpow_add ht0]; norm_num
    rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hhalf_rem (by positivity)
  have hlit_2' : tildeX 2 i 2 * tildeS 2 i ≤
      dyckWeightU 2 i 2 * tildeX 2 (i - 1) 3 + tildeX 2 (i - 1) 1 := by
    simpa only [Nat.cast_ofNat,
      show (2 : ℤ) + 1 = 3 by decide,
      show (2 : ℤ) - 1 = 1 by decide] using hlit_2
  linarith only [hres_true_lo, hrhs_diff, hrem_strict, hlit_2']

private lemma polyP_three_one_ge {η t₁ : ℝ} (hη : 0 ≤ η) (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) :
    let a₁ := airyLargestRoot
    let B := airyScaleB 3
    let C_p :=
      |a₁| * B ^ 2 / 6 + 5 / 12 + 5 / 6 + a₁ ^ 2 * B ^ 4 / 72 + 25 * |a₁| * B ^ 5 / 72 + 1
    1 - C_p * t₁ ≤ polyP 3 η 1 t₁ := by
  intro a₁ B C_p
  have ht1_le : ∀ n : ℕ, 1 ≤ n → t₁ ^ n ≤ t₁ := fun n hn ↦ by
    cases n with
    | zero => omega
    | succ m =>
      calc t₁ ^ (m + 1) = t₁ * t₁ ^ m := by ring
        _ ≤ t₁ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht₁0 ht₁1) ht₁0
        _ = t₁ := mul_one _
  have hB0 : 0 ≤ B := (airyScaleB_pos (by omega : 2 ≤ 3)).le
  have ha1_neg : a₁ < 0 := airyLargestRoot_neg
  have hpol : polyP 3 η 1 t₁ = 1 - a₁ * B ^ 2 / 6 * t₁ ^ 2 - 5 / 12 * t₁ ^ 3 +
      5 / 6 * t₁ ^ 3 + a₁ ^ 2 * B ^ 4 / 72 * t₁ ^ 4 + 25 * a₁ * B ^ 5 / 72 * t₁ ^ 5 +
      η * t₁ ^ 6 := by
    rw [polyP_def]; norm_num; dsimp [a₁, B]; ring
  rw [hpol]
  have h1 : -(|a₁| * B ^ 2 / 6 * t₁) ≤ -(a₁ * B ^ 2 / 6 * t₁ ^ 2) := by
    have hpos : 0 ≤ -(a₁ * B ^ 2 / 6 * t₁ ^ 2) := by
      have : a₁ * B ^ 2 / 6 * t₁ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha1_neg.le (sq_nonneg B))
          (by norm_num)) (sq_nonneg t₁)
      linarith only [this]
    have hneg : 0 ≤ |a₁| * B ^ 2 / 6 * t₁ := by positivity
    linarith only [hpos, hneg]
  have h2 : -(5 / 12 * t₁) ≤ -(5 / 12 * t₁ ^ 3) := by
    linarith only [ht1_le 3 (by omega)]
  have h3 : -(5 / 6 * t₁) ≤ 5 / 6 * t₁ ^ 3 := by
    have hnn1 : 0 ≤ 5 / 6 * t₁ ^ 3 := by positivity
    have hnn2 : 0 ≤ 5 / 6 * t₁ := by positivity
    linarith only [hnn1, hnn2]
  have h4 : -(a₁ ^ 2 * B ^ 4 / 72 * t₁) ≤ a₁ ^ 2 * B ^ 4 / 72 * t₁ ^ 4 := by
    have hnn1 : 0 ≤ a₁ ^ 2 * B ^ 4 / 72 * t₁ ^ 4 := by positivity
    have hnn2 : 0 ≤ a₁ ^ 2 * B ^ 4 / 72 * t₁ := by positivity
    linarith only [hnn1, hnn2]
  have h5 : -(25 * |a₁| * B ^ 5 / 72 * t₁) ≤ 25 * a₁ * B ^ 5 / 72 * t₁ ^ 5 := by
    have hle : t₁ ^ 5 ≤ t₁ := ht1_le 5 (by omega)
    have hcoeff : 0 ≤ 25 * |a₁| * B ^ 5 / 72 := by positivity
    have hmul : -(25 * |a₁| * B ^ 5 / 72 * t₁) ≤ -(25 * |a₁| * B ^ 5 / 72 * t₁ ^ 5) := by
      nlinarith only [hle, hcoeff]
    have ha_eq : -(25 * |a₁| * B ^ 5 / 72 * t₁ ^ 5) = 25 * a₁ * B ^ 5 / 72 * t₁ ^ 5 := by
      rw [abs_of_neg ha1_neg]; ring
    exact hmul.trans_eq ha_eq
  have h6 : 0 ≤ η * t₁ ^ 6 := by positivity
  have hC_split : C_p * t₁ = |a₁| * B ^ 2 / 6 * t₁ + 5 / 12 * t₁ + 5 / 6 * t₁ +
      a₁ ^ 2 * B ^ 4 / 72 * t₁ + 25 * |a₁| * B ^ 5 / 72 * t₁ + t₁ := by
    dsimp [C_p]; ring
  linarith only [h1, h2, h3, h4, h5, h6, hC_split, ht₁0]

/-- **Erratum witness (`main.tex:736`)**: literal Lemma `lem:RelaxedXUpper` writes
$\hat{X}_{i, j} \hat{s}_i \ge U(i, j) \hat{X}_{i - 1, j + 1} + \hat{X}_{i - 1, j - 1}$, which
reverses the shift indices relative to `\eqref{eq:Dyckrecurelaxed}` and keeps the $k = 2$
step offset. For $k = 3$ and $j = 0$, this literal inequality fails for all sufficiently large
$i$ whenever $\eta \ge 0$ (in particular for any $\eta > 25 / 288$). -/
theorem not_lem_RelaxedXUpper_literal {η : ℝ} (hη : 0 ≤ η) :
    ¬ ∃ i₀ : ℕ, ∀ {i j : ℕ}, i₀ ≤ i → (j : ℝ) < (i : ℝ) ^ (1 - (1 / 2 : ℝ)) →
      hatX 3 η i j * hatS 3 i ≥
        dyckWeightU 3 i j * hatX 3 η (i - 1) ((j : ℤ) + 1) +
          hatX 3 η (i - 1) ((j : ℤ) - 1) := by
  rintro ⟨i₀, hlit⟩
  let B := airyScaleB 3
  let a₁ := airyLargestRoot
  have hB_pos : 0 < B := airyScaleB_pos (by omega)
  have ha1_neg : a₁ < 0 := airyLargestRoot_neg
  have hd_pos : 0 < deriv Real.airyAi a₁ := deriv_airyAi_airyLargestRoot_pos
  obtain ⟨C_t, hC_t_pos, hTay2⟩ := abs_airyAi_add_sub_mul_deriv_le
  let C_p : ℝ :=
    |a₁| * B ^ 2 / 6 + 5 / 12 + 5 / 6 + a₁ ^ 2 * B ^ 4 / 72 + 25 * |a₁| * B ^ 5 / 72 + 1
  have hC_p_pos : 0 < C_p := by dsimp [C_p]; positivity
  let c₀ : ℝ := B * deriv Real.airyAi a₁
  let C_hi : ℝ := 12 * B * deriv Real.airyAi a₁ + 15 * B ^ 2 * C_t
  let C_lo : ℝ := 32 * B ^ 2 * C_t + 8 * B * deriv Real.airyAi a₁ * C_p + 1
  have hc₀_pos : 0 < c₀ := mul_pos hB_pos hd_pos
  have hC_sum_pos : 0 < C_hi + C_lo := by dsimp [C_hi, C_lo]; positivity
  let c_thr : ℝ :=
    min (1 / (4 * B + 1)) (min (1 / (2 * C_p + 1)) (c₀ / (2 * (C_hi + C_lo))))
  have hc_thr_pos : 0 < c_thr := by
    dsimp [c_thr]
    exact lt_min (by positivity)
      (lt_min (by positivity) (div_pos hc₀_pos (by positivity)))
  obtain ⟨i₁, hi₁, hi₁_spec⟩ := rpow_neg_one_third_half_le_of_ge hc_thr_pos
  let i : ℕ := max i₀ (max i₁ 8)
  have hi_i0 : i₀ ≤ i := le_max_left _ _
  have hi_i1 : i₁ ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hi8 : 8 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  have hi2 : 2 ≤ i := by omega
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
  let t₁ : ℝ := ((i - 1 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
  obtain ⟨ht0, ht1, ht1_sub_nn, ht1_diff, _, _⟩ := rpow_sub_one_neg_one_third_bounds hi2
  change 0 < t at ht0
  change t < 1 at ht1
  change 0 ≤ t₁ - t at ht1_sub_nn
  change t₁ - t ≤ 2 * t ^ 4 at ht1_diff
  obtain ⟨ht_le_thr, _⟩ := hi₁_spec hi_i1
  change t ≤ c_thr at ht_le_thr
  have h4Bt : 4 * B * t ≤ 1 := by
    have h := ht_le_thr.trans (min_le_left _ _)
    calc 4 * B * t ≤ 4 * B * (1 / (4 * B + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4 * B / (4 * B + 1) := mul_one_div _ _
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only)
  have h2Cpt : 2 * C_p * t ≤ 1 := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc 2 * C_p * t ≤ 2 * C_p * (1 / (2 * C_p + 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * C_p / (2 * C_p + 1) := mul_one_div _ _
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only)
  have ht_gap : (C_hi + C_lo) * t < c₀ := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hle : (C_hi + C_lo) * t ≤ c₀ / 2 := by
      calc (C_hi + C_lo) * t ≤ (C_hi + C_lo) * (c₀ / (2 * (C_hi + C_lo))) :=
            mul_le_mul_of_nonneg_left h hC_sum_pos.le
        _ = c₀ / 2 := by field_simp [hC_sum_pos.ne']
    linarith only [hle, hc₀_pos]
  have hj_lt : ((0 : ℕ) : ℝ) < (i : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    rw [Nat.cast_zero]; exact Real.rpow_pos_of_pos hi_pos _
  have hlit_0 := hlit hi_i0 hj_lt
  have ht1_le_2t : t₁ ≤ 2 * t := by
    have ht3_eq : t ^ 3 = (i : ℝ)⁻¹ := (rpow_neg_one_third_powers hi2).2.2.2.1
    have ht4_le : 2 * t ^ 4 ≤ t := by
      have h2t3 : 2 * t ^ 3 ≤ 1 := by
        rw [ht3_eq, ← div_eq_mul_inv, div_le_one hi_pos]; exact_mod_cast hi2
      calc 2 * t ^ 4 = (2 * t ^ 3) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2t3 ht0.le
        _ = t := one_mul t
    linarith only [ht1_diff, ht4_le]
  have ht1_nn : 0 ≤ t₁ := by linarith only [ht1_sub_nn, ht0]
  have ht1_lt1 : t₁ < 1 := (rpow_sub_one_neg_one_third_bounds (by omega : 2 ≤ i - 1)).2.1
  have hBt_le1 : B * t ≤ 1 := by
    have hnn : 0 ≤ 3 * B * t := by positivity
    linarith only [h4Bt, hnn]
  have h2Bt1_le1 : 2 * B * t₁ ≤ 1 := by
    calc 2 * B * t₁ ≤ 2 * B * (2 * t) := mul_le_mul_of_nonneg_left ht1_le_2t (by positivity)
      _ = 4 * B * t := by ring
      _ ≤ 1 := h4Bt
  have hX0 : hatX 3 η i 0 ≤ B * t * deriv Real.airyAi a₁ + B ^ 2 * C_t * t ^ 2 := by
    rw [hatX_eq_polyP (k := 3) (by omega) η (by exact_mod_cast (by omega : 0 < i)) 0]
    simp only [Int.cast_natCast, Int.cast_zero]
    have hP0 : polyP 3 η (0 : ℝ) t = 1 := by rw [polyP_def]; norm_num
    rw [hP0, one_mul]
    have harg : a₁ + B * ((0 : ℝ) + 1) * t = a₁ + B * t := by norm_num
    rw [harg]
    have hT := (abs_le.mp (hTay2 (by positivity) hBt_le1)).2
    nlinarith only [hT]
  have hS3 : hatS 3 i ≤ 3 + 12 * t := by
    rw [hatS_def]
    have ha1_t : a₁ / (B * (i : ℝ) ^ (2 / 3 : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg ha1_neg.le (by positivity)
    have h76 : (7 * (3 : ℝ) - 6) / (6 * (i : ℝ)) ≤ 3 * t := by
      have ht3_eq : t ^ 3 = (i : ℝ)⁻¹ := (rpow_neg_one_third_powers hi2).2.2.2.1
      have h1 : (7 * (3 : ℝ) - 6) / (6 * (i : ℝ)) = 5 / 2 * t ^ 3 := by rw [ht3_eq]; ring
      have ht3_le : t ^ 3 ≤ t := by
        calc t ^ 3 = t * t ^ 2 := by ring
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1.le) ht0.le
          _ = t := mul_one _
      linarith only [h1, ht3_le, ht0]
    have h76_2 : (1 : ℝ) / (i : ℝ) ^ (7 / 6 : ℝ) ≤ t := by
      have hle : t ≤ (1 : ℝ) := ht1.le
      have h72 : t ^ (7 / 2 : ℝ) = ((i : ℝ) ^ (7 / 6 : ℝ))⁻¹ :=
        (rpow_neg_one_third_powers hi2).2.2.2.2
      rw [one_div, ← h72]
      calc t ^ (7 / 2 : ℝ) ≤ t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 hle (by norm_num)
        _ = t := Real.rpow_one t
    have hbr : 1 + a₁ / (B * (i : ℝ) ^ (2 / 3 : ℝ)) +
        (7 * (3 : ℝ) - 6) / (6 * (i : ℝ)) + 1 / (i : ℝ) ^ (7 / 6 : ℝ) ≤ 1 + 4 * t := by
      linarith only [ha1_t, h76, h76_2]
    nlinarith only [hbr]
  have hLHS_ub : hatX 3 η i 0 * hatS 3 i ≤ 3 * c₀ * t + C_hi * t ^ 2 := by
    have hX0_nn : 0 ≤ hatX 3 η i 0 := by
      rw [hatX_eq_polyP (k := 3) (by omega) η (by exact_mod_cast (by omega : 0 < i)) 0]
      simp only [Int.cast_natCast, Int.cast_zero]
      have hP0 : polyP 3 η (0 : ℝ) t = 1 := by rw [polyP_def]; norm_num
      rw [hP0, one_mul]
      have harg_pos : (0 : ℝ) < B * ((0 : ℝ) + 1) * t := by positivity
      exact (airyAi_pos_of_gt_airyLargestRoot (lt_add_of_pos_right _ harg_pos)).le
    rcases le_or_gt (hatS 3 i) 0 with hS_np | hS_pos
    · have h0 : hatX 3 η i 0 * hatS 3 i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX0_nn hS_np
      have hpos : 0 ≤ 3 * c₀ * t + C_hi * t ^ 2 := by
        have hc0 : 0 ≤ c₀ := hc₀_pos.le
        have hChi : 0 ≤ C_hi := by dsimp [C_hi]; positivity
        positivity
      exact h0.trans hpos
    · have hmul := mul_le_mul hX0 hS3 hS_pos.le (by positivity)
      have hrem : 12 * B ^ 2 * C_t * t ^ 3 ≤ 12 * B ^ 2 * C_t * t ^ 2 := by
        have h32 : t ^ 3 ≤ t ^ 2 := by nlinarith only [ht0, ht1]
        have hcoeff : 0 ≤ 12 * B ^ 2 * C_t := by positivity
        exact mul_le_mul_of_nonneg_left h32 hcoeff
      have hcsum : (B * t * deriv Real.airyAi a₁ + B ^ 2 * C_t * t ^ 2) * (3 + 12 * t) =
          3 * c₀ * t + (12 * B * deriv Real.airyAi a₁ + 3 * B ^ 2 * C_t) * t ^ 2 +
            12 * B ^ 2 * C_t * t ^ 3 := by
        dsimp [c₀]; ring
      have hC_hi_eq : C_hi = 12 * B * deriv Real.airyAi a₁ + 15 * B ^ 2 * C_t := rfl
      nlinarith only [hmul, hrem, hcsum, hC_hi_eq, sq_nonneg t]
  have hU_ge2 : (2 : ℝ) ≤ dyckWeightU 3 i 0 := by
    rw [dyckWeightU_def]
    simp only [Nat.cast_ofNat, Int.cast_natCast, Int.cast_zero, sub_zero, add_zero]
    rw [le_div_iff₀ (by positivity)]
    linarith only
  have hi1_pos : (0 : ℤ) < ((i - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < i - 1)
  have hP_lo : 1 - 2 * C_p * t ≤ polyP 3 η 1 t₁ := by
    have hp1 := polyP_three_one_ge hη ht1_nn ht1_lt1.le
    change 1 - C_p * t₁ ≤ polyP 3 η 1 t₁ at hp1
    have h2 : C_p * t₁ ≤ 2 * C_p * t := by nlinarith only [hC_p_pos, ht1_le_2t]
    linarith only [hp1, h2]
  have hAi1_lo : 2 * c₀ * t - 16 * B ^ 2 * C_t * t ^ 2 ≤ Real.airyAi (a₁ + 2 * B * t₁) := by
    have hT := (abs_le.mp (hTay2 (by positivity) h2Bt1_le1)).1
    have hmain : 2 * c₀ * t ≤ 2 * B * t₁ * deriv Real.airyAi a₁ := by
      have h1 : t ≤ t₁ := by linarith only [ht1_sub_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * B * deriv Real.airyAi a₁)
      have heq : 2 * c₀ * t = 2 * B * t * deriv Real.airyAi a₁ := by dsimp [c₀]; ring
      linarith only [h2, heq]
    have ht1_sq : t₁ ^ 2 ≤ 4 * t ^ 2 := by nlinarith only [ht1_nn, ht1_le_2t]
    have hrem : (2 * B * t₁) ^ 2 * C_t ≤ 16 * B ^ 2 * C_t * t ^ 2 := by
      calc (2 * B * t₁) ^ 2 * C_t = 4 * B ^ 2 * C_t * t₁ ^ 2 := by ring
        _ ≤ 4 * B ^ 2 * C_t * (4 * t ^ 2) := mul_le_mul_of_nonneg_left ht1_sq (by positivity)
        _ = 16 * B ^ 2 * C_t * t ^ 2 := by ring
    linarith only [hT, hmain, hrem]
  have hAi1_nn : 0 ≤ 2 * c₀ * t - 16 * B ^ 2 * C_t * t ^ 2 := by
    have h16_le : 16 * B ^ 2 * C_t ≤ C_hi + C_lo := by
      have hC_sum : C_hi + C_lo =
          12 * B * deriv Real.airyAi a₁ + 47 * B ^ 2 * C_t +
            8 * B * deriv Real.airyAi a₁ * C_p + 1 := by
        dsimp [C_hi, C_lo]; ring
      have hrem : 0 ≤ 12 * B * deriv Real.airyAi a₁ + 31 * B ^ 2 * C_t +
          8 * B * deriv Real.airyAi a₁ * C_p + 1 := by positivity
      linarith only [hC_sum, hrem]
    have h16t : 16 * B ^ 2 * C_t * t ≤ 2 * c₀ := by nlinarith only [h16_le, ht_gap, ht0, hc₀_pos]
    nlinarith only [h16t, ht0]
  have hP_nn : 0 ≤ 1 - 2 * C_p * t := by linarith only [h2Cpt]
  have hX1_lo : (1 - 2 * C_p * t) * (2 * c₀ * t - 16 * B ^ 2 * C_t * t ^ 2) ≤
      hatX 3 η (i - 1) 1 := by
    rw [show ((i : ℕ) - 1 : ℤ) = (((i - 1 : ℕ) : ℕ) : ℤ) by omega,
      hatX_eq_polyP (k := 3) (by omega) η hi1_pos 1]
    simp only [Int.cast_natCast, Int.cast_one]
    change _ ≤ polyP 3 η 1 t₁ * Real.airyAi (a₁ + B * ((1 : ℝ) + 1) * t₁)
    rw [show B * ((1 : ℝ) + 1) * t₁ = 2 * B * t₁ by ring]
    exact mul_le_mul hP_lo hAi1_lo hAi1_nn (hP_nn.trans hP_lo)
  have hRHS_lo : 4 * c₀ * t - C_lo * t ^ 2 ≤
      dyckWeightU 3 i 0 * hatX 3 η (i - 1) ((0 : ℤ) + 1) +
        hatX 3 η (i - 1) ((0 : ℤ) - 1) := by
    rw [zero_sub, hatX_neg_one, add_zero, zero_add]
    have hprod_ge : 4 * c₀ * t - C_lo * t ^ 2 ≤
        2 * ((1 - 2 * C_p * t) * (2 * c₀ * t - 16 * B ^ 2 * C_t * t ^ 2)) := by
      have heq : 2 * ((1 - 2 * C_p * t) * (2 * c₀ * t - 16 * B ^ 2 * C_t * t ^ 2)) =
          4 * c₀ * t - (32 * B ^ 2 * C_t + 8 * c₀ * C_p) * t ^ 2 +
            64 * B ^ 2 * C_t * C_p * t ^ 3 := by ring
      rw [heq]
      have hcub : 0 ≤ 64 * B ^ 2 * C_t * C_p * t ^ 3 := by positivity
      have hC_lo_eq : C_lo = 32 * B ^ 2 * C_t + 8 * c₀ * C_p + 1 := by dsimp [c₀, C_lo]; ring
      have hsq : (32 * B ^ 2 * C_t + 8 * c₀ * C_p) * t ^ 2 ≤ C_lo * t ^ 2 := by
        rw [hC_lo_eq]; nlinarith only [sq_nonneg t]
      linarith only [hcub, hsq]
    have hmul := mul_le_mul hU_ge2 hX1_lo (mul_nonneg hP_nn hAi1_nn) (by positivity)
    exact hprod_ge.trans hmul
  have hgap_mul : (C_hi + C_lo) * t ^ 2 < c₀ * t := by
    calc (C_hi + C_lo) * t ^ 2 = ((C_hi + C_lo) * t) * t := by ring
      _ < c₀ * t := mul_lt_mul_of_pos_right ht_gap ht0
  have hlit_0' : hatX 3 η i 0 * hatS 3 i ≥
      dyckWeightU 3 i 0 * hatX 3 η (i - 1) ((0 : ℤ) + 1) + hatX 3 η (i - 1) ((0 : ℤ) - 1) :=
    hlit_0
  linarith only [hLHS_ub, hRHS_lo, hgap_mul, hlit_0']

end Papers.arxiv_2404_08415

