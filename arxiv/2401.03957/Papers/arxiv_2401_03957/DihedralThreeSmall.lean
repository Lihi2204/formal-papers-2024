module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import PaperLib.Analysis.PDE.WeylChamber.Comparability
public import Papers.arxiv_2401_03957.DihedralThreeSmallSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Distance Estimates and Boundary Positivity for the $I_2(3)$ Heat Kernel

Establishes uniform M-test convergence and continuity of $P(s, X, Y) = \sum_{m=3}^\infty P_m$,
the global factorization $S(s, X, Y) = (1 - s^2) X Y (X + Y) P(s, X, Y)$, Green-kernel positivity
and quantitative two-sided bounds on the small-argument region $\mathcal{R}$, uniform
comparability of $P$, $S$, and $G$ on $\mathcal{R}$, the repaired boundary formula for
$P_m(s, X, 0)$ (with counterexample at $m = 5$), and strict positivity of $P$ along all boundary
strata of $\mathcal{R}$.

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralThreeSmallMajorant`,
  `Papers.«arxiv-2401.03957».summable_dihedralThreeSmallMajorant`,
  `Papers.«arxiv-2401.03957».abs_dihedralThreeSmallPm_le`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP`,
  `Papers.«arxiv-2401.03957».continuous_dihedralThreeSmallP`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_swap`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallS_eq`.
* `Papers.«arxiv-2401.03957».dihedralThreeSmallS_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeG_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallS_lower`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallS_upper`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeSmallP`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeSmallS`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeG_small`.
* `Papers.«arxiv-2401.03957».dihedralThreeSmallPm_zero_right`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallPm_five_zero_ne`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_zero_zero`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_zero_zero_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_zero_right_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_zero_left_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_one_zero_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_neg_one_zero_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_one_pos`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallP_neg_one_pos`.

## Source correspondence

* `main.tex` (`arXiv:2401.03957v1`), Section 5.1
  (`\label{ssec:first}`, equations `\eqref{AA2}`, `\eqref{AA3}`, `\eqref{lala2}`,
  `\eqref{est3}`, boundary items (1)–(4)) and Section 6 Appendix (D) (lines 1831–1844).

## Formalization notes

* Line 1071 of `main.tex` (`arXiv:2401.03957v1`) prints $1$ instead
  of $X^{m-3}$ in $P_m(s, X, 0)$ for odd $m \ge 3$. Repaired in
  `dihedralThreeSmallPm_zero_right` and refuted at $m = 5, s = 0, X = 1 / 2$ in
  `dihedralThreeSmallPm_five_zero_ne`; consequently $P(s, 0, 0) = 1 / 2 > 0$
  (`dihedralThreeSmallP_zero_zero`), while strict positivity of $P(\pm 1, X, 0)$ for $X > 0$ holds
  via boundary derivative analysis (`dihedralThreeSmallP_one_zero_pos`,
  `dihedralThreeSmallP_neg_one_zero_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2401_03957

open WeylChamber

section MajorantAndContinuity

/-- Polynomial majorant $p_m(r) = 2 (m + 3)^3 r^{2m} / \lfloor (m + 2) / 2 \rfloor!$ for
$P_{m+3}$ on $[-r, r]^3$. -/
noncomputable def dihedralThreeSmallMajorant (m : ℕ) (r : ℝ) : ℝ :=
  2 * ((m + 3 : ℝ) ^ 3) * r ^ (2 * m) / (((m + 2) / 2).factorial : ℝ)

theorem dihedralThreeSmallMajorant_def (m : ℕ) (r : ℝ) : dihedralThreeSmallMajorant m r =
    2 * ((m + 3 : ℝ) ^ 3) * r ^ (2 * m) / (((m + 2) / 2).factorial : ℝ) := rfl

private lemma two_mul_add_four_le (k : ℕ) : (2 * k + 4 : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
  induction k with | zero => norm_num | succ k ih =>
    have h2 : (2 : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    calc (2 * (k + 1 : ℕ) + 4 : ℝ) = (2 * k + 4 : ℝ) + 2 := by push_cast; ring
      _ ≤ 4 * (2 : ℝ) ^ k + 4 * (2 : ℝ) ^ k := add_le_add ih h2
      _ = 4 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- For every $r \in \mathbb{R}$ (in particular $r > 1$), $p_m(r)$ is summable over $m$. -/
theorem summable_dihedralThreeSmallMajorant (r : ℝ) :
    Summable (fun m ↦ dihedralThreeSmallMajorant m r) := by
  suffices h : Summable (fun m ↦ dihedralThreeSmallMajorant m |r|) from
    h.of_norm_bounded fun m ↦ by
      simp only [Real.norm_eq_abs, dihedralThreeSmallMajorant_def, abs_div, abs_mul, abs_pow,
        Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 3)]
      exact le_rfl
  have hsub : ∀ d ≤ 1, Summable (fun k ↦ dihedralThreeSmallMajorant (2 * k + d) |r|) :=
    fun d hd ↦ by
    refine ((Real.summable_pow_div_factorial (8 * |r| ^ 4)).mul_left
      (128 * |r| ^ (2 * d))).of_nonneg_of_le
      (fun k ↦ by simp only [dihedralThreeSmallMajorant_def]; positivity) fun k ↦ ?_
    rw [dihedralThreeSmallMajorant_def]
    have hfac : (k.factorial : ℝ) ≤ (((2 * k + d + 2) / 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h1 : ((2 * k + d : ℕ) + 3 : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
      have := two_mul_add_four_le k; have : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      push_cast at *; linarith
    have h8 : 2 * ((2 * k + d : ℕ) + 3 : ℝ) ^ 3 ≤ 128 * (8 : ℝ) ^ k := by
      calc 2 * ((2 * k + d : ℕ) + 3 : ℝ) ^ 3 ≤ 2 * (4 * (2 : ℝ) ^ k) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) (by norm_num)
        _ = 128 * (8 : ℝ) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul]; ring
    have hnum : 2 * ((2 * k + d : ℕ) + 3 : ℝ) ^ 3 * |r| ^ (2 * (2 * k + d)) ≤
        (128 * |r| ^ (2 * d)) * (8 * |r| ^ 4) ^ k := by
      rw [show 2 * (2 * k + d) = 4 * k + 2 * d by omega, pow_add, pow_mul |r| 4 k, mul_pow]
      calc 2 * ((2 * k + d : ℕ) + 3 : ℝ) ^ 3 * ((|r| ^ 4) ^ k * |r| ^ (2 * d))
          ≤ (128 * (8 : ℝ) ^ k) * ((|r| ^ 4) ^ k * |r| ^ (2 * d)) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = 128 * |r| ^ (2 * d) * (8 ^ k * (|r| ^ 4) ^ k) := by ring
    exact (div_le_div₀ (by positivity) hnum (by positivity) hfac).trans_eq (by ring)
  rw [← Equiv.natSumNatEquivNat.summable_iff]
  exact Summable.sum (fun x ↦ dihedralThreeSmallMajorant (Equiv.natSumNatEquivNat x) |r|)
    ((hsub 0 (by omega)).congr fun k ↦ by simp) (hsub 1 (by omega))

private lemma abs_sum_range_le {N : ℕ} {f : ℕ → ℝ} {B : ℝ} (hf : ∀ i < N, |f i| ≤ B) :
    |∑ i ∈ Finset.range N, f i| ≤ (N : ℝ) * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_range.mp hi)).trans_eq (by simp)

private lemma abs_pow_mul_pow_le {r a b : ℝ} {p q N : ℕ} (hr1 : 1 ≤ r) (ha : |a| ≤ r)
    (hb : |b| ≤ r) (hp : p + q ≤ N) : |a ^ p * b ^ q| ≤ r ^ N := by
  have hr0 : 0 ≤ r := by linarith
  rw [abs_mul, abs_pow, abs_pow]
  calc |a| ^ p * |b| ^ q ≤ r ^ p * r ^ q := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha p)
        (pow_le_pow_left₀ (abs_nonneg _) hb q) (by positivity) (by positivity)
    _ = r ^ (p + q) := (pow_add r p q).symm
    _ ≤ r ^ N := pow_le_pow_right₀ hr1 hp

private lemma abs_dihedralThreeSmallQ_le {r : ℝ} (hr : 1 ≤ r) {m j : ℕ} {s : ℝ} (hs : |s| ≤ r)
    (hj : if Odd (m + 3) then j ≤ m / 2 else j < (m + 3) / 4) :
    |dihedralThreeSmallQ (m + 3) j s| ≤
      ((m + 3 : ℕ) : ℝ) * r ^ (if Odd (m + 3) then m else m - 1) := by
  rw [dihedralThreeSmallQ_def]; split_ifs with hodd
  · obtain ⟨k, hk⟩ := hodd
    refine (abs_sum_range_le fun i hi ↦ ?_).trans
      (by gcongr; exact_mod_cast (by omega : (m + 3 - 1) / 2 - j ≤ m + 3))
    rw [← pow_mul, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg s) hs _).trans (pow_le_pow_right₀ hr (by omega))
  · have hj_lt : j < (m + 3) / 4 := by simpa [hodd] using hj
    rw [Finset.mul_sum]
    refine (abs_sum_range_le fun i hi ↦ ?_).trans
      (by gcongr; exact_mod_cast (by omega : (m + 3) / 2 - 2 * j - 1 ≤ m + 3))
    rw [← pow_mul, ← pow_add, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg s) hs _).trans (pow_le_pow_right₀ hr (by omega))

private lemma abs_dihedralThreeSmallR_le {r : ℝ} (hr : 1 ≤ r) {m j : ℕ} {X Y : ℝ}
    (hX : |X| ≤ r) (hY : |Y| ≤ r) (hj : if Odd (m + 3) then j ≤ m / 2 else j < (m + 3) / 4) :
    |dihedralThreeSmallR (m + 3) j X Y| ≤
      ((m + 3 : ℕ) : ℝ) * r ^ (if Odd (m + 3) then m else m - 1) := by
  rw [dihedralThreeSmallR_def]; split_ifs with hodd
  · have hodd' : Odd (m + 3) := hodd; obtain ⟨k, hk⟩ := hodd
    have hj_le : j ≤ m / 2 := by simpa [hodd'] using hj
    set t := min (2 * j) (m + 3 - 2 - 2 * j)
    have ht : 2 * t ≤ m := by
      have h1 : t ≤ 2 * j := min_le_left _ _; have h2 : t ≤ m + 3 - 2 - 2 * j := min_le_right _ _
      omega
    rw [Finset.mul_sum]
    refine (abs_sum_range_le fun i hi ↦ ?_).trans
      (by gcongr; exact_mod_cast (by omega : m + 3 - 2 - 2 * t ≤ m + 3))
    rw [show (X * Y) ^ t * ((-1 : ℝ) ^ i * X ^ (m + 3 - 3 - 2 * t - i) * Y ^ i) =
        (-1 : ℝ) ^ i * (X ^ (t + (m + 3 - 3 - 2 * t - i)) * Y ^ (t + i)) by
      rw [mul_pow, pow_add, pow_add]; ring]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_pow_mul_pow_le hr hX hY (by omega)
  · have hj_lt : j < (m + 3) / 4 := by simpa [hodd] using hj
    rw [Finset.mul_sum]
    refine (abs_sum_range_le fun i hi ↦ ?_).trans
      (by gcongr; exact_mod_cast (by omega : (m + 3) / 2 - 2 * j - 1 ≤ m + 3))
    rw [show (X * Y) ^ (2 * j) * ((X ^ 2) ^ ((m + 3) / 2 - 2 * j - 2 - i) * (Y ^ 2) ^ i) =
        X ^ (2 * j + 2 * ((m + 3) / 2 - 2 * j - 2 - i)) * Y ^ (2 * j + 2 * i) by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring]
    exact abs_pow_mul_pow_le hr hX hY (by omega)

private lemma abs_sum_QR_div_le {r : ℝ} (hr0 : 0 ≤ r) (m N e : ℕ) (s X Y : ℝ)
    (hQb : ∀ j < N, |dihedralThreeSmallQ (m + 3) j s| ≤ ((m + 3 : ℕ) : ℝ) * r ^ e)
    (hRb : ∀ j < N, |dihedralThreeSmallR (m + 3) j X Y| ≤ ((m + 3 : ℕ) : ℝ) * r ^ e)
    (hfac : ∀ j < N, (((m + 2) / 2).factorial : ℝ) ≤
      ((2 * j + 1).factorial : ℝ) * ((m + 3 - 2 * j - 1).factorial : ℝ)) (hN_le : N ≤ m + 3) :
    |∑ j ∈ Finset.range N, dihedralThreeSmallQ (m + 3) j s * dihedralThreeSmallR (m + 3) j X Y /
        (((2 * j + 1).factorial : ℝ) * ((m + 3 - 2 * j - 1).factorial : ℝ))| ≤
      ((m + 3 : ℕ) : ℝ) ^ 3 * r ^ (2 * e) / (((m + 2) / 2).factorial : ℝ) := by
  calc |∑ j ∈ Finset.range N, dihedralThreeSmallQ (m + 3) j s * dihedralThreeSmallR (m + 3) j X Y /
          (((2 * j + 1).factorial : ℝ) * ((m + 3 - 2 * j - 1).factorial : ℝ))|
      ≤ (N : ℝ) * ((((m + 3 : ℕ) : ℝ) * r ^ e) * (((m + 3 : ℕ) : ℝ) * r ^ e) /
          (((m + 2) / 2).factorial : ℝ)) := by
        refine abs_sum_range_le fun j hj ↦ ?_
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity :
          0 ≤ ((2 * j + 1).factorial : ℝ) * ((m + 3 - 2 * j - 1).factorial : ℝ))]
        exact div_le_div₀ (by positivity)
          (mul_le_mul (hQb j hj) (hRb j hj) (abs_nonneg _) (by positivity))
          (by positivity) (hfac j hj)
    _ ≤ ((m + 3 : ℕ) : ℝ) * ((((m + 3 : ℕ) : ℝ) * r ^ e) * (((m + 3 : ℕ) : ℝ) * r ^ e) /
          (((m + 2) / 2).factorial : ℝ)) := by gcongr
    _ = ((m + 3 : ℕ) : ℝ) ^ 3 * r ^ (2 * e) / (((m + 2) / 2).factorial : ℝ) := by
        rw [← pow_two, mul_pow, ← pow_mul, mul_comm e 2]; ring

/-- Uniform cube bound: on $[-r, r]^3$ for $r > 1$, $|P_{m+3}(s, X, Y)| \le p_m(r)$. -/
theorem abs_dihedralThreeSmallPm_le {r : ℝ} (hr : 1 < r) {m : ℕ} {s X Y : ℝ}
    (hs : |s| ≤ r) (hX : |X| ≤ r) (hY : |Y| ≤ r) :
    |dihedralThreeSmallPm (m + 3) s X Y| ≤ dihedralThreeSmallMajorant m r := by
  have hr0 : 0 ≤ r := by linarith
  have hfac_le : ∀ j, (if Odd (m + 3) then j ≤ m / 2 else j < (m + 3) / 4) →
      (((m + 2) / 2).factorial : ℝ) ≤
        ((2 * j + 1).factorial : ℝ) * ((m + 3 - 2 * j - 1).factorial : ℝ) := fun j hj ↦ by
    have hle : (m + 2) / 2 ≤ max (2 * j + 1) (m + 3 - 2 * j - 1) := by split_ifs at hj <;> omega
    exact_mod_cast match le_max_iff.mp hle with
      | Or.inl h => (Nat.factorial_le h).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
      | Or.inr h => (Nat.factorial_le h).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  rw [dihedralThreeSmallPm_def, dihedralThreeSmallMajorant_def]
  simp only [show ¬ (m + 3 < 3) by omega, ↓reduceIte]
  split_ifs with hodd
  · have hsum := abs_sum_QR_div_le hr0 m ((m + 3 - 3) / 2 + 1) m s X Y
      (fun j hj ↦ by
        have h := abs_dihedralThreeSmallQ_le hr.le (m := m) (j := j) hs
          (by simp only [hodd, ↓reduceIte]; omega)
        simp only [hodd, ↓reduceIte] at h; exact h)
      (fun j hj ↦ by
        have h := abs_dihedralThreeSmallR_le hr.le (m := m) (j := j) hX hY
          (by simp only [hodd, ↓reduceIte]; omega)
        simp only [hodd, ↓reduceIte] at h; exact h)
      (fun j hj ↦ hfac_le j (by simp only [hodd, ↓reduceIte]; omega)) (by omega)
    push_cast at hsum ⊢
    have hpos : 0 ≤ (m + 3 : ℝ) ^ 3 * r ^ (2 * m) / (((m + 2) / 2).factorial : ℝ) := by positivity
    linarith [show 2 * (m + 3 : ℝ) ^ 3 * r ^ (2 * m) / (((m + 2) / 2).factorial : ℝ) =
      2 * ((m + 3 : ℝ) ^ 3 * r ^ (2 * m) / (((m + 2) / 2).factorial : ℝ)) by ring]
  · have hm1 : 1 ≤ m := by obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hodd; omega
    have hsXY : |s * (X - Y)| ≤ 2 * r ^ 2 := by
      have hxy : |X - Y| ≤ 2 * r := (abs_sub X Y).trans (by linarith)
      rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (X - Y)]
    have hsum := abs_sum_QR_div_le hr0 m ((m + 3) / 4) (m - 1) s X Y
      (fun j hj ↦ by
        have h := abs_dihedralThreeSmallQ_le hr.le (m := m) (j := j) hs
          (by simp only [hodd, ↓reduceIte]; exact hj)
        simp only [hodd, ↓reduceIte] at h; exact h)
      (fun j hj ↦ by
        have h := abs_dihedralThreeSmallR_le hr.le (m := m) (j := j) hX hY
          (by simp only [hodd, ↓reduceIte]; exact hj)
        simp only [hodd, ↓reduceIte] at h; exact h)
      (fun j hj ↦ hfac_le j (by simp only [hodd, ↓reduceIte]; exact hj))
      (by omega)
    push_cast at hsum ⊢; rw [abs_mul]
    calc |s * (X - Y)| * |∑ j ∈ Finset.range ((m + 3) / 4),
            dihedralThreeSmallQ (m + 3) j s * dihedralThreeSmallR (m + 3) j X Y /
              (((2 * j + 1).factorial : ℝ) * ((m + 3 - 2 * j - 1).factorial : ℝ))|
        ≤ (2 * r ^ 2) * ((m + 3 : ℝ) ^ 3 * r ^ (2 * (m - 1)) / (((m + 2) / 2).factorial : ℝ)) :=
          mul_le_mul hsXY hsum (abs_nonneg _) (by positivity)
      _ = 2 * (m + 3 : ℝ) ^ 3 * r ^ (2 * m) / (((m + 2) / 2).factorial : ℝ) := by
          have hrpow : r ^ 2 * r ^ (2 * (m - 1)) = r ^ (2 * m) := by
            rw [← pow_add, show 2 + 2 * (m - 1) = 2 * m by omega]
          linear_combination (2 * (m + 3 : ℝ) ^ 3 / (((m + 2) / 2).factorial : ℝ)) * hrpow

/-- Infinite series $P(s, X, Y) = \sum_{m=3}^\infty P_m(s, X, Y)$ on $\mathbb{R}^3$. -/
noncomputable def dihedralThreeSmallP (s X Y : ℝ) : ℝ :=
  ∑' k : ℕ, dihedralThreeSmallPm (k + 3) s X Y

theorem dihedralThreeSmallP_def (s X Y : ℝ) :
    dihedralThreeSmallP s X Y = ∑' k : ℕ, dihedralThreeSmallPm (k + 3) s X Y := rfl

/-- Pointwise summability of $\sum_{k=0}^\infty P_{k+3}(s, X, Y)$ on all of $\mathbb{R}^3$. -/
theorem summable_dihedralThreeSmallPm (s X Y : ℝ) :
    Summable (fun k ↦ dihedralThreeSmallPm (k + 3) s X Y) := by
  set r : ℝ := max (max |s| |X|) |Y| + 2
  have hr : 1 < r := by linarith [abs_nonneg Y, le_max_right (max |s| |X|) |Y|]
  refine (summable_dihedralThreeSmallMajorant r).of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_dihedralThreeSmallPm_le hr
    (by linarith [le_max_left |s| |X|, le_max_left (max |s| |X|) |Y|])
    (by linarith [le_max_right |s| |X|, le_max_left (max |s| |X|) |Y|])
    (by linarith [le_max_right (max |s| |X|) |Y|])

private lemma continuous_dihedralThreeSmallPm (m : ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ dihedralThreeSmallPm m p.1 p.2.1 p.2.2) := by
  by_cases hm : m < 3
  · simp only [dihedralThreeSmallPm_def, hm, ↓reduceIte]; exact continuous_const
  · by_cases hodd : Odd m
    · simp only [dihedralThreeSmallPm_def, hm, hodd, ↓reduceIte]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      simp only [dihedralThreeSmallQ_def, dihedralThreeSmallR_def, hodd, ↓reduceIte]; fun_prop
    · simp only [dihedralThreeSmallPm_def, hm, hodd, ↓reduceIte]
      refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun j _ ↦ ?_)
      simp only [dihedralThreeSmallQ_def, dihedralThreeSmallR_def, hodd, ↓reduceIte]; fun_prop

/-- The series sum $P(s, X, Y)$ is continuous on all of $\mathbb{R}^3$. -/
theorem continuous_dihedralThreeSmallP :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ dihedralThreeSmallP p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  set r : ℝ := max (max |p₀.1| |p₀.2.1|) |p₀.2.2| + 2
  have hr : 1 < r := by linarith [abs_nonneg p₀.2.2, le_max_right (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
  let U : Set (ℝ × ℝ × ℝ) := Set.Ioo (-r) r ×ˢ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r)
  have hp₀U : p₀ ∈ U := by
    refine ⟨abs_lt.mp ?_, abs_lt.mp ?_, abs_lt.mp ?_⟩
    · linarith [le_max_left |p₀.1| |p₀.2.1|, le_max_left (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
    · linarith [le_max_right |p₀.1| |p₀.2.1|, le_max_left (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
    · linarith [le_max_right (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dihedralThreeSmallP p.1 p.2.1 p.2.2) U := by
    simp_rw [dihedralThreeSmallP_def]
    exact continuousOn_tsum (fun k ↦ (continuous_dihedralThreeSmallPm (k + 3)).continuousOn)
      (summable_dihedralThreeSmallMajorant r) fun k p ⟨hp1, hp2, hp3⟩ ↦ by
        rw [Real.norm_eq_abs]; exact abs_dihedralThreeSmallPm_le hr
          (abs_lt.mpr hp1).le (abs_lt.mpr hp2).le (abs_lt.mpr hp3).le
  exact hcontOn.continuousAt ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hp₀U)

private lemma continuous_dihedralThreeSmallP_s (X Y : ℝ) :
    Continuous (fun s ↦ dihedralThreeSmallP s X Y) := by
  have hg : Continuous (fun s : ℝ ↦ (s, X, Y)) := by fun_prop
  simpa only [Function.comp_def] using continuous_dihedralThreeSmallP.comp hg

private lemma continuous_dihedralThreeSmallP_Y (s X : ℝ) :
    Continuous (fun Y ↦ dihedralThreeSmallP s X Y) := by
  have hg : Continuous (fun Y : ℝ ↦ (s, X, Y)) := by fun_prop
  simpa only [Function.comp_def] using continuous_dihedralThreeSmallP.comp hg

/-- Symmetry $P(s, Y, X) = P(-s, X, Y)$. -/
theorem dihedralThreeSmallP_swap (s X Y : ℝ) :
    dihedralThreeSmallP s Y X = dihedralThreeSmallP (-s) X Y := by
  rw [dihedralThreeSmallP_def, dihedralThreeSmallP_def]
  congr 1; funext k; exact dihedralThreeSmallPm_swap (k + 3) s X Y

/-- Global factorization on $\mathbb{R}^3$: for all $(s, X, Y) \in \mathbb{R}^3$,
$S(s, X, Y) = (1 - s^2) X Y (X + Y) P(s, X, Y)$. -/
theorem dihedralThreeSmallS_eq (s X Y : ℝ) :
    dihedralThreeSmallS s X Y = (1 - s ^ 2) * X * Y * (X + Y) * dihedralThreeSmallP s X Y := by
  have hS : HasSum (fun k ↦ dihedralThreeSmallSm (k + 3) s X Y) (dihedralThreeSmallS s X Y) := by
    simpa [Finset.sum_range_succ] using
      (hasSum_nat_add_iff' 3).mpr (hasSum_dihedralThreeSmallSm s X Y)
  have hP : HasSum (fun k ↦ (1 - s ^ 2) * X * Y * (X + Y) * dihedralThreeSmallPm (k + 3) s X Y)
      ((1 - s ^ 2) * X * Y * (X + Y) * dihedralThreeSmallP s X Y) := by
    rw [dihedralThreeSmallP_def]; exact (summable_dihedralThreeSmallPm s X Y).hasSum.mul_left _
  rw [show (fun k ↦ dihedralThreeSmallSm (k + 3) s X Y) =
      fun k ↦ (1 - s ^ 2) * X * Y * (X + Y) * dihedralThreeSmallPm (k + 3) s X Y from
    funext fun k ↦ dihedralThreeSmallSm_eq (by omega) s X Y] at hS
  exact hS.unique hP

end MajorantAndContinuity

/-! ### Green-kernel positivity, quantitative bounds, boundary strata, and comparability -/

section PositivityAndBounds

private lemma green_kernel_eq {f f' h : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hf' : ∀ u, HasDerivAt f' (-h u) u)
    (hc : Continuous h) (hf_neg : f (-1) = 0) (hf_pos : f 1 = 0) (s : ℝ) :
    f s = ((1 - s) / 2) * (∫ u in (-1 : ℝ)..s, (1 + u) * h u) +
      ((1 + s) / 2) * (∫ u in s..(1 : ℝ), (1 - u) * h u) := by
  let I1 : ℝ → ℝ := fun u ↦ ∫ t in (-1 : ℝ)..u, (1 + t) * h t
  let I2 : ℝ → ℝ := fun u ↦ ∫ t in u..(1 : ℝ), (1 - t) * h t
  let K : ℝ → ℝ := fun u ↦ ((1 - u) / 2) * I1 u + ((1 + u) / 2) * I2 u
  have hc1 : Continuous (fun t : ℝ ↦ (1 + t) * h t) := (continuous_const.add continuous_id).mul hc
  have hc2 : Continuous (fun t : ℝ ↦ (1 - t) * h t) := (continuous_const.sub continuous_id).mul hc
  have hI1 : ∀ u, HasDerivAt I1 ((1 + u) * h u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable (-1) u)
      (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
  have hI2 : ∀ u, HasDerivAt I2 (-((1 - u) * h u)) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_left (hc2.intervalIntegrable u 1)
      (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  have hK : ∀ u, HasDerivAt K ((I2 u - I1 u) / 2) u := fun u ↦
    (((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).div_const 2).fun_mul
      (hI1 u)).fun_add ((((hasDerivAt_const u (1 : ℝ)).fun_add
      (hasDerivAt_id' u)).div_const 2).fun_mul (hI2 u))).congr_deriv (by ring)
  let d : ℝ → ℝ := fun u ↦ K u - f u; let d' : ℝ → ℝ := fun u ↦ (I2 u - I1 u) / 2 - f' u
  have hd' : ∀ u, HasDerivAt d' 0 u := fun u ↦
    ((((hI2 u).fun_sub (hI1 u)).div_const 2).fun_sub (hf' u)).congr_deriv (by ring)
  have hd'_const : ∀ u, d' u = d' 0 := fun u ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hd' x).differentiableAt) (fun x ↦ (hd' x).deriv) u 0
  set c : ℝ := d' 0
  have hd_aff : ∀ u, HasDerivAt (fun x ↦ d x - c * x) 0 u := fun u ↦ by
    have hcx : HasDerivAt (fun x ↦ c * x) c u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul c
    exact (((hK u).fun_sub (hf u)).fun_sub hcx).congr_deriv
      (by change d' u - c = 0; rw [hd'_const u, sub_self])
  have hd_const : ∀ u, d u - c * u = d (-1) - c * (-1) := fun u ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hd_aff x).differentiableAt)
      (fun x ↦ (hd_aff x).deriv) u (-1)
  have hd_neg : d (-1) = 0 := by simp [d, K, I1, hf_neg]
  have hd_pos : d 1 = 0 := by simp [d, K, I2, hf_pos]
  have hc_zero : c = 0 := by have h1 := hd_const 1; rw [hd_pos, hd_neg] at h1; linarith
  have hs_eq := hd_const s; rw [hc_zero, zero_mul, sub_zero, hd_neg, zero_mul, sub_zero] at hs_eq
  dsimp only [d, K, I1, I2] at hs_eq; linarith

private lemma green_kernel_one (s : ℝ) : ((1 - s) / 2) * (∫ u in (-1 : ℝ)..s, (1 + u) * 1) +
      ((1 + s) / 2) * (∫ u in s..(1 : ℝ), (1 - u) * 1) = (1 - s ^ 2) / 2 :=
  (green_kernel_eq (f := fun u ↦ (1 - u ^ 2) / 2) (f' := fun u ↦ -u) (h := fun _ ↦ 1)
    (fun u ↦ ((((hasDerivAt_const u (1 : ℝ)).fun_sub
      (hasDerivAt_pow 2 u)).div_const 2)).congr_deriv (by ring))
    (fun u ↦ hasDerivAt_neg u) continuous_const (by norm_num) (by norm_num) s).symm

private lemma hasDerivAt_dihedralThreeSmallS_s (s X Y : ℝ) :
    HasDerivAt (fun u ↦ dihedralThreeSmallS u X Y)
      (-X * Real.exp (s * X) * Real.sinh Y + Y * Real.exp (-s * Y) * Real.sinh X) s := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (t * X) * Real.sinh Y)
      (X * Real.exp (s * X) * Real.sinh Y) s :=
    (((hasDerivAt_id' s).mul_const X).exp.fun_mul (hasDerivAt_const s (Real.sinh Y))).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun t ↦ Real.exp (-t * Y) * Real.sinh X)
      (-Y * Real.exp (-s * Y) * Real.sinh X) s :=
    ((((hasDerivAt_neg s).mul_const Y).exp).fun_mul (hasDerivAt_const s (Real.sinh X))).congr_deriv
      (by ring)
  simp only [dihedralThreeSmallS_def]
  exact ((hasDerivAt_const s (Real.sinh (X + Y))).fun_sub (h1.fun_add h2)).congr_deriv (by ring)

private lemma dihedralThreeSmallS_green_eq (s X Y : ℝ) : dihedralThreeSmallS s X Y =
    ((1 - s) / 2) * (∫ u in (-1 : ℝ)..s, (1 + u) *
      (X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X)) +
    ((1 + s) / 2) * (∫ u in s..(1 : ℝ), (1 - u) *
      (X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X)) := by
  let f' : ℝ → ℝ :=
    fun u ↦ -X * Real.exp (u * X) * Real.sinh Y + Y * Real.exp (-u * Y) * Real.sinh X
  let h : ℝ → ℝ :=
    fun u ↦ X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X
  have hf' : ∀ u, HasDerivAt f' (-h u) u := fun u ↦
    ((((hasDerivAt_const u (-X)).fun_mul ((hasDerivAt_id' u).mul_const X).exp).fun_mul
      (hasDerivAt_const u (Real.sinh Y))).fun_add (((hasDerivAt_const u Y).fun_mul
      ((hasDerivAt_neg u).mul_const Y).exp).fun_mul
      (hasDerivAt_const u (Real.sinh X)))).congr_deriv (by dsimp only [h]; ring)
  exact green_kernel_eq (fun u ↦ hasDerivAt_dihedralThreeSmallS_s u X Y) hf'
    (by dsimp only [h]; fun_prop) (dihedralThreeSmallS_neg_one X Y) (dihedralThreeSmallS_one X Y) s

private lemma green_kernel_pos_of_pos (f : ℝ → ℝ) {h : ℝ → ℝ} {s : ℝ} (hs : |s| < 1)
    (hc : Continuous h) (hpos : ∀ u, 0 < h u)
    (hgreen : f s = ((1 - s) / 2) * (∫ u in (-1 : ℝ)..s, (1 + u) * h u) +
      ((1 + s) / 2) * (∫ u in s..(1 : ℝ), (1 - u) * h u)) : 0 < f s := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have hI1 : 0 < ∫ u in (-1 : ℝ)..s, (1 + u) * h u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_const.add continuous_id).mul hc).intervalIntegrable _ _)
      (fun u hu ↦ mul_pos (by linarith [hu.1]) (hpos u)) hs_lo
  have hI2 : 0 < ∫ u in s..(1 : ℝ), (1 - u) * h u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_const.sub continuous_id).mul hc).intervalIntegrable _ _)
      (fun u hu ↦ mul_pos (by linarith [hu.2]) (hpos u)) hs_hi
  rw [hgreen]; exact add_pos (mul_pos (by linarith) hI1) (mul_pos (by linarith) hI2)

/-- Strict positivity of $S(s, X, Y)$ on the truncated layer $\mathcal{L}_{\mathrm{tr}}$. -/
theorem dihedralThreeSmallS_pos {s X Y : ℝ} (hs : |s| < 1) (hX : 0 < X) (hY : 0 < Y) :
    0 < dihedralThreeSmallS s X Y :=
  green_kernel_pos_of_pos (fun u ↦ dihedralThreeSmallS u X Y) hs (by fun_prop)
    (fun u ↦ by have := Real.sinh_pos_iff.mpr hX; have := Real.sinh_pos_iff.mpr hY; positivity)
    (dihedralThreeSmallS_green_eq s X Y)

/-- Strict positivity of $G(s, X, Y)$ on the truncated layer $\mathcal{L}_{\mathrm{tr}}$. -/
theorem dihedralThreeG_pos {s X Y : ℝ} (hs : |s| < 1) (hX : 0 < X) (hY : 0 < Y) :
    0 < dihedralThreeG s X Y := by
  rw [dihedralThreeG_eq_div (by linarith)]
  exact div_pos (dihedralThreeSmallS_pos hs hX hY) (Real.sinh_pos_iff.mpr (by linarith))

/-- Strict positivity of $P(s, X, Y)$ on the truncated layer $\mathcal{L}_{\mathrm{tr}}$. -/
theorem dihedralThreeSmallP_pos {s X Y : ℝ} (hs : |s| < 1) (hX : 0 < X) (hY : 0 < Y) :
    0 < dihedralThreeSmallP s X Y := by
  have hS := dihedralThreeSmallS_pos hs hX hY; rw [dihedralThreeSmallS_eq] at hS
  have hs1 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.mp hs]
  exact pos_of_mul_pos_right hS (by positivity)

private lemma intervalIntegral_ker_bounds (w : ℝ → ℝ) {h : ℝ → ℝ} {a b A B : ℝ} (hab : a ≤ b)
    (hw : Continuous w) (hh : Continuous h) (hw_nn : ∀ u ∈ Set.Icc a b, 0 ≤ w u)
    (hAB : ∀ u ∈ Set.Icc a b, A ≤ h u ∧ h u ≤ B) :
    A * (∫ u in a..b, w u * 1) ≤ ∫ u in a..b, w u * h u ∧
      ∫ u in a..b, w u * h u ≤ B * (∫ u in a..b, w u * 1) := by
  refine ⟨?_, ?_⟩ <;> rw [← intervalIntegral.integral_const_mul] <;>
    refine intervalIntegral.integral_mono_on hab ?_ ?_ fun u hu ↦ ?_
  · exact (continuous_const.mul (hw.mul continuous_const)).intervalIntegrable _ _
  · exact (hw.mul hh).intervalIntegrable _ _
  · rw [mul_one, mul_comm A]; exact mul_le_mul_of_nonneg_left (hAB u hu).1 (hw_nn u hu)
  · exact (hw.mul hh).intervalIntegrable _ _
  · exact (continuous_const.mul (hw.mul continuous_const)).intervalIntegrable _ _
  · rw [mul_one, mul_comm B]; exact mul_le_mul_of_nonneg_left (hAB u hu).2 (hw_nn u hu)

private lemma dihedralThreeSmallS_bounds_of_ker {s X Y A B : ℝ} (hs : |s| < 1)
    (hker : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      A ≤ X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X ∧
      X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X ≤ B) :
    A * ((1 - s ^ 2) / 2) ≤ dihedralThreeSmallS s X Y ∧
      dihedralThreeSmallS s X Y ≤ B * ((1 - s ^ 2) / 2) := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  let h : ℝ → ℝ := fun u ↦
    X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X
  have hc : Continuous h := by dsimp only [h]; fun_prop
  have hb1 := intervalIntegral_ker_bounds (fun u ↦ 1 + u) hs_lo.le
    (continuous_const.add continuous_id) hc (fun u hu ↦ by linarith [hu.1])
    fun u hu ↦ hker u ⟨hu.1, hu.2.trans hs_hi.le⟩
  have hb2 := intervalIntegral_ker_bounds (fun u ↦ 1 - u) hs_hi.le
    (continuous_const.sub continuous_id) hc (fun u hu ↦ by linarith [hu.2])
    fun u hu ↦ hker u ⟨hs_lo.le.trans hu.1, hu.2⟩
  have hker1 := green_kernel_one s; have hc1 : 0 ≤ (1 - s) / 2 := by linarith
  have hc2 : 0 ≤ (1 + s) / 2 := by linarith
  rw [dihedralThreeSmallS_green_eq]; dsimp only [h] at hb1 hb2; refine ⟨?_, ?_⟩
  · calc A * ((1 - s ^ 2) / 2) = (1 - s) / 2 * (A * ∫ u in (-1 : ℝ)..s, (1 + u) * 1) +
            (1 + s) / 2 * (A * ∫ u in s..(1 : ℝ), (1 - u) * 1) := by rw [← hker1]; ring
      _ ≤ _ :=
          add_le_add (mul_le_mul_of_nonneg_left hb1.1 hc1) (mul_le_mul_of_nonneg_left hb2.1 hc2)
  · calc _ ≤ (1 - s) / 2 * (B * ∫ u in (-1 : ℝ)..s, (1 + u) * 1) +
            (1 + s) / 2 * (B * ∫ u in s..(1 : ℝ), (1 - u) * 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1.2 hc1) (mul_le_mul_of_nonneg_left hb2.2 hc2)
      _ = B * ((1 - s ^ 2) / 2) := by rw [← hker1]; ring

private lemma dihedralThreeSmallS_ker_bounds {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hXY : X + Y ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : Real.exp (-1) * X * Y * (X + Y) ≤
      X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X ∧
      X ^ 2 * Real.exp (u * X) * Real.sinh Y + Y ^ 2 * Real.exp (-u * Y) * Real.sinh X ≤
        Real.exp 1 * Real.sinh 1 * X * Y * (X + Y) := by
  have hX1 : X ≤ 1 := by linarith
  have hY1 : Y ≤ 1 := by linarith
  have heX1 : Real.exp (-1) ≤ Real.exp (u * X) := Real.exp_le_exp.mpr (by nlinarith [hu.1])
  have heX2 : Real.exp (u * X) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith [hu.2])
  have heY1 : Real.exp (-1) ≤ Real.exp (-u * Y) := Real.exp_le_exp.mpr (by nlinarith [hu.2])
  have heY2 : Real.exp (-u * Y) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith [hu.1])
  have hsX : Real.sinh X ≤ Real.sinh 1 * X := by
    simpa [div_le_iff₀ hX] using strictMonoOn_sinh_div_self.monotoneOn hX
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hX1
  have hsY : Real.sinh Y ≤ Real.sinh 1 * Y := by
    simpa [div_le_iff₀ hY] using strictMonoOn_sinh_div_self.monotoneOn hY
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hY1
  have hlX : X ≤ Real.sinh X := Real.self_le_sinh_iff.mpr hX.le
  have hlY : Y ≤ Real.sinh Y := Real.self_le_sinh_iff.mpr hY.le
  refine ⟨?_, ?_⟩
  · have t1 : X ^ 2 * Real.exp (-1) * Y ≤ X ^ 2 * Real.exp (u * X) * Real.sinh Y := by gcongr
    have t2 : Y ^ 2 * Real.exp (-1) * X ≤ Y ^ 2 * Real.exp (-u * Y) * Real.sinh X := by gcongr
    linarith
  · have t1 : X ^ 2 * Real.exp (u * X) * Real.sinh Y ≤ X ^ 2 * Real.exp 1 * (Real.sinh 1 * Y) := by
      gcongr
    have t2 : Y ^ 2 * Real.exp (-u * Y) * Real.sinh X ≤ Y ^ 2 * Real.exp 1 * (Real.sinh 1 * X) := by
      gcongr
    linarith

/-- Quantitative lower bound on $S(s, X, Y)$:
$S(s, X, Y) \ge \frac{1}{2e} (1 - s^2) X Y (X + Y)$. -/
theorem dihedralThreeSmallS_lower {s X Y : ℝ} (hs : |s| < 1) (hX : 0 < X) (hY : 0 < Y)
    (hXY : X + Y ≤ 1) :
    (2 * Real.exp 1)⁻¹ * ((1 - s ^ 2) * X * Y * (X + Y)) ≤ dihedralThreeSmallS s X Y := by
  have hb := (dihedralThreeSmallS_bounds_of_ker hs fun _ hu ↦
    dihedralThreeSmallS_ker_bounds hX hY hXY hu).1
  linarith [show (2 * Real.exp 1)⁻¹ * ((1 - s ^ 2) * X * Y * (X + Y)) =
    Real.exp (-1) * X * Y * (X + Y) * ((1 - s ^ 2) / 2) by rw [Real.exp_neg]; ring]

/-- Quantitative upper bound on $S(s, X, Y)$:
$S(s, X, Y) \le \frac{e \sinh 1}{2} (1 - s^2) X Y (X + Y)$. -/
theorem dihedralThreeSmallS_upper {s X Y : ℝ} (hs : |s| < 1) (hX : 0 < X) (hY : 0 < Y)
    (hXY : X + Y ≤ 1) : dihedralThreeSmallS s X Y ≤
      (Real.exp 1 * Real.sinh 1 / 2) * ((1 - s ^ 2) * X * Y * (X + Y)) :=
  (dihedralThreeSmallS_bounds_of_ker hs fun _ hu ↦
    dihedralThreeSmallS_ker_bounds hX hY hXY hu).2.trans_eq (by ring)

/-- Uniform comparability $P(s, X, Y) \simeq 1$ on the small-argument region $\mathcal{R}$. -/
theorem isUniformlyComparableOn_dihedralThreeSmallP :
    IsUniformlyComparableOn dihedralThreeSmallRegion
      (fun p ↦ dihedralThreeSmallP p.1 p.2.1 p.2.2) (fun _ ↦ 1) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨(2 * Real.exp 1)⁻¹, Real.exp 1 * Real.sinh 1 / 2, by positivity,
    mul_pos (mul_pos (Real.exp_pos 1) (Real.sinh_pos_iff.mpr zero_lt_one)) (by norm_num), ?_⟩
  rintro ⟨s, X, Y⟩ hmem; rw [mem_dihedralThreeSmallRegion_iff] at hmem; dsimp only at hmem
  obtain ⟨hs, hX, hY, hXY⟩ := hmem
  have hlo := dihedralThreeSmallS_lower hs hX hY hXY.le
  have hhi := dihedralThreeSmallS_upper hs hX hY hXY.le; rw [dihedralThreeSmallS_eq] at hlo hhi
  have hs1 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.mp hs]
  have hden : 0 < (1 - s ^ 2) * X * Y * (X + Y) := by positivity
  refine ⟨zero_lt_one, ?_, ?_⟩ <;> rw [mul_one] <;> exact le_of_mul_le_mul_left (by nlinarith) hden

/-- Uniform comparability $S(s, X, Y) \simeq (1 - s^2) X Y (X + Y)$ on $\mathcal{R}$. -/
theorem isUniformlyComparableOn_dihedralThreeSmallS :
    IsUniformlyComparableOn dihedralThreeSmallRegion
      (fun p ↦ dihedralThreeSmallS p.1 p.2.1 p.2.2)
      (fun p ↦ (1 - p.1 ^ 2) * p.2.1 * p.2.2 * (p.2.1 + p.2.2)) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨(2 * Real.exp 1)⁻¹, Real.exp 1 * Real.sinh 1 / 2, by positivity,
    mul_pos (mul_pos (Real.exp_pos 1) (Real.sinh_pos_iff.mpr zero_lt_one)) (by norm_num), ?_⟩
  rintro ⟨s, X, Y⟩ hmem; rw [mem_dihedralThreeSmallRegion_iff] at hmem; dsimp only at hmem
  obtain ⟨hs, hX, hY, hXY⟩ := hmem; have hs1 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.mp hs]
  exact ⟨by positivity, dihedralThreeSmallS_lower hs hX hY hXY.le,
    dihedralThreeSmallS_upper hs hX hY hXY.le⟩

private lemma isUniformlyComparableOn_self_div_add_one {α : Type*} {S : Set α} {f : α → ℝ}
    (hf : ∀ x ∈ S, 0 < f x ∧ f x < 2) : IsUniformlyComparableOn S f (fun x ↦ f x / (f x + 1)) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨1, 3, zero_lt_one, by norm_num, fun x hx ↦ ?_⟩
  obtain ⟨h0, h2⟩ := hf x hx; have hd : 0 < f x + 1 := by linarith
  refine ⟨div_pos h0 hd, ?_, ?_⟩
  · rw [one_mul, div_le_iff₀ hd]; nlinarith
  · rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith

/-- Small-argument uniform comparability restricted to $\mathcal{R}$:
$G(s, X, Y) \simeq \frac{(1 - s) X}{(1 - s) X + 1} \frac{(1 + s) Y}{(1 + s) Y + 1}$ on
$\mathcal{R}$. -/
theorem isUniformlyComparableOn_dihedralThreeG_small :
    IsUniformlyComparableOn dihedralThreeSmallRegion (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ ((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) := by
  have hsinh : IsUniformlyComparableOn dihedralThreeSmallRegion
      (fun p ↦ Real.sinh (p.2.1 + p.2.2)) (fun p ↦ p.2.1 + p.2.2) := by
    rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨1, Real.sinh 1, zero_lt_one, Real.sinh_pos_iff.mpr zero_lt_one, ?_⟩
    rintro ⟨s, X, Y⟩ hmem; rw [mem_dihedralThreeSmallRegion_iff] at hmem; dsimp only at hmem
    obtain ⟨_, hX, hY, hXY⟩ := hmem; have hpos : 0 < X + Y := add_pos hX hY
    have hmono := strictMonoOn_sinh_div_self.monotoneOn hpos
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hXY.le
    rw [div_one, div_le_iff₀ hpos] at hmono
    exact ⟨hpos, by linarith [Real.self_le_sinh_iff.mpr hpos.le], hmono⟩
  have hdiv : IsUniformlyComparableOn dihedralThreeSmallRegion
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2) (fun p ↦ (1 - p.1 ^ 2) * p.2.1 * p.2.2) := by
    refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun p hp ↦ ?_)).mp
      (isUniformlyComparableOn_dihedralThreeSmallS.div hsinh)
    · rw [mem_dihedralThreeSmallRegion_iff] at hp
      exact (dihedralThreeG_eq_div (add_pos hp.2.1 hp.2.2.1).ne').symm
    · rw [mem_dihedralThreeSmallRegion_iff] at hp
      have hne : p.2.1 + p.2.2 ≠ 0 := (add_pos hp.2.1 hp.2.2.1).ne'; field_simp
  have hfac1 : IsUniformlyComparableOn dihedralThreeSmallRegion
      (fun p ↦ (1 - p.1) * p.2.1) (fun p ↦ (1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) :=
    isUniformlyComparableOn_self_div_add_one fun p hp ↦ by
      rw [mem_dihedralThreeSmallRegion_iff] at hp
      have hs' := abs_lt.mp hp.1; exact ⟨mul_pos (by linarith) hp.2.1, by nlinarith⟩
  have hfac2 : IsUniformlyComparableOn dihedralThreeSmallRegion
      (fun p ↦ (1 + p.1) * p.2.2) (fun p ↦ (1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1)) :=
    isUniformlyComparableOn_self_div_add_one fun p hp ↦ by
      rw [mem_dihedralThreeSmallRegion_iff] at hp
      have hs' := abs_lt.mp hp.1; exact ⟨mul_pos (by linarith) hp.2.2.1, by nlinarith⟩
  exact hdiv.trans ((IsUniformlyComparableOn.congr (fun p _ ↦ by ring) (fun _ _ ↦ rfl)).mp
    (hfac1.mul hfac2))

/-- Boundary evaluation of $P_m$ at $Y = 0$: for $m \ge 3$ and $s, X \in \mathbb{R}$,
$P_m(s, X, 0) = \frac{Q_{m,0}(s)}{(m - 1)!} X^{m-3}$ when $m$ is odd, and
$\frac{Q_{m,0}(s)}{(m - 1)!} s X^{m-3}$ when $m$ is even. -/
theorem dihedralThreeSmallPm_zero_right {m : ℕ} (hm : 3 ≤ m) (s X : ℝ) :
    dihedralThreeSmallPm m s X 0 = (dihedralThreeSmallQ m 0 s / ((m - 1).factorial : ℝ)) *
      (if Odd m then X ^ (m - 3) else s * X ^ (m - 3)) := by
  have hR_zero : ∀ j ≥ 1, (if Odd m then j ≤ (m - 3) / 2 else j < m / 4) →
      dihedralThreeSmallR m j X 0 = 0 := fun j hj1 hj ↦ by
    rw [dihedralThreeSmallR_def]; split_ifs with hodd
    · have hj' : j ≤ (m - 3) / 2 := by simpa [hodd] using hj
      have hr : 1 ≤ min (2 * j) (m - 2 - 2 * j) := le_min (by omega) (by omega)
      dsimp only; rw [mul_zero, zero_pow (Nat.ne_of_gt hr), zero_mul]
    · rw [mul_zero, zero_pow (by omega), zero_mul]
  simp only [dihedralThreeSmallPm_def, show ¬ (m < 3) by omega, ↓reduceIte]; split_ifs with hodd
  · rw [Finset.sum_eq_single 0]
    · have hR0 : dihedralThreeSmallR m 0 X 0 = X ^ (m - 3) := by
        simp only [dihedralThreeSmallR_def, hodd, ↓reduceIte, mul_zero, Nat.sub_zero,
          Nat.min_eq_left (Nat.zero_le _), pow_zero, one_mul]
        rw [show m - 2 = (m - 3) + 1 by omega, Finset.sum_range_succ']; simp
      rw [hR0]; simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul,
        Nat.sub_zero]; ring
    · intro j hj hj0
      rw [hR_zero j (Nat.pos_of_ne_zero hj0)
        (by simpa [hodd] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero, zero_div]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  · have hm4 : 4 ≤ m := by obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd; omega
    rw [Finset.sum_eq_single 0]
    · have hR0 : dihedralThreeSmallR m 0 X 0 = X ^ (m - 4) := by
        simp only [dihedralThreeSmallR_def, hodd, ↓reduceIte, mul_zero, pow_zero, one_mul,
          Nat.sub_zero]
        rw [show m / 2 - 1 = (m / 2 - 2) + 1 by omega, Finset.sum_range_succ']
        have hsum0 : ∑ k ∈ Finset.range (m / 2 - 2),
            (X ^ 2) ^ (m / 2 - 2 - (k + 1)) * ((0 : ℝ) ^ 2) ^ (k + 1) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp
        rw [hsum0, zero_add, Nat.sub_zero, pow_zero, mul_one, ← pow_mul]
        congr 1; obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd; omega
      rw [hR0, sub_zero]
      simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul, Nat.sub_zero]
      have hpow : X * X ^ (m - 4) = X ^ (m - 3) := by
        rw [← pow_succ', show m - 4 + 1 = m - 3 by omega]
      linear_combination (s * dihedralThreeSmallQ m 0 s / ((m - 1).factorial : ℝ)) * hpow
    · intro j hj hj0
      rw [hR_zero j (Nat.pos_of_ne_zero hj0) (by simpa [hodd] using Finset.mem_range.mp hj),
        mul_zero, zero_div]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- At $m = 5$, $s = 0$, and $X = 1 / 2$, $P_5(0, 1/2, 0) = 1 / 96 \ne Q_{5,0}(0) / 4! = 1 / 24$. -/
theorem dihedralThreeSmallPm_five_zero_ne :
    dihedralThreeSmallPm 5 0 (1 / 2) 0 ≠ dihedralThreeSmallQ 5 0 0 / ((4 : ℕ).factorial : ℝ) := by
  have hodd5 : Odd 5 := by decide
  rw [dihedralThreeSmallPm_zero_right (by norm_num) 0 (1 / 2)]; simp only [hodd5, ↓reduceIte]
  have hQ : dihedralThreeSmallQ 5 0 0 = 1 := by
    simp [dihedralThreeSmallQ_def, hodd5, Finset.sum_range_succ]
  rw [hQ]; norm_num

/-- Evaluation at the origin $(X, Y) = (0, 0)$: $P(s, 0, 0) = 1 / 2$ for every
$s \in \mathbb{R}$. -/
theorem dihedralThreeSmallP_zero_zero (s : ℝ) : dihedralThreeSmallP s 0 0 = 1 / 2 := by
  rw [dihedralThreeSmallP_def, tsum_eq_single 0]
  · simp
  · intro k hk; rw [dihedralThreeSmallPm_zero_right (by omega) s 0, zero_pow (by omega)]
    split_ifs <;> simp

/-- Strict positivity at $(X, Y) = (0, 0)$: $0 < P(s, 0, 0)$ for all $s \in \mathbb{R}$. -/
theorem dihedralThreeSmallP_zero_zero_pos (s : ℝ) : 0 < dihedralThreeSmallP s 0 0 := by
  rw [dihedralThreeSmallP_zero_zero]; norm_num

private lemma deriv_eq_of_slope_eq {f g : ℝ → ℝ} {a f' : ℝ} (hf : HasDerivAt f f' a)
    (hg : ContinuousAt g a) (heq : ∀ x ≠ a, (f x - f a) / (x - a) = g x) : f' = g a := by
  refine tendsto_nhds_unique hf.tendsto_slope ?_
  refine hg.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx; rw [slope_def_field, heq x hx]

/-- Boundary identity along $(s, X, 0)$:
$(1 - s^2) X^2 P(s, X, 0) = \cosh X - e^{s X} + s \sinh X$. -/
theorem dihedralThreeSmallP_zero_right_eq (s X : ℝ) :
    (1 - s ^ 2) * X ^ 2 * dihedralThreeSmallP s X 0 =
      Real.cosh X - Real.exp (s * X) + s * Real.sinh X := by
  symm
  have hd : HasDerivAt (fun Y ↦ dihedralThreeSmallS s X Y)
      (Real.cosh X - Real.exp (s * X) + s * Real.sinh X) 0 := by
    have h1 : HasDerivAt (fun Y ↦ Real.sinh (X + Y)) (Real.cosh X) 0 :=
      (((hasDerivAt_const 0 X).fun_add (hasDerivAt_id' 0)).sinh).congr_deriv (by simp)
    have h2 : HasDerivAt (fun Y ↦ Real.exp (s * X) * Real.sinh Y) (Real.exp (s * X)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (Real.exp (s * X))).fun_mul (Real.hasDerivAt_sinh 0)
    have h3 : HasDerivAt (fun Y ↦ Real.exp (-s * Y) * Real.sinh X) (-s * Real.sinh X) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (-s)).exp.fun_mul
        (hasDerivAt_const (0 : ℝ) (Real.sinh X)))
    simp only [dihedralThreeSmallS_def]; exact (h1.fun_sub (h2.fun_add h3)).congr_deriv (by ring)
  have hc : ContinuousAt (fun Y ↦ (1 - s ^ 2) * X * (X + Y) * dihedralThreeSmallP s X Y) 0 :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
      (continuous_dihedralThreeSmallP_Y s X).continuousAt
  refine (deriv_eq_of_slope_eq hd hc fun Y hY ↦ ?_).trans (by ring)
  rw [dihedralThreeSmallS_zero_right, sub_zero, sub_zero, dihedralThreeSmallS_eq]
  set P := dihedralThreeSmallP s X Y
  rw [show (1 - s ^ 2) * X * Y * (X + Y) * P = ((1 - s ^ 2) * X * (X + Y) * P) * Y by ring,
    mul_div_cancel_right₀ _ hY]

private lemma hasDerivAt_cosh_sub_exp_add_mul_sinh (s X : ℝ) :
    HasDerivAt (fun u ↦ Real.cosh X - Real.exp (u * X) + u * Real.sinh X)
      (-X * Real.exp (s * X) + Real.sinh X) s :=
  (((hasDerivAt_const s (Real.cosh X)).fun_sub ((hasDerivAt_id' s).mul_const X).exp).fun_add
    ((hasDerivAt_id' s).mul_const (Real.sinh X))).congr_deriv (by ring)

/-- Strict positivity along $Y = 0$: $0 < P(s, X, 0)$ for $|s| < 1$ and $X > 0$. -/
theorem dihedralThreeSmallP_zero_right_pos {s X : ℝ} (hs : |s| < 1) (hX : 0 < X) :
    0 < dihedralThreeSmallP s X 0 := by
  have hs1 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.mp hs]
  have hden : 0 < (1 - s ^ 2) * X ^ 2 := by positivity
  suffices hpos : 0 < Real.cosh X - Real.exp (s * X) + s * Real.sinh X by
    rw [← dihedralThreeSmallP_zero_right_eq] at hpos; exact pos_of_mul_pos_right hpos hden.le
  let g : ℝ → ℝ := fun u ↦ Real.cosh X - Real.exp (u * X) + u * Real.sinh X
  let g' : ℝ → ℝ := fun u ↦ -X * Real.exp (u * X) + Real.sinh X
  let h : ℝ → ℝ := fun u ↦ X ^ 2 * Real.exp (u * X)
  have hg' : ∀ u, HasDerivAt g' (-h u) u := fun u ↦
    (((hasDerivAt_const u (-X)).fun_mul ((hasDerivAt_id' u).mul_const X).exp).fun_add
      (hasDerivAt_const u (Real.sinh X))).congr_deriv (by dsimp only [h]; ring)
  exact green_kernel_pos_of_pos g hs (by dsimp only [h]; fun_prop)
    (fun u ↦ by dsimp only [h]; positivity)
    (green_kernel_eq (fun u ↦ hasDerivAt_cosh_sub_exp_add_mul_sinh u X) hg'
      (by dsimp only [h]; fun_prop)
      (by rw [neg_one_mul]; linarith [Real.cosh_sub_sinh X])
      (by rw [one_mul]; linarith [Real.cosh_add_sinh X]) s)

/-- Strict positivity along $X = 0$: $0 < P(s, 0, Y)$ for $|s| < 1$ and $Y > 0$. -/
theorem dihedralThreeSmallP_zero_left_pos {s Y : ℝ} (hs : |s| < 1) (hY : 0 < Y) :
    0 < dihedralThreeSmallP s 0 Y := by
  rw [dihedralThreeSmallP_swap]; exact dihedralThreeSmallP_zero_right_pos (by rwa [abs_neg]) hY

private lemma sinh_lt_mul_exp {X : ℝ} (hX : 0 < X) : Real.sinh X < X * Real.exp X := by
  have h1 : 1 - 2 * X < Real.exp (-2 * X) := by
    linarith [Real.add_one_lt_exp (show (-2 * X : ℝ) ≠ 0 by linarith)]
  have h2 : Real.exp X * Real.exp (-2 * X) = Real.exp (-X) := by rw [← Real.exp_add]; ring_nf
  have h3 := mul_lt_mul_of_pos_left h1 (Real.exp_pos X); rw [h2, Real.sinh_eq] at *; linarith

private lemma mul_exp_neg_lt_sinh {X : ℝ} (hX : 0 < X) : X * Real.exp (-X) < Real.sinh X := by
  have h1 : 1 + 2 * X < Real.exp (2 * X) := by
    linarith [Real.add_one_lt_exp (show (2 * X : ℝ) ≠ 0 by linarith)]
  have h2 : Real.exp (-X) * Real.exp (2 * X) = Real.exp X := by rw [← Real.exp_add]; ring_nf
  have h3 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-X)); rw [h2, Real.sinh_eq] at *; linarith

private lemma two_mul_pos_of_one_sub_sq {f P : ℝ → ℝ} {A f' : ℝ}
    (hd : HasDerivAt f f' 1) (hf1 : f 1 = 0) (hc : Continuous P)
    (heq : ∀ s, (1 - s ^ 2) * A * P s = f s) (hA : 0 < A) (hf'neg : f' < 0) : 0 < P 1 := by
  have hcont : ContinuousAt (fun s ↦ -(1 + s) * A * P s) 1 :=
    ((continuousAt_const.add continuousAt_id).neg.mul continuousAt_const).mul hc.continuousAt
  have hval := deriv_eq_of_slope_eq hd hcont fun s hs ↦ by
    rw [hf1, sub_zero, ← heq s]; have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [show (1 - s ^ 2) * A * P s = (-(1 + s) * A * P s) * (s - 1) by ring,
      mul_div_cancel_right₀ _ hs1]
  have hpos : 0 < 2 * A * P 1 := by linarith
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Strict positivity at $(1, X, 0)$: $0 < P(1, X, 0)$ for $X > 0$. -/
theorem dihedralThreeSmallP_one_zero_pos {X : ℝ} (hX : 0 < X) : 0 < dihedralThreeSmallP 1 X 0 :=
  two_mul_pos_of_one_sub_sq (hasDerivAt_cosh_sub_exp_add_mul_sinh 1 X)
    (by rw [one_mul]; linarith [Real.cosh_add_sinh X]) (continuous_dihedralThreeSmallP_s X 0)
    (fun s ↦ dihedralThreeSmallP_zero_right_eq s X) (sq_pos_of_pos hX)
    (by rw [one_mul]; linarith [sinh_lt_mul_exp hX])

/-- Strict positivity at $(-1, X, 0)$: $0 < P(-1, X, 0)$ for $X > 0$. -/
theorem dihedralThreeSmallP_neg_one_zero_pos {X : ℝ} (hX : 0 < X) :
    0 < dihedralThreeSmallP (-1) X 0 := by
  have hc : ContinuousAt (fun s ↦ (1 - s) * X ^ 2 * dihedralThreeSmallP s X 0) (-1) :=
    ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).mul
      (continuous_dihedralThreeSmallP_s X 0).continuousAt
  have heq := deriv_eq_of_slope_eq (hasDerivAt_cosh_sub_exp_add_mul_sinh (-1) X) hc fun s hs ↦ by
    have hf1 : Real.cosh X - Real.exp (-1 * X) + -1 * Real.sinh X = 0 := by
      rw [neg_one_mul]; linarith [Real.cosh_sub_sinh X]
    rw [hf1, sub_zero, ← dihedralThreeSmallP_zero_right_eq s X]
    set P := dihedralThreeSmallP s X 0; have hs1 : s - (-1) ≠ 0 := sub_ne_zero.mpr hs
    rw [show (1 - s ^ 2) * X ^ 2 * P = ((1 - s) * X ^ 2 * P) * (s - (-1)) by ring,
      mul_div_cancel_right₀ _ hs1]
  have hpos : 0 < 2 * X ^ 2 * dihedralThreeSmallP (-1) X 0 := by
    rw [neg_one_mul] at heq; linarith [mul_exp_neg_lt_sinh hX]
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Strict positivity at $(1, 0, Y)$: $0 < P(1, 0, Y)$ for $Y > 0$. -/
theorem dihedralThreeSmallP_one_zero_left_pos {Y : ℝ} (hY : 0 < Y) :
    0 < dihedralThreeSmallP 1 0 Y := by
  rw [dihedralThreeSmallP_swap]; exact dihedralThreeSmallP_neg_one_zero_pos hY

/-- Strict positivity at $(-1, 0, Y)$: $0 < P(-1, 0, Y)$ for $Y > 0$. -/
theorem dihedralThreeSmallP_neg_one_zero_left_pos {Y : ℝ} (hY : 0 < Y) :
    0 < dihedralThreeSmallP (-1) 0 Y := by
  rw [dihedralThreeSmallP_swap, neg_neg]; exact dihedralThreeSmallP_one_zero_pos hY

/-- Strict positivity on $s = 1$: $0 < P(1, X, Y)$ for $X > 0$ and $Y > 0$. -/
theorem dihedralThreeSmallP_one_pos {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    0 < dihedralThreeSmallP 1 X Y := by
  refine two_mul_pos_of_one_sub_sq (hasDerivAt_dihedralThreeSmallS_s 1 X Y)
    (dihedralThreeSmallS_one X Y) (continuous_dihedralThreeSmallP_s X Y)
    (fun s ↦ by simpa only [mul_assoc] using (dihedralThreeSmallS_eq s X Y).symm)
    (mul_pos (mul_pos hX hY) (add_pos hX hY)) ?_
  have h1 : Y * Real.exp (-Y) * Real.sinh X < Real.sinh Y * (X * Real.exp X) :=
    mul_lt_mul' (mul_exp_neg_lt_sinh hY).le (sinh_lt_mul_exp hX)
      (Real.sinh_pos_iff.mpr hX).le (Real.sinh_pos_iff.mpr hY)
  rw [one_mul, neg_one_mul]; linarith

/-- Strict positivity on $s = -1$: $0 < P(-1, X, Y)$ for $X > 0$ and $Y > 0$. -/
theorem dihedralThreeSmallP_neg_one_pos {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    0 < dihedralThreeSmallP (-1) X Y := by
  rw [dihedralThreeSmallP_swap, neg_neg]; exact dihedralThreeSmallP_one_pos hY hX

end PositivityAndBounds

end Papers.arxiv_2401_03957
