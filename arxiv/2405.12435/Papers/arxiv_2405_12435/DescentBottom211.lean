module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12435.DescentBottom211Rec
public import Papers.arxiv_2405_12435.SeriesEval

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2405_12435.DescentTopSeries

/-!
# Generating Functions and Continued-Fraction Solution for Catalan Words Avoiding `21-1`

This module formalizes the generating-function analysis from Section 3.5 ("The pattern `21-1`") of
Toufik Mansour and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"*
(`arXiv:2405.12435v1`), proved under standard Lean axioms:

- Generating functions `R211MaxGF` (`R(t; v)`) and `R211GF` (`R(t; v, u)`), with absolute
  convergence on `|t| < 1 / 16`, `|v| ≤ 2`, `|u| ≤ 2`.
- Shifted-index identity `hasSum_r211_shift` and `tsum_r211_shift` (Lemma 3.19).
- Relation `R211MaxGF_eq_add_R211GF` (`\eqref{eq211a1}`).
- Functional equation `R211GF_func_eq` (Lemma 3.20).
- Continued-fraction equation `R211MaxGF_eq_contFrac` and `v = 1` specializations
  `R211MaxGF_one_eq`, `hasSum_R211MaxGF_one`, `R211MaxGF_one_eq_evalAt` (Theorem 3.21).

## Formalization Notes

None (in the proof of Theorem 3.21 on line 1118, the prose prints `1 / (1 - (1 + v) t)` where
`\eqref{eq211a1}` gives `t / (1 - (1 + v) t)`; the displayed formula `\eqref{21-1the1}` is exact).
-/

public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Finite-sum reindexing and diagonal summation helpers -/

private lemma sum_Icc_shift_add {M : Type*} [AddCommMonoid M] (a b k : ℕ) (f : ℕ → M) :
    ∑ x ∈ Finset.Icc a b, f (x + k) = ∑ y ∈ Finset.Icc (a + k) (b + k), f y :=
  Finset.sum_nbij (· + k)
    (fun _ hx ↦ by have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun y hy ↦ by
      have := Finset.mem_Icc.mp hy
      exact ⟨y - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_shift_sub {M : Type*} [AddCommMonoid M] {a b k : ℕ} (ha : k + 1 ≤ a)
    (f : ℕ → M) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ y ∈ Finset.Icc (a - k) (b - k), f (y + k) := by
  by_cases hab : a ≤ b
  · rw [sum_Icc_shift_add, show a - k + k = a by omega, show b - k + k = b by omega]
  · rw [Finset.Icc_eq_empty hab, Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]

private lemma sum_Icc_to_range {M : Type*} [AddCommMonoid M] (a n : ℕ) (f : ℕ → M) :
    ∑ x ∈ Finset.Icc a (a + n), f x = ∑ r ∈ Finset.range (n + 1), f (r + a) :=
  Finset.sum_nbij (· - a)
    (fun _ hx ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hx; omega))
    (fun _ hx₁ _ hx₂ h ↦ by
      have := Finset.mem_Icc.mp hx₁; have := Finset.mem_Icc.mp hx₂; dsimp only at h; omega)
    (fun r hr ↦ by
      have := Finset.mem_range.mp hr
      exact ⟨r + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
    (fun _ hx ↦ by have := Finset.mem_Icc.mp hx; rw [Nat.sub_add_cancel this.1])

private lemma sum_Icc_rev {M : Type*} [AddCommMonoid M] {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (f : ℕ → M) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ y ∈ Finset.Icc (n - b) (n - a), f (n - y) := by
  by_cases hab : a ≤ b
  · refine Finset.sum_nbij (fun x ↦ n - x)
      (fun _ hx ↦ by have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ hx₁ _ hx₂ h ↦ by
        have := Finset.mem_Icc.mp hx₁; have := Finset.mem_Icc.mp hx₂; dsimp only at h; omega)
      (fun y hy ↦ by
        have := Finset.mem_Icc.mp hy
        exact ⟨n - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
      (fun x hx ↦ by have := Finset.mem_Icc.mp hx; rw [show n - (n - x) = x by omega])
  · rw [Finset.Icc_eq_empty hab, Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]

private lemma sum_Icc_subset_zero {M : Type*} [AddCommMonoid M] {a b c d : ℕ} (f : ℕ → M)
    (hsub : ∀ x, a ≤ x → x ≤ b → c ≤ x ∧ x ≤ d)
    (hzero : ∀ x, c ≤ x → x ≤ d → ¬ (a ≤ x ∧ x ≤ b) → f x = 0) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ x ∈ Finset.Icc c d, f x :=
  Finset.sum_subset
    (fun x hx ↦ Finset.mem_Icc.mpr (hsub x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2))
    (fun x hx hnot ↦ hzero x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2
      fun h ↦ hnot (Finset.mem_Icc.mpr h))

private lemma summable_prod_mul_nonneg {a b : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j)
    (ha : Summable a) (hb : Summable b) :
    Summable fun p : ℕ × ℕ ↦ a p.1 * b p.2 := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (ha0 p.1) (hb0 p.2)).mpr
    ⟨fun i ↦ hb.mul_left (a i), ?_⟩
  have hrow : ∀ i : ℕ, ∑' j : ℕ, a i * b j = a i * ∑' j : ℕ, b j := fun _ ↦ tsum_mul_left
  simp_rw [hrow]; exact ha.mul_right _

private lemma hasSum_diag_sum (f : ℕ → ℕ → ℝ) {S : ℝ}
    (habs : Summable fun p : ℕ × ℕ ↦ |f p.1 p.2|)
    (hprod : HasSum (fun a : ℕ ↦ ∑' b : ℕ, f a b) S) :
    HasSum (fun n : ℕ ↦ ∑ a ∈ Finset.range (n + 1), f a (n - a)) S := by
  have hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := habs.of_abs
  have hS : ∑' p : ℕ × ℕ, f p.1 p.2 = S := by rw [hf.tsum_prod, hprod.tsum_eq]
  let e : ((n : ℕ) × Finset.range (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ (x.2.1, x.1 - x.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Finset.mem_range.mpr (by omega)⟩⟩
      left_inv := fun ⟨n, ⟨a, ha⟩⟩ ↦ by
        have h1 : a + (n - a) = n := by have := Finset.mem_range.mp ha; omega
        exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [h1])).mpr rfl)
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  have hsig : HasSum (fun n : ℕ ↦ ∑ a : Finset.range (n + 1), f a.1 (n - a.1)) S :=
    (show HasSum (fun x : (n : ℕ) × Finset.range (n + 1) ↦ f x.2.1 (x.1 - x.2.1)) S from
      hS ▸ e.hasSum_iff.mpr hf.hasSum).sigma fun _ ↦ hasSum_fintype _
  convert hsig using 1; ext n
  exact (Finset.sum_coe_sort (Finset.range (n + 1)) fun a ↦ f a (n - a)).symm

private lemma hasSum_cauchy_prod {a b : ℕ → ℝ} {A B : ℝ}
    (ha_abs : Summable fun n ↦ |a n|) (hb_abs : Summable fun n ↦ |b n|)
    (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) (A * B) := by
  have habs : Summable fun p : ℕ × ℕ ↦ |a p.1 * b p.2| := by
    simp_rw [abs_mul]
    exact summable_prod_mul_nonneg (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) ha_abs hb_abs
  refine hasSum_diag_sum (fun i j ↦ a i * b j) habs ?_
  have hrow : ∀ i : ℕ, ∑' j : ℕ, a i * b j = a i * B := fun _ ↦ by rw [tsum_mul_left, hb.tsum_eq]
  simp_rw [hrow]; exact ha.mul_right B

private lemma summable_geom_prod_bound (g : ℕ → ℕ → ℝ) {t C A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAt : A * |t| < 1) (hBt : B * |t| < 1)
    (hg : ∀ n' j, |g n' j| ≤ C * A ^ n' * B ^ j) :
    Summable fun p : ℕ × ℕ ↦ |g p.1 p.2 * t ^ (p.1 + p.2 + 2)| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ⟨n', j⟩ ↦ ?_)
    ((summable_prod_mul_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) hAt)
      (summable_geometric_of_lt_one (by positivity) hBt)).mul_right (C * |t| ^ 2))
  rw [abs_mul, abs_pow, pow_add, pow_add]
  calc |g n' j| * (|t| ^ n' * |t| ^ j * |t| ^ 2)
      ≤ (C * A ^ n' * B ^ j) * (|t| ^ n' * |t| ^ j * |t| ^ 2) :=
        mul_le_mul_of_nonneg_right (hg n' j) (by positivity)
    _ = (A * |t|) ^ n' * (B * |t|) ^ j * (C * |t| ^ 2) := by rw [mul_pow, mul_pow]; ring

private lemma hasSum_shift2_diag {c : ℕ → ℝ} (g : ℕ → ℕ → ℝ) {t S : ℝ}
    (hc0 : ∀ i < 2, c i = 0)
    (hdiag_eq : ∀ n : ℕ, c (n + 2) = ∑ a ∈ Finset.range (n + 1), g a (n - a))
    (habs : Summable fun p : ℕ × ℕ ↦ |g p.1 p.2 * t ^ (p.1 + p.2 + 2)|)
    (hprod : HasSum (fun a : ℕ ↦ ∑' b : ℕ, g a b * t ^ (a + b + 2)) S) :
    HasSum (fun n : ℕ ↦ c n * t ^ n) S := by
  rw [← hasSum_nat_add_iff' 2]
  have hfin : ∑ i ∈ Finset.range 2, c i * t ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hc0 i (Finset.mem_range.mp hi), zero_mul]
  rw [hfin, sub_zero]
  convert hasSum_diag_sum (fun a b ↦ g a b * t ^ (a + b + 2)) habs hprod using 1; ext n
  rw [hdiag_eq n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have := Finset.mem_range.mp ha; rw [show a + (n - a) + 2 = n + 2 by omega]

/-! ### Generating functions `R(t; v)` and `R(t; v, u)` and convergence bounds -/

/-- Generating function `R(t; v) = ∑_{n ≥ 1} ∑_{m=1}^n r_n(m) t^n v^{m-1}`. -/
noncomputable def R211MaxGF (t v : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ m ∈ Finset.Icc 1 (n + 1), (r211Max (n + 1) m : ℝ) * v ^ (m - 1)) * t ^ (n + 1)

theorem R211MaxGF_def (t v : ℝ) :
    R211MaxGF t v =
      ∑' n : ℕ,
        (∑ m ∈ Finset.Icc 1 (n + 1), (r211Max (n + 1) m : ℝ) * v ^ (m - 1)) * t ^ (n + 1) := by
  unfold R211MaxGF; rfl

/-- Generating function
`R(t; v, u) = ∑_{n ≥ 3} ∑_{m=2}^{n-1} ∑_{a=1}^{m-1} r_n(m, a) t^n v^{m-1} u^{a-1}`. -/
noncomputable def R211GF (t v u : ℝ) : ℝ :=
  ∑' n : ℕ,
    (∑ m ∈ Finset.Icc 2 (n + 2),
      (∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + 3) m a : ℝ) * u ^ (a - 1)) * v ^ (m - 1)) *
      t ^ (n + 3)

theorem R211GF_def (t v u : ℝ) :
    R211GF t v u =
      ∑' n : ℕ,
        (∑ m ∈ Finset.Icc 2 (n + 2),
          (∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + 3) m a : ℝ) * u ^ (a - 1)) * v ^ (m - 1)) *
          t ^ (n + 3) := by
  unfold R211GF; rfl

private def rMaxCoeff (v : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (r211Max n m : ℝ) * v ^ (m - 1)

private def rCoeff (v u : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 (n - 1),
    (∑ a ∈ Finset.Icc 1 (m - 1), (r211 n m a : ℝ) * u ^ (a - 1)) * v ^ (m - 1)

private def rShiftCoeff (k : ℕ) (v : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 (n - 1),
    (∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + k) (m + k) (a + k) : ℝ)) * v ^ (m - 1)

private lemma rMaxCoeff_zero (v : ℝ) : rMaxCoeff v 0 = 0 := by simp [rMaxCoeff]

private lemma rCoeff_eq_zero_of_le_two (v u : ℝ) {n : ℕ} (hn : n ≤ 2) : rCoeff v u n = 0 := by
  simp [rCoeff, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ n - 1)]

private lemma rShiftCoeff_eq_zero_of_le_two (k : ℕ) (v : ℝ) {n : ℕ} (hn : n ≤ 2) :
    rShiftCoeff k v n = 0 := by
  simp [rShiftCoeff, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ n - 1)]

private lemma rCoeff_zero_u (v : ℝ) (n : ℕ) :
    rCoeff v 0 n = ∑ m ∈ Finset.Icc 2 (n - 1), (r211 n m 1 : ℝ) * v ^ (m - 1) := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  congr 1; rw [Finset.sum_eq_single 1]
  · simp
  · intro a ha ha1; have := Finset.mem_Icc.mp ha; rw [zero_pow (by omega : a - 1 ≠ 0), mul_zero]
  · intro h1; exact (h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim

private lemma rCoeff_one_u (v : ℝ) (n : ℕ) :
    rCoeff v 1 n =
      ∑ m ∈ Finset.Icc 2 (n - 1), (∑ a ∈ Finset.Icc 1 (m - 1), (r211 n m a : ℝ)) * v ^ (m - 1) := by
  simp [rCoeff]

private lemma sum_r211Max_le_four_pow (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, r211Max n m ≤ 4 ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← c21_211_eq_sum_r211Max (Nat.succ_pos n)]; exact c21_le_four_pow 2 1 1 (n + 1)

private lemma sum_r211_le_r211Max {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∑ a ∈ Finset.Icc 1 (m - 1), r211 n m a ≤ r211Max n m := by
  rw [r211Max_eq_choose_add_sum hm1 hmn]; exact Nat.le_add_left _ _

private lemma sum_r211_double_le_four_pow (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 (n - 1), ∑ a ∈ Finset.Icc 1 (m - 1), r211 n m a ≤ 4 ^ n :=
  ((Finset.sum_le_sum fun _ hm ↦ by
      have := Finset.mem_Icc.mp hm; exact sum_r211_le_r211Max (by omega) (by omega)).trans
    (Finset.sum_le_sum_of_subset fun _ hm ↦ by
      have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans
    (sum_r211Max_le_four_pow n)

private lemma sum_r211_shift_le_four_pow (k n : ℕ) :
    ∑ m ∈ Finset.Icc 2 (n - 1), ∑ a ∈ Finset.Icc 1 (m - 1), r211 (n + k) (m + k) (a + k) ≤
      4 ^ (n + k) := by
  calc _ ≤ ∑ m ∈ Finset.Icc 2 (n - 1), r211Max (n + k) (m + k) :=
        Finset.sum_le_sum fun m hm ↦ by
          have := Finset.mem_Icc.mp hm
          rw [sum_Icc_shift_add 1 (m - 1) k (fun a ↦ r211 (n + k) (m + k) a)]
          exact (Finset.sum_le_sum_of_subset fun _ ha ↦ by
            have := Finset.mem_Icc.mp ha; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩).trans
            (sum_r211_le_r211Max (by omega) (by omega))
    _ = ∑ m' ∈ Finset.Icc (2 + k) (n - 1 + k), r211Max (n + k) m' :=
        sum_Icc_shift_add 2 (n - 1) k (fun m ↦ r211Max (n + k) m)
    _ ≤ ∑ m' ∈ Finset.Icc 1 (n + k), r211Max (n + k) m' :=
        Finset.sum_le_sum_of_subset fun _ hm ↦ by
          have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ ≤ 4 ^ (n + k) := sum_r211Max_le_four_pow (n + k)

private lemma abs_pow_le_two_pow {x : ℝ} (hx : |x| ≤ 2) {j n : ℕ} (hjn : j ≤ n) :
    |x ^ j| ≤ (2 : ℝ) ^ n := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg x) hx j).trans (pow_le_pow_right₀ (by norm_num) hjn)

private lemma abs_rMaxCoeff_le {v : ℝ} (hv : |v| ≤ 2) (n : ℕ) :
    |rMaxCoeff v n| ≤ (8 : ℝ) ^ n := by
  calc |rMaxCoeff v n|
      ≤ (∑ m ∈ Finset.Icc 1 n, (r211Max n m : ℝ)) * (2 : ℝ) ^ n := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hm ↦ ?_)
        have := Finset.mem_Icc.mp hm
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_pow_le_two_pow hv (by omega)) (Nat.cast_nonneg _)
    _ ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast sum_r211Max_le_four_pow n) (by positivity)
    _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num

private lemma abs_rCoeff_le {v u : ℝ} (hv : |v| ≤ 2) (hu : |u| ≤ 2) (n : ℕ) :
    |rCoeff v u n| ≤ (16 : ℝ) ^ n := by
  calc |rCoeff v u n|
      ≤ (∑ m ∈ Finset.Icc 2 (n - 1), ∑ a ∈ Finset.Icc 1 (m - 1), (r211 n m a : ℝ)) *
          ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
        simp_rw [Finset.sum_mul, ← mul_assoc]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hm ↦ ?_)
        have := Finset.mem_Icc.mp hm; rw [abs_mul, ← Finset.sum_mul]
        refine mul_le_mul ?_ (abs_pow_le_two_pow hv (by omega)) (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ ha ↦ ?_)
        have := Finset.mem_Icc.mp ha; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_pow_le_two_pow hu (by omega)) (Nat.cast_nonneg _)
    _ ≤ (4 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast sum_r211_double_le_four_pow n) (by positivity)
    _ = (16 : ℝ) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num

private lemma abs_rShiftCoeff_le (k : ℕ) {v : ℝ} (hv : |v| ≤ 2) (n : ℕ) :
    |rShiftCoeff k v n| ≤ (4 : ℝ) ^ k * (8 : ℝ) ^ n := by
  calc |rShiftCoeff k v n|
      ≤ (∑ m ∈ Finset.Icc 2 (n - 1),
          ∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + k) (m + k) (a + k) : ℝ)) * (2 : ℝ) ^ n := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hm ↦ ?_)
        have := Finset.mem_Icc.mp hm
        rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_pow_le_two_pow hv (by omega))
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ ≤ (4 : ℝ) ^ (n + k) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast sum_r211_shift_le_four_pow k n) (by positivity)
    _ = (4 : ℝ) ^ k * (8 : ℝ) ^ n := by
        rw [pow_add, mul_right_comm, ← mul_pow, show (4 : ℝ) * 2 = 8 by norm_num, mul_comm]

private lemma summable_rMaxCoeff_abs {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    Summable fun n : ℕ ↦ |rMaxCoeff v n * t ^ n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) (by linarith : 8 * |t| < 1))
  rw [abs_mul, abs_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_rMaxCoeff_le hv n) (by positivity)

private lemma summable_rCoeff_abs {t v u : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) (hu : |u| ≤ 2) :
    Summable fun n : ℕ ↦ |rCoeff v u n * t ^ n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) (by linarith : 16 * |t| < 1))
  rw [abs_mul, abs_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_rCoeff_le hv hu n) (by positivity)

private lemma summable_rShiftCoeff_abs (k : ℕ) {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    Summable fun n : ℕ ↦ |rShiftCoeff k v n * t ^ n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 8 * |t| < 1)).mul_left
      ((4 : ℝ) ^ k))
  rw [abs_mul, abs_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_rShiftCoeff_le k hv n) (by positivity)

private lemma hasSum_rMaxCoeff {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    HasSum (fun n : ℕ ↦ rMaxCoeff v n * t ^ n) (R211MaxGF t v) := by
  have hsum := (summable_rMaxCoeff_abs ht hv).of_abs
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
  simp only [Finset.sum_range_one, rMaxCoeff_zero, zero_mul, sub_zero] at hshift
  have heq : (∑' n : ℕ, rMaxCoeff v n * t ^ n) = R211MaxGF t v := by
    rw [R211MaxGF_def]; exact hshift.tsum_eq.symm
  rw [← heq]; exact hsum.hasSum

private lemma hasSum_rCoeff {t v u : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) (hu : |u| ≤ 2) :
    HasSum (fun n : ℕ ↦ rCoeff v u n * t ^ n) (R211GF t v u) := by
  have hsum := (summable_rCoeff_abs ht hv hu).of_abs
  have hshift := (hasSum_nat_add_iff' 3).mpr hsum.hasSum
  have hfin : ∑ i ∈ Finset.range 3, rCoeff v u i * t ^ i = 0 :=
    Finset.sum_eq_zero fun _ hi ↦ by
      rw [rCoeff_eq_zero_of_le_two v u (by have := Finset.mem_range.mp hi; omega), zero_mul]
  rw [hfin, sub_zero] at hshift
  have heq : (∑' n : ℕ, rCoeff v u n * t ^ n) = R211GF t v u := by
    rw [R211GF_def]
    simpa only [rCoeff, show ∀ n : ℕ, n + 3 - 1 = n + 2 by omega] using hshift.tsum_eq.symm
  rw [← heq]; exact hsum.hasSum

private lemma abs_R211MaxGF_le_one {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    |R211MaxGF t v| ≤ 1 := by
  have hhs := (hasSum_nat_add_iff' 1).mpr (hasSum_rMaxCoeff ht hv)
  simp only [Finset.sum_range_one, rMaxCoeff_zero, zero_mul, sub_zero] at hhs
  have hdom : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) 1 := by
    convert (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).mul_left
      (1 / 2) using 1
    · ext n; rw [pow_succ']
    · norm_num
  have hle : ∀ n : ℕ, |rMaxCoeff v (n + 1) * t ^ (n + 1)| ≤ ((1 : ℝ) / 2) ^ (n + 1) := fun n ↦ by
    rw [abs_mul, abs_pow]
    calc _ ≤ (8 : ℝ) ^ (n + 1) * |t| ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (abs_rMaxCoeff_le hv (n + 1)) (by positivity)
      _ = (8 * |t|) ^ (n + 1) := by rw [mul_pow]
      _ ≤ ((1 : ℝ) / 2) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (by linarith) (n + 1)
  have habs_norm : Summable fun n : ℕ ↦ ‖rMaxCoeff v (n + 1) * t ^ (n + 1)‖ := by
    simpa only [Real.norm_eq_abs] using
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hdom.summable
  rw [← hhs.tsum_eq, ← Real.norm_eq_abs, ← hdom.tsum_eq]
  exact (norm_tsum_le_tsum_norm habs_norm).trans
    (habs_norm.tsum_le_tsum (fun n ↦ by simpa only [Real.norm_eq_abs] using hle n) hdom.summable)

private lemma denom_bounds {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    0 < 1 - t ∧ 0 < 1 - 2 * t ∧ 0 < 1 - (1 + v) * t ∧
      0 < (1 - t) ^ 2 - v * t ^ 2 ∧ |v * t / (1 - t)| < 2 / 15 := by
  have ht' := abs_lt.mp ht; have hv' := abs_le.mp hv
  have h3 : 13 / 16 < 1 - (1 + v) * t := by
    have hvt : |(1 + v) * t| ≤ 3 * |t| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le 1 v).trans (by norm_num; linarith)) (abs_nonneg t)
    linarith [(abs_le.mp hvt).2]
  have h4 : 0 < (1 - t) ^ 2 - v * t ^ 2 := by
    have : t ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [ht'.1, ht'.2]
    have : v * t ^ 2 ≤ 2 * (1 / 16 : ℝ) ^ 2 := by nlinarith [hv'.2, sq_nonneg t]
    nlinarith
  have h5 : |v * t / (1 - t)| < 2 / 15 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - t),
      div_lt_iff₀ (by linarith : 0 < 1 - t)]
    have : |v| * |t| ≤ 2 * |t| := mul_le_mul_of_nonneg_right hv (abs_nonneg t)
    linarith
  exact ⟨by linarith, by linarith, by linarith, h4, h5⟩

/-! ### Lemma 3.19 (`\label{idr2r3}`, `\eqref{idr2r3e1}`) -/

private lemma coeff_one_sub_pow_mul_rShift (k : ℕ) (v : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      (if j ≤ k then (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) else 0) * rShiftCoeff k v (n - j) =
      rCoeff v 1 n := by
  by_cases hn : n ≤ 2
  · rw [rCoeff_eq_zero_of_le_two v 1 hn]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [rShiftCoeff_eq_zero_of_le_two k v (by omega), mul_zero]
  · rw [rCoeff_one_u]
    let S (j m : ℕ) : ℝ := ∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + (k - j)) (m + k) (a + k) : ℝ)
    let c (j : ℕ) : ℝ := if j ≤ k then (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) else 0
    have hstep : ∀ m ∈ Finset.Icc 2 (n - 1),
        (∑ a ∈ Finset.Icc 1 (m - 1), (r211 n m a : ℝ)) =
          ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * S j m := fun m _ ↦ by
      have hint : (∑ a ∈ Finset.Icc 1 (m - 1), (r211 n m a : ℝ)) =
          ∑ a ∈ Finset.Icc 1 (m - 1), ∑ ℓ ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k - ℓ) * (Nat.choose k ℓ : ℝ) * (r211 (n + ℓ) (m + k) (a + k) : ℝ) := by
        exact_mod_cast sum_r211_alt_sum_int k n m
      rw [hint, Finset.sum_comm]
      refine Finset.sum_nbij (fun ℓ ↦ k - ℓ)
        (fun _ hℓ ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hℓ; omega))
        (fun _ hℓ₁ _ hℓ₂ h ↦ by
          have := Finset.mem_range.mp hℓ₁; have := Finset.mem_range.mp hℓ₂
          dsimp only at h; omega)
        (fun j hj ↦ ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; dsimp only; omega⟩)
        (fun ℓ hℓ ↦ by
          have hℓ' : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
          dsimp only [S]
          rw [Finset.mul_sum, show k - (k - ℓ) = ℓ by omega, Nat.choose_symm hℓ'])
    have hLHS : ∑ j ∈ Finset.range (n + 1), c j * rShiftCoeff k v (n - j) =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc 2 (n - 1), c j * (S j m * v ^ (m - 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj; dsimp only [c]
      split_ifs with hjk
      · rw [rShiftCoeff, Finset.mul_sum]
        have hcong : ∑ m ∈ Finset.Icc 2 (n - j - 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            ((∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n - j + k) (m + k) (a + k) : ℝ)) * v ^ (m - 1)) =
            ∑ m ∈ Finset.Icc 2 (n - j - 1),
              (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (S j m * v ^ (m - 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [S]; rw [show n - j + k = n + (k - j) by omega]
        rw [hcong]
        exact sum_Icc_subset_zero _ (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun m h1 h2 hnot ↦ by
          have hzero : S j m = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ by rw [r211_eq_zero_of_outside (by omega), Nat.cast_zero]
          rw [hzero, zero_mul, mul_zero]
      · simp
    change ∑ j ∈ Finset.range (n + 1), c j * rShiftCoeff k v (n - j) = _
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hstep m hm, Finset.sum_mul]
    have hsub1 : ∑ j ∈ Finset.range (min (n + 1) (k + 1)), c j * (S j m * v ^ (m - 1)) =
        ∑ j ∈ Finset.range (n + 1), c j * (S j m * v ^ (m - 1)) :=
      Finset.sum_subset
        (fun _ hj ↦ Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left _ _)))
        (fun j hj hnot ↦ by
          have hj' := Finset.mem_range.mp hj
          have hgt : ¬ j ≤ k := fun hjk ↦ hnot (Finset.mem_range.mpr (lt_min hj' (by omega)))
          dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ (hgt h).elim, zero_mul])
    have hsub2 : ∑ j ∈ Finset.range (min (n + 1) (k + 1)), c j * (S j m * v ^ (m - 1)) =
        ∑ j ∈ Finset.range (min (n + 1) (k + 1)),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * S j m * v ^ (m - 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j ≤ k := by
          have := lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right _ _); omega
        dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hjk).elim]; ring
    rw [← hsub1, hsub2]
    refine Finset.sum_subset
      (fun _ hj ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right _ _)))
      (fun j hj hnot ↦ ?_)
    have hj' := Finset.mem_range.mp hj; have hm' := Finset.mem_Icc.mp hm
    have hjn : n < j := by by_contra hle; exact hnot (Finset.mem_range.mpr (lt_min (by omega) hj'))
    have hzero : S j m = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by rw [r211_eq_zero_of_outside (by omega), Nat.cast_zero]
    rw [hzero, mul_zero, zero_mul]

private lemma hasSum_rShiftCoeff (k : ℕ) {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    HasSum (fun n : ℕ ↦ rShiftCoeff k v n * t ^ n) (R211GF t v 1 / (1 - t) ^ k) := by
  have h1t : (1 - t) ≠ 0 := ne_of_gt (denom_bounds ht hv).1
  let p : ℕ → ℝ := fun j ↦ (if j ≤ k then (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) else 0) * t ^ j
  have hp_zero : ∀ j ∉ Finset.range (k + 1), p j = 0 := fun j hj ↦ by
    have hgt : ¬ j ≤ k := by rw [Finset.mem_range] at hj; omega
    simp [p, hgt]
  have hp_abs : Summable fun j : ℕ ↦ |p j| :=
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ by rw [hp_zero j hj, abs_zero]
  have hp_sum : HasSum p ((1 - t) ^ k) := by
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), p j = (1 - t) ^ k := by
      rw [sub_eq_add_neg, add_comm 1 (-t), add_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [p]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hj').elim, one_pow, mul_one,
        show (-t) ^ j = (-1 : ℝ) ^ j * t ^ j by rw [← mul_pow, neg_one_mul]]
      ring
    rw [← hsum_eq]; exact hasSum_sum_of_ne_finset_zero hp_zero
  have hq_abs := summable_rShiftCoeff_abs k ht hv
  have hq_sum := hq_abs.of_abs.hasSum
  have hprod := hasSum_cauchy_prod hp_abs hq_abs hp_sum hq_sum
  have hprod_eq : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), p j * (rShiftCoeff k v (n - j) * t ^ (n - j)) =
        rCoeff v 1 n * t ^ n := fun n ↦ by
    rw [← coeff_one_sub_pow_mul_rShift k v n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj; dsimp only [p]
    rw [show t ^ n = t ^ j * t ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]; ring
  simp_rw [hprod_eq] at hprod
  have hmul : (1 - t) ^ k * (∑' n : ℕ, rShiftCoeff k v n * t ^ n) = R211GF t v 1 :=
    hprod.unique (hasSum_rCoeff ht hv (by norm_num : |(1 : ℝ)| ≤ 2))
  have hval : (∑' n : ℕ, rShiftCoeff k v n * t ^ n) = R211GF t v 1 / (1 - t) ^ k := by
    rw [eq_div_iff (pow_ne_zero k h1t), mul_comm]; exact hmul
  rwa [hval] at hq_sum

/-- Shifted-index generating-function identity (`HasSum` form): for all `k : ℕ`, `|t| < 1 / 16`,
and `|v| ≤ 2`, the `(n + k, m + k, a + k)` shifted series equals `R(t; v, 1) / (1 - t) ^ k`. -/
theorem hasSum_r211_shift (k : ℕ) {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    HasSum
      (fun n : ℕ ↦
        (∑ m ∈ Finset.Icc 2 (n + 2),
          ∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + 3 + k) (m + k) (a + k) : ℝ) * v ^ (m - 1)) *
          t ^ (n + 3))
      (R211GF t v 1 / (1 - t) ^ k) := by
  have hshift := (hasSum_nat_add_iff' 3).mpr (hasSum_rShiftCoeff k ht hv)
  have hfin : ∑ i ∈ Finset.range 3, rShiftCoeff k v i * t ^ i = 0 :=
    Finset.sum_eq_zero fun _ hi ↦ by
      rw [rShiftCoeff_eq_zero_of_le_two k v (by have := Finset.mem_range.mp hi; omega), zero_mul]
  rw [hfin, sub_zero] at hshift
  convert hshift using 1; ext n
  simp only [rShiftCoeff, show n + 3 - 1 = n + 2 by omega, Finset.sum_mul]

/-- Shifted-index generating-function identity: for all `k : ℕ`, `|t| < 1 / 16`, and `|v| ≤ 2`,
`∑_{n ≥ 3} ∑_{m=2}^{n-1} ∑_{a=1}^{m-1} r_{n+k}(m+k, a+k) t^n v^{m-1} = R(t; v, 1) / (1 - t)^k`. -/
theorem tsum_r211_shift (k : ℕ) {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    (∑' n : ℕ,
      (∑ m ∈ Finset.Icc 2 (n + 2),
        ∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + 3 + k) (m + k) (a + k) : ℝ) * v ^ (m - 1)) *
        t ^ (n + 3)) =
      R211GF t v 1 / (1 - t) ^ k :=
  (hasSum_r211_shift k ht hv).tsum_eq

/-! ### Equation `\eqref{eq211a1}`: relation between `R(t; v)` and `R(t; v, 1)` -/

/-- Relation between `R(t; v)` and `R(t; v, 1)`: for `|t| < 1 / 16` and `|v| ≤ 2`,
`R(t; v) = t / (1 - (1 + v) * t) + R(t; v, 1)`. -/
theorem R211MaxGF_eq_add_R211GF {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    R211MaxGF t v = t / (1 - (1 + v) * t) + R211GF t v 1 := by
  have h1vt : |(1 + v) * t| < 1 := by
    rw [abs_mul]; have : |1 + v| ≤ 3 := (abs_add_le 1 v).trans (by norm_num; linarith)
    nlinarith [abs_nonneg t]
  have hgeom : HasSum (fun n : ℕ ↦ (1 + v) ^ n * t ^ (n + 1)) (t / (1 - (1 + v) * t)) := by
    have hg := (hasSum_geometric_of_abs_lt_one h1vt).mul_left t
    rw [← div_eq_mul_inv] at hg; convert hg using 1; ext n; rw [mul_pow, pow_succ']; ring
  have hR1 : HasSum (fun n : ℕ ↦ rCoeff v 1 (n + 1) * t ^ (n + 1)) (R211GF t v 1) := by
    simpa [rCoeff_eq_zero_of_le_two] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_rCoeff ht hv (by norm_num : |(1 : ℝ)| ≤ 2))
  have hmax : HasSum (fun n : ℕ ↦ rMaxCoeff v (n + 1) * t ^ (n + 1)) (R211MaxGF t v) := by
    simpa [rMaxCoeff_zero] using (hasSum_nat_add_iff' 1).mpr (hasSum_rMaxCoeff ht hv)
  refine hmax.unique ?_
  convert hgeom.add hR1 using 1; ext n
  have hdecomp : rMaxCoeff v (n + 1) = (1 + v) ^ n + rCoeff v 1 (n + 1) := by
    rw [rMaxCoeff, rCoeff_one_u]
    have hsplit : ∀ m ∈ Finset.Icc 1 (n + 1),
        (r211Max (n + 1) m : ℝ) * v ^ (m - 1) =
          (Nat.choose n (m - 1) : ℝ) * v ^ (m - 1) +
            (∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + 1) m a : ℝ)) * v ^ (m - 1) := fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp hm
      have hc := r211Max_eq_choose_add_sum (n := n + 1) (m := m) hm'.1 hm'.2
      simp only [Nat.add_sub_cancel] at hc
      have hcr : (r211Max (n + 1) m : ℝ) =
          (Nat.choose n (m - 1) : ℝ) + ∑ a ∈ Finset.Icc 1 (m - 1), (r211 (n + 1) m a : ℝ) := by
        exact_mod_cast hc
      rw [hcr, add_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]; congr 1
    · rw [show n + 1 = 1 + n by omega, sum_Icc_to_range, add_comm 1 v, add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    · simp only [Nat.add_sub_cancel]; symm
      refine sum_Icc_subset_zero _ (fun _ h1 h2 ↦ ⟨by omega, by omega⟩) fun m h1 h2 hnot ↦ ?_
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · have hmn : m = n + 1 := by omega
        subst hmn
        have h0 : ∑ a ∈ Finset.Icc 1 n, (r211 (n + 1) (n + 1) a : ℝ) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by rw [r211_eq_zero_of_outside (by omega), Nat.cast_zero]
        rw [show n + 1 - 1 = n by omega, h0, zero_mul]
  rw [hdecomp, add_mul]

/-! ### Lemma 3.20: functional equation for `R(t; v, u)` -/

private def termACoeff (v u : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 (n - 1),
    (∑ a ∈ Finset.Icc 2 (m - 1), (r211 n m a : ℝ) * u ^ (a - 1)) * v ^ (m - 1)

private def termDCoeff (v : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 (n - 1),
    (∑ i ∈ Finset.Icc 1 (m - 2), ∑ j ∈ Finset.Icc i (n - m - 1),
      (Nat.choose (j - 1) (i - 1) : ℝ) * (r211Max (n - j - 2) (m - 1) : ℝ)) * v ^ (m - 1)

private def termECoeff (v : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 (n - 1),
    (∑ i ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.Icc (m - 1) (n - i - 2),
      (Nat.choose (j - 1) (m - 2) : ℝ) * (r211Max (n - j - 2) i : ℝ)) * v ^ (m - 1)

private def termFCoeff (v : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 (n - 1),
    (∑ i ∈ Finset.Icc 2 (m - 2), ∑ j ∈ Finset.Icc m (n - 3),
      ∑ k ∈ Finset.Icc 1 (min (i - 1) (n - j - 2)),
        (r211 j (m - 1) i : ℝ) * (r211Max (n - j - 2) k : ℝ)) * v ^ (m - 1)

private lemma rCoeff_split_rec (v u : ℝ) (n : ℕ) :
    rCoeff v u n =
      termACoeff v u n + (if n = 0 then 0 else rCoeff v 0 (n - 1)) +
        (if n < 2 then 0 else v * rMaxCoeff v (n - 2)) +
        termDCoeff v n + termECoeff v n + termFCoeff v n := by
  have hsplit_a : rCoeff v u n = termACoeff v u n + rCoeff v 0 n := by
    rw [rCoeff, termACoeff, rCoeff_zero_u, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1; rw [← add_mul]; congr 1
    have hins : Finset.Icc 1 (m - 1) = insert 1 (Finset.Icc 2 (m - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, add_comm]
  rw [hsplit_a]
  suffices h0 : rCoeff v 0 n =
      (if n = 0 then 0 else rCoeff v 0 (n - 1)) +
        (if n < 2 then 0 else v * rMaxCoeff v (n - 2)) +
        termDCoeff v n + termECoeff v n + termFCoeff v n by linarith
  by_cases hn : n ≤ 2
  · have hB : (if n = 0 then 0 else rCoeff v 0 (n - 1)) = 0 := by
      split_ifs
      · rfl
      · exact rCoeff_eq_zero_of_le_two v 0 (by omega)
    have hC : (if n < 2 then 0 else v * rMaxCoeff v (n - 2)) = 0 := by
      split_ifs
      · rfl
      · rw [show n - 2 = 0 by omega, rMaxCoeff_zero, mul_zero]
    simp only [rCoeff_eq_zero_of_le_two v 0 hn, hB, hC, termDCoeff, termECoeff, termFCoeff,
      Finset.Icc_eq_empty (by omega : ¬ 2 ≤ n - 1), Finset.sum_empty, add_zero]
  · by_cases hn3 : n = 3
    · subst hn3; simp [rCoeff_zero_u, rMaxCoeff, termDCoeff, termECoeff, termFCoeff]
    · have hn4 : 4 ≤ n := by omega
      rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega]
      have htermB : ∑ m ∈ Finset.Icc 2 (n - 1), (r211 (n - 1) m 1 : ℝ) * v ^ (m - 1) =
          rCoeff v 0 (n - 1) := by
        rw [rCoeff_zero_u]; symm
        exact sum_Icc_subset_zero _ (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun m h1 h2 hnot ↦ by
          rw [show m = n - 1 by omega, r211_eq_zero_of_outside (by omega), Nat.cast_zero, zero_mul]
      have htermC : ∑ m ∈ Finset.Icc 2 (n - 1), (r211Max (n - 2) (m - 1) : ℝ) * v ^ (m - 1) =
          v * rMaxCoeff v (n - 2) := by
        rw [rMaxCoeff, Finset.mul_sum, sum_Icc_shift_sub (k := 1) (by omega),
          show n - 1 - 1 = n - 2 by omega]
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        have := Finset.mem_Icc.mp hm'
        rw [show m' + 1 - 1 = m' by omega,
          show v ^ m' = v * v ^ (m' - 1) by rw [← pow_succ', Nat.sub_add_cancel this.1]]; ring
      rw [rCoeff_zero_u, ← htermB, ← htermC, termDCoeff, termECoeff, termFCoeff]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_Icc.mp hm
      have hrec : (r211 n m 1 : ℝ) =
          (r211 (n - 1) m 1 : ℝ) + (r211Max (n - 2) (m - 1) : ℝ) +
            ∑ i ∈ Finset.Icc 1 (m - 2), ∑ j ∈ Finset.Icc i (n - m - 1),
              (Nat.choose (j - 1) (i - 1) : ℝ) * (r211Max (n - j - 2) (m - 1) : ℝ) +
            ∑ i ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.Icc (m - 1) (n - i - 2),
              (Nat.choose (j - 1) (m - 2) : ℝ) * (r211Max (n - j - 2) i : ℝ) +
            ∑ i ∈ Finset.Icc 2 (m - 2), ∑ j ∈ Finset.Icc m (n - 3),
              ∑ k ∈ Finset.Icc 1 (min (i - 1) (n - j - 2)),
                (r211 j (m - 1) i : ℝ) * (r211Max (n - j - 2) k : ℝ) := by
        exact_mod_cast r211_rec_one hn4 hm'.1 hm'.2
      rw [hrec]; ring

private lemma hasSum_termA {t v u : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) (hu : |u| ≤ 2) :
    HasSum (fun n : ℕ ↦ termACoeff v u n * t ^ n) (v * u * t / (1 - t) * R211GF t v u) := by
  have hgeom_abs : Summable fun i : ℕ ↦ |(if 1 ≤ i then v * u else 0) * t ^ i| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦ ?_)
      ((summable_geometric_of_lt_one (abs_nonneg t) (by linarith)).mul_left |v * u|)
    split_ifs
    · rw [abs_mul, abs_pow]
    · rw [zero_mul, abs_zero]; positivity
  have hgeom_sum : HasSum (fun i : ℕ ↦ (if 1 ≤ i then v * u else 0) * t ^ i)
      (v * u * t / (1 - t)) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ x ∈ Finset.range 1, (if 1 ≤ x then v * u else 0) * t ^ x = 0 := by simp
    rw [h0, sub_zero]
    have hg := (hasSum_geometric_of_abs_lt_one (by linarith : |t| < 1)).mul_left (v * u * t)
    rw [← div_eq_mul_inv] at hg
    convert hg using 1; ext i; rw [ite_eq_left_iff.mpr fun _ ↦ by omega, pow_succ']; ring
  convert hasSum_cauchy_prod hgeom_abs (summable_rCoeff_abs ht hv hu) hgeom_sum
    (hasSum_rCoeff ht hv hu) using 1; ext n
  have hcoeff : termACoeff v u n =
      ∑ i ∈ Finset.range (n + 1), (if 1 ≤ i then v * u else 0) * rCoeff v u (n - i) := by
    by_cases hn4 : n < 4
    · rw [termACoeff,
        Finset.sum_eq_zero fun m hm ↦ by
          have := Finset.mem_Icc.mp hm; simp [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ m - 1)],
        Finset.sum_eq_zero fun i _ ↦ by
          split_ifs
          · rw [rCoeff_eq_zero_of_le_two v u (by omega), mul_zero]
          · rw [zero_mul]]
    · push Not at hn4
      have hrec_expand : termACoeff v u n =
          ∑ m ∈ Finset.Icc 3 (n - 1), ∑ a ∈ Finset.Icc 2 (m - 1), ∑ i ∈ Finset.Icc 1 n,
            (r211 (n - i) (m - 1) (a - 1) : ℝ) * u ^ (a - 1) * v ^ (m - 1) := by
        rw [termACoeff, ← sum_Icc_subset_zero (a := 3) (b := n - 1) (c := 2) (d := n - 1) _
          (fun _ h1 h2 ↦ ⟨by omega, h2⟩) fun m h1 h2 hnot ↦ by rw [show m = 2 by omega]; simp]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_Icc.mp hm; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha' := Finset.mem_Icc.mp ha
        have hrec : (r211 n m a : ℝ) =
            ∑ i ∈ Finset.Icc 1 (n - m), (r211 (n - i) (m - 1) (a - 1) : ℝ) := by
          exact_mod_cast r211_rec_gt_one hn4 ha'.1 (by omega) hm'.2
        rw [hrec, Finset.sum_mul, Finset.sum_mul]
        exact sum_Icc_subset_zero _ (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun i h1 h2 hnot ↦ by
          rw [r211_eq_zero_of_outside (by omega), Nat.cast_zero, zero_mul, zero_mul]
      rw [hrec_expand]
      calc _ = ∑ m ∈ Finset.Icc 3 (n - 1), ∑ i ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 2 (m - 1),
              (r211 (n - i) (m - 1) (a - 1) : ℝ) * u ^ (a - 1) * v ^ (m - 1) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 3 (n - 1), ∑ a ∈ Finset.Icc 2 (m - 1),
              (r211 (n - i) (m - 1) (a - 1) : ℝ) * u ^ (a - 1) * v ^ (m - 1) := Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc 1 n, v * u * rCoeff v u (n - i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' := Finset.mem_Icc.mp hi
            rw [rCoeff, Finset.mul_sum, sum_Icc_shift_sub (k := 1) (by omega),
              show n - 1 - 1 = n - 2 by omega]
            have hinner :
                ∑ m' ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.Icc 2 (m' + 1 - 1),
                  (r211 (n - i) (m' + 1 - 1) (a - 1) : ℝ) * u ^ (a - 1) * v ^ (m' + 1 - 1) =
                ∑ m' ∈ Finset.Icc 2 (n - 2), v * u * ((∑ a' ∈ Finset.Icc 1 (m' - 1),
                    (r211 (n - i) m' a' : ℝ) * u ^ (a' - 1)) * v ^ (m' - 1)) := by
              refine Finset.sum_congr rfl fun m' hm' ↦ ?_
              have hm'' := Finset.mem_Icc.mp hm'
              rw [show m' + 1 - 1 = m' by omega, sum_Icc_shift_sub (k := 1) (by omega),
                Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' ha' ↦ ?_
              have ha'' := Finset.mem_Icc.mp ha'
              rw [show a' + 1 - 1 = a' by omega,
                show u ^ a' = u * u ^ (a' - 1) by rw [← pow_succ', Nat.sub_add_cancel ha''.1],
                show v ^ m' = v * v ^ (m' - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
              ring
            rw [hinner]; symm
            exact sum_Icc_subset_zero _ (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun m' h1 h2 hnot ↦ by
              have hzero : ∑ a' ∈ Finset.Icc 1 (m' - 1),
                  (r211 (n - i) m' a' : ℝ) * u ^ (a' - 1) = 0 :=
                Finset.sum_eq_zero fun _ _ ↦ by
                  rw [r211_eq_zero_of_outside (by omega), Nat.cast_zero, zero_mul]
              rw [hzero, zero_mul, mul_zero]
        _ = ∑ i ∈ Finset.range (n + 1), (if 1 ≤ i then v * u else 0) * rCoeff v u (n - i) := by
            rw [Finset.sum_range_succ']
            have h0 : (if 1 ≤ (0 : ℕ) then v * u else 0) * rCoeff v u (n - 0) = 0 := by simp
            rw [h0, add_zero, show Finset.Icc 1 n = Finset.Icc 1 (1 + (n - 1)) by congr 1; omega,
              sum_Icc_to_range]
            exact Finset.sum_congr (by congr 1; omega) fun _ _ ↦ by
              rw [ite_eq_left_iff.mpr fun _ ↦ by omega]
  rw [hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := Finset.mem_range.mp hi
  rw [show t ^ n = t ^ i * t ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]; ring

private lemma termD_eq_diag (v : ℝ) (n : ℕ) :
    termDCoeff v (n + 2) =
      ∑ n' ∈ Finset.range (n + 1), ∑ m' ∈ Finset.Icc 1 n', ∑ i ∈ Finset.Icc 1 (m' - 1),
        (if i ≤ n - n' then (Nat.choose (n - n' - 1) (i - 1) : ℝ) else 0) *
          (r211Max n' m' : ℝ) * v ^ m' := by
  let F (m' i n' : ℕ) : ℝ :=
    if i ≤ n - n' ∧ m' ≤ n' then
      (Nat.choose (n - n' - 1) (i - 1) : ℝ) * (r211Max n' m' : ℝ) * v ^ m' else 0
  rw [termDCoeff, sum_Icc_shift_sub (k := 1) (by omega), show n + 2 - 1 - 1 = n by omega]
  calc _ = ∑ m' ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (m' - 1), ∑ n' ∈ Finset.range (n + 1),
          F m' i n' := by
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        have hm'' := Finset.mem_Icc.mp hm'
        rw [show m' + 1 - 2 = m' - 1 by omega, show m' + 1 - 1 = m' by omega,
          show n + 2 - (m' + 1) - 1 = n - m' by omega, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [Finset.sum_mul, sum_Icc_rev (n := n) (by omega) (by omega)]
        dsimp only [F]; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun n' hn' ↦ by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hn').1
          rw [show n + 2 - (n - n') - 2 = n' by omega]
        ext n'; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    _ = ∑ m' ∈ Finset.Icc 1 n, ∑ n' ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 (m' - 1),
          F m' i n' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n' ∈ Finset.range (n + 1), ∑ m' ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (m' - 1),
          F m' i n' := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun n' hn' ↦ ?_
        have hn'' := Finset.mem_range.mp hn'
        rw [← sum_Icc_subset_zero (a := 1) (b := n') (c := 1) (d := n) _
          (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun m' h1 h2 hnot ↦
            Finset.sum_eq_zero fun _ _ ↦ by dsimp only [F]; simp [show ¬ m' ≤ n' by omega]]
        refine Finset.sum_congr rfl fun m' hm' ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hm'' := Finset.mem_Icc.mp hm'
        dsimp only [F]; by_cases hij : i ≤ n - n' <;> simp [hij, hm''.2]

private lemma hasSum_termD {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    HasSum (fun n : ℕ ↦ termDCoeff v n * t ^ n)
      (v * t ^ 3 / (1 - 2 * t) * (R211MaxGF t v - R211MaxGF t (v * t / (1 - t)))) := by
  have hb := denom_bounds ht hv
  have h1t : 1 - t ≠ 0 := ne_of_gt hb.1; have h2t : 1 - 2 * t ≠ 0 := ne_of_gt hb.2.1
  have hv_shift : |v * t / (1 - t)| ≤ 2 := le_of_lt (hb.2.2.2.2.trans (by norm_num))
  let gD : ℕ → ℕ → ℝ := fun n' j ↦
    ∑ m' ∈ Finset.Icc 1 n', ∑ i ∈ Finset.Icc 1 (m' - 1),
      (if i ≤ j then (Nat.choose (j - 1) (i - 1) : ℝ) else 0) * (r211Max n' m' : ℝ) * v ^ m'
  refine hasSum_shift2_diag gD
    (fun i hi ↦ by simp [termDCoeff, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ i - 1)])
    (termD_eq_diag v)
    (summable_geom_prod_bound gD (C := 1) (A := 8) (B := 2) (by norm_num) (by norm_num)
      (by linarith) (by linarith) fun n' j ↦ ?_) ?_
  · rw [one_mul]
    calc |gD n' j|
        ≤ ∑ m' ∈ Finset.Icc 1 n', ((2 : ℝ) ^ j * ((r211Max n' m' : ℝ) * (2 : ℝ) ^ n')) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m' hm' ↦ ?_)
          have hm'' := Finset.mem_Icc.mp hm'
          calc _ ≤ (∑ i ∈ Finset.Icc 1 (m' - 1),
                    (if i ≤ j then (Nat.choose (j - 1) (i - 1) : ℝ) else 0)) *
                    ((r211Max n' m' : ℝ) * (2 : ℝ) ^ n') := by
                rw [Finset.sum_mul]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
                rw [abs_mul, abs_mul, abs_of_nonneg (by split_ifs <;> positivity),
                  abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (abs_pow_le_two_pow hv hm''.2) (Nat.cast_nonneg _))
                  (by split_ifs <;> positivity)
            _ ≤ (2 : ℝ) ^ j * ((r211Max n' m' : ℝ) * (2 : ℝ) ^ n') := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                cases j with
                | zero =>
                  rw [Finset.sum_eq_zero fun i hi ↦ by
                    have := Finset.mem_Icc.mp hi; simp [show ¬ i ≤ 0 by omega]]; norm_num
                | succ j =>
                  have hbin : ∑ i ∈ Finset.Icc 1 (m' - 1),
                      (if i ≤ j + 1 then (Nat.choose j (i - 1) : ℝ) else 0) ≤
                      ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) := by
                    rw [← Finset.sum_filter]
                    calc _ ≤ ∑ i ∈ Finset.Icc 1 (1 + j), (Nat.choose j (i - 1) : ℝ) :=
                          Finset.sum_le_sum_of_subset_of_nonneg
                            (fun _ hi ↦ by
                              have h' := Finset.mem_filter.mp hi
                              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h'.1).1, by omega⟩)
                            (fun _ _ _ ↦ Nat.cast_nonneg _)
                      _ = _ := by
                          rw [sum_Icc_to_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
                  have hsum_c :
                      ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) = (2 : ℝ) ^ j := by
                    exact_mod_cast Nat.sum_range_choose j
                  simpa only [Nat.add_sub_cancel, hsum_c] using hbin.trans
                    (by rw [hsum_c]; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      _ = (2 : ℝ) ^ j * ((∑ m' ∈ Finset.Icc 1 n', (r211Max n' m' : ℝ)) * (2 : ℝ) ^ n') := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ j * ((4 : ℝ) ^ n' * (2 : ℝ) ^ n') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by exact_mod_cast sum_r211Max_le_four_pow n') (by positivity)) (by positivity)
      _ = (8 : ℝ) ^ n' * (2 : ℝ) ^ j := by
          rw [← mul_pow, show (4 : ℝ) * 2 = 8 by norm_num, mul_comm]
  · have hrow : ∀ n' : ℕ, ∑' j : ℕ, gD n' j * t ^ (n' + j + 2) =
        v * t ^ 3 / (1 - 2 * t) *
          (rMaxCoeff v n' * t ^ n' - rMaxCoeff (v * t / (1 - t)) n' * t ^ n') := fun n' ↦ by
      have hchoose : ∀ i : ℕ, 1 ≤ i →
          HasSum (fun j : ℕ ↦ (if i ≤ j then (Nat.choose (j - 1) (i - 1) : ℝ) else 0) * t ^ (j + 2))
            (t ^ (i + 2) / (1 - t) ^ i) := fun i hi ↦ by
        have h := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_shift_pow (by linarith : |t| < 1) hi)
        simp only [Finset.sum_range_one, Nat.not_add_one_le_zero, ↓reduceIte, zero_mul,
          sub_zero] at h
        convert h.mul_left t using 1
        · ext j; by_cases hij : i ≤ j
          · rw [ite_eq_left_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega,
              show j + 1 - 2 = j - 1 by omega, pow_succ']; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
              ite_eq_right_iff.mpr fun _ ↦ by omega]; ring
        · rw [pow_succ', mul_div_assoc]
      refine (show HasSum (fun j : ℕ ↦ gD n' j * t ^ (n' + j + 2)) _ by
        have hsum_m : ∀ m' ∈ Finset.Icc 1 n',
            HasSum (fun j : ℕ ↦ (∑ i ∈ Finset.Icc 1 (m' - 1),
                (if i ≤ j then (Nat.choose (j - 1) (i - 1) : ℝ) else 0) *
                  (r211Max n' m' : ℝ) * v ^ m') * t ^ (n' + j + 2))
              (v * t ^ 3 / (1 - 2 * t) * ((r211Max n' m' : ℝ) * v ^ (m' - 1) -
                (r211Max n' m' : ℝ) * (v * t / (1 - t)) ^ (m' - 1)) * t ^ n') := fun m' hm' ↦ by
          have hm1 : 1 ≤ m' := (Finset.mem_Icc.mp hm').1
          convert hasSum_sum fun i (hi : i ∈ Finset.Icc 1 (m' - 1)) ↦
            (hchoose i (Finset.mem_Icc.mp hi).1).mul_right
              ((r211Max n' m' : ℝ) * v ^ m' * t ^ n') using 1
          · ext j; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [show n' + j + 2 = (j + 2) + n' by omega, pow_add]; ring
          · rw [← Finset.sum_mul]
            have hgeo : ∑ i ∈ Finset.Icc 1 (m' - 1), t ^ (i + 2) / (1 - t) ^ i =
                t ^ 3 / (1 - 2 * t) * (1 - (t / (1 - t)) ^ (m' - 1)) := by
              have h := congrArg (t * ·) (sum_pow_div_one_sub_pow h1t h2t (m' - 1))
              rw [Finset.mul_sum] at h
              calc _ = ∑ i ∈ Finset.Icc 1 (m' - 1), t * (t ^ (i + 1) / (1 - t) ^ i) :=
                    Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ', mul_div_assoc]
                _ = _ := by rw [h]; ring
            rw [hgeo, show v ^ m' = v * v ^ (m' - 1) by rw [← pow_succ', Nat.sub_add_cancel hm1],
              show (v * t / (1 - t)) ^ (m' - 1) = v ^ (m' - 1) * (t / (1 - t)) ^ (m' - 1) by
                rw [mul_div_assoc v t (1 - t), mul_pow]]; ring
        convert hasSum_sum hsum_m using 1
        · ext j; dsimp only [gD]; rw [Finset.sum_mul]
        · rw [rMaxCoeff, rMaxCoeff, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← sub_mul, mul_assoc]).tsum_eq
    simp_rw [hrow]
    exact ((hasSum_rMaxCoeff ht hv).sub (hasSum_rMaxCoeff ht hv_shift)).mul_left _

private lemma hasSum_termE_inner {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) {i : ℕ}
    (hi : 1 ≤ i) :
    HasSum
      (fun j : ℕ ↦
        (∑ m ∈ Finset.Icc (i + 1) (j + 1),
          (Nat.choose (j - 1) (m - 2) : ℝ) * v ^ (m - 1)) * t ^ (j + 2))
      (v * t ^ 3 / (1 - (1 + v) * t) * (v * t / (1 - t)) ^ (i - 1)) := by
  have hb := denom_bounds ht hv
  have h1t : 1 - t ≠ 0 := ne_of_gt hb.1; have h1vt : 1 - (1 + v) * t ≠ 0 := ne_of_gt hb.2.2.1
  have hrow_gen : ∀ (w s : ℝ) (k : ℕ), |s| < 1 →
      HasSum (fun d : ℕ ↦
          (Nat.choose (d + (k + i - 1)) (k + i - 1) : ℝ) * w ^ (k + i) * s ^ (k + i + 2 + d))
        (s ^ 2 * (w * s / (1 - s)) ^ (k + i)) := fun w s k hs ↦ by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one (k + i - 1) (r := s)
      (by simpa [Real.norm_eq_abs] using hs)).mul_left (w ^ (k + i) * s ^ (k + i + 2)) using 1
    · ext d; rw [pow_add]; ring
    · rw [show k + i - 1 + 1 = k + i by omega, pow_add, div_pow, mul_pow]; ring
  let gE : ℕ → ℕ → ℝ := fun k d ↦
    (Nat.choose (d + (k + i - 1)) (k + i - 1) : ℝ) * v ^ (k + i) * t ^ (k + i + 2 + d)
  have hgE_abs_eq : ∀ k d : ℕ, |gE k d| =
      (Nat.choose (d + (k + i - 1)) (k + i - 1) : ℝ) * |v| ^ (k + i) * |t| ^ (k + i + 2 + d) := by
    intro k d; dsimp only [gE]
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_pow, abs_pow]
  have htabs : |(|t|)| < 1 := by rw [abs_abs]; linarith
  have hgE_abs : Summable fun p : ℕ × ℕ ↦ |gE p.1 p.2| := by
    refine (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mpr ⟨fun k ↦ ?_, ?_⟩
    · simp_rw [hgE_abs_eq]; exact (hrow_gen |v| |t| k htabs).summable
    · have htsum : ∀ k : ℕ, ∑' d : ℕ, |gE k d| = |t| ^ 2 * (|v| * |t| / (1 - |t|)) ^ (k + i) :=
        fun k ↦ by simp_rw [hgE_abs_eq]; exact (hrow_gen |v| |t| k htabs).tsum_eq
      simp_rw [htsum, pow_add]
      have hratio : |v| * |t| / (1 - |t|) < 1 := by
        rw [div_lt_one (by linarith)]
        have : |v| * |t| ≤ 2 * |t| := mul_le_mul_of_nonneg_right hv (abs_nonneg t)
        linarith
      exact ((summable_geometric_of_lt_one
        (div_nonneg (mul_nonneg (abs_nonneg v) (abs_nonneg t)) (by linarith)) hratio).mul_left
        (|t| ^ 2 * (|v| * |t| / (1 - |t|)) ^ i)).congr fun _ ↦ by ring
  have hgE_prod : HasSum (fun k : ℕ ↦ ∑' d : ℕ, gE k d)
      (v * t ^ 3 / (1 - (1 + v) * t) * (v * t / (1 - t)) ^ (i - 1)) := by
    have hrow : ∀ k : ℕ, ∑' d : ℕ, gE k d = t ^ 2 * (v * t / (1 - t)) ^ (k + i) := fun k ↦
      (hrow_gen v t k (by linarith)).tsum_eq
    simp_rw [hrow, pow_add]
    convert (hasSum_geometric_of_abs_lt_one (hb.2.2.2.2.trans (by norm_num))).mul_left
      (t ^ 2 * (v * t / (1 - t)) ^ i) using 1
    · ext k; ring
    · rw [show (v * t / (1 - t)) ^ i = (v * t / (1 - t)) * (v * t / (1 - t)) ^ (i - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hi]]
      have hsub : 1 - v * t / (1 - t) = (1 - (1 + v) * t) / (1 - t) := by field_simp [h1t]; ring
      rw [hsub]; field_simp [h1t, h1vt]
  rw [← hasSum_nat_add_iff' i]
  have hfini : ∑ j ∈ Finset.range i,
      (∑ m ∈ Finset.Icc (i + 1) (j + 1),
        (Nat.choose (j - 1) (m - 2) : ℝ) * v ^ (m - 1)) * t ^ (j + 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [Finset.Icc_eq_empty (by omega : ¬ i + 1 ≤ j + 1)]
  rw [hfini, sub_zero]; convert hasSum_diag_sum gE hgE_abs hgE_prod using 1; ext s
  dsimp only [gE]
  rw [Finset.sum_mul, show s + i + 1 = (i + 1) + s by omega, sum_Icc_to_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Finset.mem_range.mp hk
  rw [show s + i - 1 = s - k + (k + i - 1) by omega, show k + (i + 1) - 2 = k + i - 1 by omega,
    show k + (i + 1) - 1 = k + i by omega, show s + i + 2 = k + i + 2 + (s - k) by omega]

private lemma termE_eq_diag (v : ℝ) (n : ℕ) :
    termECoeff v (n + 2) =
      ∑ n' ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 n', (r211Max n' i : ℝ) *
        ∑ m ∈ Finset.Icc (i + 1) (n - n' + 1),
          (Nat.choose (n - n' - 1) (m - 2) : ℝ) * v ^ (m - 1) := by
  let F (m i n' : ℕ) : ℝ :=
    if i ≤ m - 1 ∧ m - 1 ≤ n - n' ∧ i ≤ n' then
      (Nat.choose (n - n' - 1) (m - 2) : ℝ) * (r211Max n' i : ℝ) * v ^ (m - 1) else 0
  have hL : termECoeff v (n + 2) =
      ∑ m ∈ Finset.Icc 2 (n + 1), ∑ i ∈ Finset.Icc 1 n, ∑ n' ∈ Finset.range (n + 1), F m i n' := by
    rw [termECoeff, show n + 2 - 1 = n + 1 by omega]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.mp hm; rw [Finset.sum_mul]
    rw [← sum_Icc_subset_zero (a := 1) (b := m - 1) (c := 1) (d := n) _
      (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun i h1 h2 hnot ↦
        Finset.sum_eq_zero fun _ _ ↦ by dsimp only [F]; simp [show ¬ i ≤ m - 1 by omega]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [Finset.sum_mul, show n + 2 - i - 2 = n - i by omega,
      sum_Icc_rev (n := n) (by omega) (by omega)]
    dsimp only [F]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun n' hn' ↦ by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hn').1
      rw [show n + 2 - (n - n') - 2 = n' by omega]
    ext n'; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  have hR : (∑ n' ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 n', (r211Max n' i : ℝ) *
        ∑ m ∈ Finset.Icc (i + 1) (n - n' + 1),
          (Nat.choose (n - n' - 1) (m - 2) : ℝ) * v ^ (m - 1)) =
      ∑ n' ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 2 (n + 1), F m i n' := by
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    have hn'' := Finset.mem_range.mp hn'
    rw [← sum_Icc_subset_zero (a := 1) (b := n') (c := 1) (d := n) _
      (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun i h1 h2 hnot ↦
        Finset.sum_eq_zero fun _ _ ↦ by dsimp only [F]; simp [show ¬ i ≤ n' by omega]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [Finset.mul_sum]; dsimp only [F]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ by ring
    ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hL, hR]
  calc _ = ∑ m ∈ Finset.Icc 2 (n + 1), ∑ n' ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 n,
          F m i n' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n' ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc 2 (n + 1), ∑ i ∈ Finset.Icc 1 n,
          F m i n' := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma hasSum_termE {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    HasSum (fun n : ℕ ↦ termECoeff v n * t ^ n)
      (v * t ^ 3 / (1 - (1 + v) * t) * R211MaxGF t (v * t / (1 - t))) := by
  have hb := denom_bounds ht hv
  have hv_shift : |v * t / (1 - t)| ≤ 2 := le_of_lt (hb.2.2.2.2.trans (by norm_num))
  let gE : ℕ → ℕ → ℝ := fun n' j ↦
    ∑ i ∈ Finset.Icc 1 n', (r211Max n' i : ℝ) *
      ∑ m ∈ Finset.Icc (i + 1) (j + 1), (Nat.choose (j - 1) (m - 2) : ℝ) * v ^ (m - 1)
  refine hasSum_shift2_diag gE
    (fun i hi ↦ by simp [termECoeff, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ i - 1)])
    (termE_eq_diag v)
    (summable_geom_prod_bound gE (C := 2) (A := 4) (B := 3) (by norm_num) (by norm_num)
      (by linarith) (by linarith) fun n' j ↦ ?_) ?_
  · have hinner_m : ∀ i : ℕ, 1 ≤ i →
        |∑ m ∈ Finset.Icc (i + 1) (j + 1), (Nat.choose (j - 1) (m - 2) : ℝ) * v ^ (m - 1)| ≤
          2 * (3 : ℝ) ^ j := fun i hi ↦ by
      cases j with
      | zero => simp [Finset.Icc_eq_empty (by omega : ¬ i + 1 ≤ 0 + 1)]
      | succ j =>
        calc _ ≤ ∑ m ∈ Finset.Icc (i + 1) (j + 2),
                (Nat.choose j (m - 2) : ℝ) * (2 : ℝ) ^ (m - 1) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg v) hv _) (Nat.cast_nonneg _)
          _ ≤ ∑ m ∈ Finset.Icc 2 (2 + j), (Nat.choose j (m - 2) : ℝ) * (2 : ℝ) ^ (m - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ hm ↦ by
                  have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun _ _ _ ↦ by positivity)
          _ = 2 * (2 + 1 : ℝ) ^ j := by
              rw [sum_Icc_to_range, add_pow, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by
                simp only [Nat.add_sub_cancel, one_pow, mul_one,
                  show r + 2 - 1 = r + 1 by omega, pow_succ']; ring
          _ ≤ 2 * (3 : ℝ) ^ (j + 1) := by
              rw [show (2 + 1 : ℝ) = 3 by norm_num]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) (by norm_num)
    calc |gE n' j|
        ≤ (∑ i ∈ Finset.Icc 1 n', (r211Max n' i : ℝ)) * (2 * (3 : ℝ) ^ j) := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hinner_m i (Finset.mem_Icc.mp hi).1) (Nat.cast_nonneg _)
      _ ≤ (4 : ℝ) ^ n' * (2 * (3 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_r211Max_le_four_pow n') (by positivity)
      _ = 2 * (4 : ℝ) ^ n' * (3 : ℝ) ^ j := by ring
  · have hrow : ∀ n' : ℕ, ∑' j : ℕ, gE n' j * t ^ (n' + j + 2) =
        v * t ^ 3 / (1 - (1 + v) * t) * (rMaxCoeff (v * t / (1 - t)) n' * t ^ n') := fun n' ↦
      (show HasSum (fun j : ℕ ↦ gE n' j * t ^ (n' + j + 2)) _ by
        convert hasSum_sum fun i (hi : i ∈ Finset.Icc 1 n') ↦
          (hasSum_termE_inner ht hv (Finset.mem_Icc.mp hi).1).mul_left ((r211Max n' i : ℝ) * t ^ n')
          using 1
        · ext j; dsimp only [gE]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [show n' + j + 2 = n' + (j + 2) by omega, pow_add]; ring
        · rw [rMaxCoeff, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring).tsum_eq
    simp_rw [hrow]; exact (hasSum_rMaxCoeff ht hv_shift).mul_left _

private lemma termF_eq_diag (v : ℝ) (n : ℕ) :
    termFCoeff v (n + 2) =
      ∑ n' ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 n', (r211Max n' k : ℝ) *
        ∑ m' ∈ Finset.Icc (k + 2) (n - n' - 1), ∑ i ∈ Finset.Icc (k + 1) (m' - 1),
          (r211 (n - n') m' i : ℝ) * v ^ m' := by
  let F (m' i n' k : ℕ) : ℝ :=
    if k + 1 ≤ i ∧ i ≤ m' - 1 ∧ m' ≤ n - n' - 1 ∧ k ≤ n' then
      (r211 (n - n') m' i : ℝ) * (r211Max n' k : ℝ) * v ^ m' else 0
  have hL : termFCoeff v (n + 2) =
      ∑ m' ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, ∑ n' ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.Icc 1 n, F m' i n' k := by
    rw [termFCoeff, sum_Icc_shift_sub (k := 1) (by omega), show n + 2 - 1 - 1 = n by omega]
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    have hm'' := Finset.mem_Icc.mp hm'
    rw [show m' + 1 - 2 = m' - 1 by omega, show m' + 1 - 1 = m' by omega,
      show n + 2 - 3 = n - 1 by omega, Finset.sum_mul]
    rw [← sum_Icc_subset_zero (a := 2) (b := m' - 1) (c := 1) (d := n) _
      (fun _ h1 h2 ↦ ⟨by omega, by omega⟩) fun i h1 h2 hnot ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_Icc.mp hk
          exact ite_eq_right_iff.mpr fun hc ↦ (hnot ⟨by omega, hc.2.1⟩).elim]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    by_cases hmn : m' + 1 ≤ n
    · rw [Finset.sum_mul, sum_Icc_rev (n := n) hmn (by omega), show n - (n - 1) = 1 by omega]
      have h2 : ∑ n' ∈ Finset.Icc 1 (n - (m' + 1)),
          (∑ k ∈ Finset.Icc 1 (min (i - 1) (n + 2 - (n - n') - 2)),
            (r211 (n - n') m' i : ℝ) * (r211Max (n + 2 - (n - n') - 2) k : ℝ)) * v ^ m' =
          ∑ n' ∈ Finset.Icc 1 (n - (m' + 1)), ∑ k ∈ Finset.Icc 1 n, F m' i n' k := by
        refine Finset.sum_congr rfl fun n' hn' ↦ ?_
        have hn'' := Finset.mem_Icc.mp hn'
        rw [Finset.sum_mul, show n + 2 - (n - n') - 2 = n' by omega]
        dsimp only [F]; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [h2]
      refine Finset.sum_subset
        (fun _ hn' ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn'; omega))
        (fun _ hn' hnot ↦ Finset.sum_eq_zero fun _ hk ↦ by
          have := Finset.mem_range.mp hn'; have := Finset.mem_Icc.mp hk
          exact ite_eq_right_iff.mpr fun _ ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim)
    · rw [Finset.Icc_eq_empty (by omega : ¬ m' + 1 ≤ n - 1), Finset.sum_empty, zero_mul]
      symm; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun _ ↦ by omega
  have hR : (∑ n' ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 n', (r211Max n' k : ℝ) *
        ∑ m' ∈ Finset.Icc (k + 2) (n - n' - 1), ∑ i ∈ Finset.Icc (k + 1) (m' - 1),
          (r211 (n - n') m' i : ℝ) * v ^ m') =
      ∑ n' ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.Icc 1 n, F m' i n' k := by
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    have hn'' := Finset.mem_range.mp hn'
    rw [← sum_Icc_subset_zero (a := 1) (b := n') (c := 1) (d := n) _
      (fun _ h1 h2 ↦ ⟨h1, by omega⟩) fun k h1 h2 hnot ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          dsimp only [F]; simp [show ¬ k ≤ n' by omega]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk; rw [Finset.mul_sum]
    rw [← sum_Icc_subset_zero (a := k + 2) (b := n - n' - 1) (c := 1) (d := n) _
      (fun _ h1 h2 ↦ ⟨by omega, by omega⟩) fun m' h1 h2 hnot ↦
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun hc ↦ (hnot ⟨by omega, hc.2.2.1⟩).elim]
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    have hm'' := Finset.mem_Icc.mp hm'
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ by ring
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hL, hR]
  calc _ = ∑ m' ∈ Finset.Icc 1 n, ∑ n' ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 n, F m' i n' k := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n' ∈ Finset.range (n + 1), ∑ m' ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 n, F m' i n' k := Finset.sum_comm
    _ = ∑ n' ∈ Finset.range (n + 1), ∑ m' ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          ∑ i ∈ Finset.Icc 1 n, F m' i n' k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma hasSum_termF {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    HasSum (fun n : ℕ ↦ termFCoeff v n * t ^ n)
      (v ^ 2 * t ^ 3 / (1 - t) * R211GF t v 1 * R211MaxGF t (v * t / (1 - t))) := by
  have hb := denom_bounds ht hv; have h1t : 1 - t ≠ 0 := ne_of_gt hb.1
  have hv_shift : |v * t / (1 - t)| ≤ 2 := le_of_lt (hb.2.2.2.2.trans (by norm_num))
  let gF : ℕ → ℕ → ℝ := fun n' j ↦
    ∑ k ∈ Finset.Icc 1 n', (r211Max n' k : ℝ) *
      ∑ m ∈ Finset.Icc (k + 2) (j - 1), ∑ i ∈ Finset.Icc (k + 1) (m - 1),
        (r211 j m i : ℝ) * v ^ m
  refine hasSum_shift2_diag gF
    (fun i hi ↦ by simp [termFCoeff, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ i - 1)])
    (termF_eq_diag v)
    (summable_geom_prod_bound gF (C := 1) (A := 4) (B := 8) (by norm_num) (by norm_num)
      (by linarith) (by linarith) fun n' j ↦ ?_) ?_
  · rw [one_mul]
    have hinner_j : ∀ k : ℕ,
        |∑ m ∈ Finset.Icc (k + 2) (j - 1), ∑ i ∈ Finset.Icc (k + 1) (m - 1),
          (r211 j m i : ℝ) * v ^ m| ≤ (8 : ℝ) ^ j := fun k ↦ by
      calc _ ≤ ∑ m ∈ Finset.Icc (k + 2) (j - 1), ∑ i ∈ Finset.Icc (k + 1) (m - 1),
                (r211 j m i : ℝ) * (2 : ℝ) ^ j := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hm ↦ ?_)
            have := Finset.mem_Icc.mp hm
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (abs_pow_le_two_pow hv (by omega)) (Nat.cast_nonneg _)
        _ ≤ ∑ m ∈ Finset.Icc 2 (j - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
              (r211 j m i : ℝ) * (2 : ℝ) ^ j :=
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hm ↦ by
                have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ hi ↦ by
                  have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
                (fun _ _ _ ↦ by positivity))
        _ = (∑ m ∈ Finset.Icc 2 (j - 1), ∑ i ∈ Finset.Icc 1 (m - 1), (r211 j m i : ℝ)) *
              (2 : ℝ) ^ j := by simp_rw [← Finset.sum_mul]
        _ ≤ (4 : ℝ) ^ j * (2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast sum_r211_double_le_four_pow j) (by positivity)
        _ = (8 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    calc |gF n' j|
        ≤ (∑ k ∈ Finset.Icc 1 n', (r211Max n' k : ℝ)) * (8 : ℝ) ^ j := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hinner_j k) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast sum_r211Max_le_four_pow n') (by positivity)
  · have hinner_shift : ∀ k : ℕ, 1 ≤ k →
        HasSum
          (fun j : ℕ ↦ (∑ m ∈ Finset.Icc (k + 2) (j - 1), ∑ i ∈ Finset.Icc (k + 1) (m - 1),
            (r211 j m i : ℝ) * v ^ m) * t ^ (j + 2))
          (v ^ 2 * t ^ 3 / (1 - t) * R211GF t v 1 * (v * t / (1 - t)) ^ (k - 1)) := fun k hk ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [← hasSum_nat_add_iff' (r + 1)]
      have hfink : ∑ j ∈ Finset.range (r + 1),
          (∑ m ∈ Finset.Icc (r + 1 + 2) (j - 1), ∑ i ∈ Finset.Icc (r + 1 + 1) (m - 1),
            (r211 j m i : ℝ) * v ^ m) * t ^ (j + 2) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_range.mp hj
          simp [Finset.Icc_eq_empty (by omega : ¬ r + 1 + 2 ≤ j - 1)]
      rw [hfink, sub_zero]
      convert (hasSum_rShiftCoeff (r + 1) ht hv).mul_left (v ^ (r + 2) * t ^ (r + 3)) using 1
      · ext j'
        rw [rShiftCoeff, show j' + (r + 1) - 1 = j' + r by omega,
          sum_Icc_shift_sub (k := r + 1) (by omega),
          show r + 1 + 2 - (r + 1) = 2 by omega, show j' + r - (r + 1) = j' - 1 by omega]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        have hm'' := Finset.mem_Icc.mp hm'
        rw [sum_Icc_shift_sub (k := r + 1) (by omega),
          show r + 1 + 1 - (r + 1) = 1 by omega, show m' + (r + 1) - 1 - (r + 1) = m' - 1 by omega]
        refine Finset.sum_congr rfl fun _ _ ↦ by
          rw [show v ^ (m' + (r + 1)) = v ^ (r + 2) * v ^ (m' - 1) by
              rw [← pow_add]; congr 1; omega,
            show t ^ (j' + (r + 1) + 2) = t ^ (r + 3) * t ^ j' by
              rw [← pow_add]; congr 1; omega]
          ring
      · rw [show r + 1 - 1 = r by omega, div_pow, mul_pow, pow_succ, pow_add v r 2, pow_add t r 3]
        field_simp [h1t]; ring
    have hrow : ∀ n' : ℕ, ∑' j : ℕ, gF n' j * t ^ (n' + j + 2) =
        v ^ 2 * t ^ 3 / (1 - t) * R211GF t v 1 * (rMaxCoeff (v * t / (1 - t)) n' * t ^ n') :=
      fun n' ↦ (show HasSum (fun j : ℕ ↦ gF n' j * t ^ (n' + j + 2)) _ by
        convert hasSum_sum fun k (hk : k ∈ Finset.Icc 1 n') ↦
          (hinner_shift k (Finset.mem_Icc.mp hk).1).mul_left ((r211Max n' k : ℝ) * t ^ n') using 1
        · ext j; dsimp only [gF]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [show n' + j + 2 = n' + (j + 2) by omega, pow_add]; ring
        · rw [rMaxCoeff, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring).tsum_eq
    simp_rw [hrow]; exact (hasSum_rMaxCoeff ht hv_shift).mul_left _

/-- Intermediate functional equation relating `R(t; v, u)` and `R(t; v)`. -/
private lemma R211GF_func_eq_aux {t v u : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) (hu : |u| ≤ 2) :
    R211GF t v u =
      v * u * t / (1 - t) * R211GF t v u + t * R211GF t v 0 + v * t ^ 2 * R211MaxGF t v +
        v * t ^ 3 / (1 - 2 * t) * (R211MaxGF t v - R211MaxGF t (v * t / (1 - t))) +
        v * t ^ 3 / (1 - (1 + v) * t) * R211MaxGF t (v * t / (1 - t)) +
        v ^ 2 * t ^ 3 / (1 - t) * R211GF t v 1 * R211MaxGF t (v * t / (1 - t)) := by
  have hB : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else rCoeff v 0 (n - 1)) * t ^ n)
      (t * R211GF t v 0) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
    convert (hasSum_rCoeff ht hv (by norm_num : |(0 : ℝ)| ≤ 2)).mul_left t using 1; ext n
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pow_succ']; ring
  have hC : HasSum (fun n : ℕ ↦ (if n < 2 then 0 else v * rMaxCoeff v (n - 2)) * t ^ n)
      (v * t ^ 2 * R211MaxGF t v) := by
    rw [← hasSum_nat_add_iff' 2]
    have hfin : ∑ i ∈ Finset.range 2, (if i < 2 then 0 else v * rMaxCoeff v (i - 2)) * t ^ i = 0 :=
      Finset.sum_eq_zero fun _ hi ↦ by
        rw [ite_eq_left_iff.mpr fun _ ↦ by have := Finset.mem_range.mp hi; omega, zero_mul]
    rw [hfin, sub_zero]
    convert (hasSum_rMaxCoeff ht hv).mul_left (v * t ^ 2) using 1; ext n
    rw [ite_eq_right_iff.mpr fun _ ↦ by omega, Nat.add_sub_cancel, pow_add]; ring
  have hsum := (((((hasSum_termA ht hv hu).add hB).add hC).add (hasSum_termD ht hv)).add
    (hasSum_termE ht hv)).add (hasSum_termF ht hv)
  refine (hasSum_rCoeff ht hv hu).unique ?_
  convert hsum using 1; ext n; rw [rCoeff_split_rec v u n]; ring

/-- Functional equation for `R(t; v, u)` on `|t| < 1 / 16`, `|v| ≤ 2`, `|u| ≤ 2`. -/
theorem R211GF_func_eq {t v u : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) (hu : |u| ≤ 2) :
    (1 - v * u * t / (1 - t)) * R211GF t v u =
      v * t ^ 3 * (1 - t) / ((1 - (1 + v) * t) * ((1 - t) ^ 2 - v * t ^ 2)) +
        v ^ 2 * t ^ 3 / (1 - t) * R211GF t v 1 * R211GF t (v * t / (1 - t)) 1 -
        v * t ^ 2 * (v * t ^ 3 - (1 - t) ^ 3) / ((1 - 2 * t) * ((1 - t) ^ 2 - v * t ^ 2)) *
          R211GF t v 1 -
        v * (1 - v) * t ^ 4 / ((1 - 2 * t) * (1 - (1 + v) * t)) *
          R211GF t (v * t / (1 - t)) 1 +
        t * R211GF t v 0 := by
  have hb := denom_bounds ht hv
  have h1t : 1 - t ≠ 0 := ne_of_gt hb.1; have h2t : 1 - 2 * t ≠ 0 := ne_of_gt hb.2.1
  have h1vt : 1 - (1 + v) * t ≠ 0 := ne_of_gt hb.2.2.1
  have hq : (1 - t) ^ 2 - v * t ^ 2 ≠ 0 := ne_of_gt hb.2.2.2.1
  have hv_shift : |v * t / (1 - t)| ≤ 2 := le_of_lt (hb.2.2.2.2.trans (by norm_num))
  have haux := R211GF_func_eq_aux ht hv hu
  have hRv := R211MaxGF_eq_add_R211GF ht hv
  have hRvs := R211MaxGF_eq_add_R211GF ht hv_shift
  have hvs_denom : 1 - (1 + v * t / (1 - t)) * t = ((1 - t) ^ 2 - v * t ^ 2) / (1 - t) := by
    field_simp [h1t]; ring
  rw [hvs_denom, div_div_eq_mul_div] at hRvs
  rw [hRv, hRvs] at haux
  set R1 : ℝ := R211GF t v 1; set R2 : ℝ := R211GF t (v * t / (1 - t)) 1
  set R0 : ℝ := R211GF t v 0; set Ru : ℝ := R211GF t v u
  have hsub : (1 - v * u * t / (1 - t)) * Ru =
      t * R0 + v * t ^ 2 * (t / (1 - (1 + v) * t) + R1) +
        v * t ^ 3 / (1 - 2 * t) *
          (t / (1 - (1 + v) * t) + R1 - (t * (1 - t) / ((1 - t) ^ 2 - v * t ^ 2) + R2)) +
        v * t ^ 3 / (1 - (1 + v) * t) * (t * (1 - t) / ((1 - t) ^ 2 - v * t ^ 2) + R2) +
        v ^ 2 * t ^ 3 / (1 - t) * R1 * (t * (1 - t) / ((1 - t) ^ 2 - v * t ^ 2) + R2) := by
    linarith [haux]
  rw [hsub]
  set d1 : ℝ := 1 - t; set d2 : ℝ := 1 - 2 * t
  set d3 : ℝ := 1 - (1 + v) * t; set d4 : ℝ := d1 ^ 2 - v * t ^ 2
  have hd1 : d1 ≠ 0 := h1t; have hd2 : d2 ≠ 0 := h2t
  have hd3 : d3 ≠ 0 := h1vt; have hd4 : d4 ≠ 0 := hq
  field_simp [hd1, hd2, hd3, hd4]; dsimp only [d4, d3, d2, d1]; ring

/-! ### Theorem 3.21 (`\label{21-1th}`, `\eqref{21-1the1}`): continued-fraction equation -/

/-- Functional equation obtained by eliminating `R(t; v, 0)`. -/
private lemma R211GF_func_eq_no_zero {t v u : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2)
    (hu : |u| ≤ 2) :
    (1 - v * u * t / (1 - t)) * R211GF t v u =
      v * t ^ 3 / ((1 - (1 + v) * t) * ((1 - t) ^ 2 - v * t ^ 2)) +
        v ^ 2 * t ^ 3 / (1 - t) ^ 2 * R211GF t v 1 * R211GF t (v * t / (1 - t)) 1 -
        v * t ^ 2 * (v * t ^ 3 - (1 - t) ^ 3) /
            ((1 - t) * (1 - 2 * t) * ((1 - t) ^ 2 - v * t ^ 2)) * R211GF t v 1 -
        v * (1 - v) * t ^ 4 / ((1 - t) * (1 - 2 * t) * (1 - (1 + v) * t)) *
          R211GF t (v * t / (1 - t)) 1 := by
  have hb := denom_bounds ht hv
  have h1t : 1 - t ≠ 0 := ne_of_gt hb.1; have h2t : 1 - 2 * t ≠ 0 := ne_of_gt hb.2.1
  have h1vt : 1 - (1 + v) * t ≠ 0 := ne_of_gt hb.2.2.1
  have hq : (1 - t) ^ 2 - v * t ^ 2 ≠ 0 := ne_of_gt hb.2.2.2.1
  have hu_eq := R211GF_func_eq ht hv hu
  have h0_eq := R211GF_func_eq ht hv (by norm_num : |(0 : ℝ)| ≤ 2)
  simp only [mul_zero, zero_mul, zero_div, sub_zero, one_mul] at h0_eq
  set R1 : ℝ := R211GF t v 1; set R2 : ℝ := R211GF t (v * t / (1 - t)) 1
  set R0 : ℝ := R211GF t v 0
  set d1 : ℝ := 1 - t; set d2 : ℝ := 1 - 2 * t
  set d3 : ℝ := 1 - (1 + v) * t; set d4 : ℝ := d1 ^ 2 - v * t ^ 2
  have hd1 : d1 ≠ 0 := h1t; have hd2 : d2 ≠ 0 := h2t
  have hd3 : d3 ≠ 0 := h1vt; have hd4 : d4 ≠ 0 := hq
  have hR0 : R0 =
      (v * t ^ 3 * d1 / (d3 * d4) + v ^ 2 * t ^ 3 / d1 * R1 * R2 -
        v * t ^ 2 * (v * t ^ 3 - d1 ^ 3) / (d2 * d4) * R1 -
        v * (1 - v) * t ^ 4 / (d2 * d3) * R2) / d1 := by
    rw [eq_div_iff hd1]; linarith [h0_eq]
  rw [hR0] at hu_eq; rw [hu_eq]
  field_simp [hd1, hd2, hd3, hd4]; ring

/-- Continued-fraction functional equation for `R(t; v)` on `|t| < 1 / 16` and `|v| ≤ 2`. -/
theorem R211MaxGF_eq_contFrac {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    R211MaxGF t v =
      t / (v * (1 - 2 * t) -
        (1 - t) ^ 2 * (v * t ^ 2 - (1 - v) * (1 - 2 * t)) /
          ((1 - t) * (1 - 2 * t) - v * t ^ 3 * R211MaxGF t (v * t / (1 - t)))) := by
  have hb := denom_bounds ht hv
  have h1t : 1 - t ≠ 0 := ne_of_gt hb.1; have h2t : 1 - 2 * t ≠ 0 := ne_of_gt hb.2.1
  have h1vt : 1 - (1 + v) * t ≠ 0 := ne_of_gt hb.2.2.1
  have hq : (1 - t) ^ 2 - v * t ^ 2 ≠ 0 := ne_of_gt hb.2.2.2.1
  have hv_shift : |v * t / (1 - t)| ≤ 2 := le_of_lt (hb.2.2.2.2.trans (by norm_num))
  have hRvs_le : |R211MaxGF t (v * t / (1 - t))| ≤ 1 := abs_R211MaxGF_le_one ht hv_shift
  have ht' := abs_lt.mp ht; have hv' := abs_le.mp hv
  set Rv : ℝ := R211MaxGF t v; set Rvs : ℝ := R211MaxGF t (v * t / (1 - t))
  set Din : ℝ := (1 - t) * (1 - 2 * t) - v * t ^ 3 * Rvs
  set DoutDin : ℝ := v * (1 - 2 * t) * Din - (1 - t) ^ 2 * (v * t ^ 2 - (1 - v) * (1 - 2 * t))
  have ht3 : |t| ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) (le_of_lt ht) 3
  have h12 : (15 / 16 : ℝ) * (7 / 8) < (1 - t) * (1 - 2 * t) := by
    have : (15 / 16 : ℝ) < 1 - t := by linarith
    have : (7 / 8 : ℝ) < 1 - 2 * t := by linarith
    nlinarith
  have hDin_pos : 0 < Din := by
    have hrem : |v * t ^ 3 * Rvs| ≤ 2 * (1 / 16 : ℝ) ^ 3 := by
      rw [abs_mul, abs_mul, abs_pow]
      calc _ ≤ |v| * |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left hRvs_le (by positivity)
        _ ≤ 2 * (1 / 16 : ℝ) ^ 3 := by
            rw [mul_one]; exact mul_le_mul hv ht3 (by positivity) (by norm_num)
    linarith [(abs_le.mp hrem).2]
  have hDoutDin_pos : 0 < DoutDin := by
    rw [show DoutDin = (1 - t) * (1 - 2 * t) * (1 - (1 + v) * t) - v * t ^ 2 * (1 - t) ^ 2 -
        v ^ 2 * t ^ 3 * (1 - 2 * t) * Rvs by dsimp only [DoutDin, Din]; ring]
    have h3 : (13 / 16 : ℝ) < 1 - (1 + v) * t := by
      have hvt : |(1 + v) * t| ≤ 3 * |t| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_add_le 1 v).trans (by norm_num; linarith)) (abs_nonneg t)
      linarith [(abs_le.mp hvt).2]
    have hmain : (15 / 16 : ℝ) * (7 / 8) * (13 / 16) <
        (1 - t) * (1 - 2 * t) * (1 - (1 + v) * t) := by nlinarith
    have hterm1 : v * t ^ 2 * (1 - t) ^ 2 ≤ 2 * (1 / 16 : ℝ) ^ 2 * (17 / 16 : ℝ) ^ 2 := by
      have ht2 : t ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
      have h1t2 : (1 - t) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 := by nlinarith
      have hprod : t ^ 2 * (1 - t) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 * (17 / 16 : ℝ) ^ 2 :=
        mul_le_mul ht2 h1t2 (sq_nonneg _) (by positivity)
      calc v * t ^ 2 * (1 - t) ^ 2 = v * (t ^ 2 * (1 - t) ^ 2) := by ring
        _ ≤ 2 * (t ^ 2 * (1 - t) ^ 2) := mul_le_mul_of_nonneg_right hv'.2 (by positivity)
        _ ≤ _ := by linarith
    have hterm2 : |v ^ 2 * t ^ 3 * (1 - 2 * t) * Rvs| ≤ 4 * (1 / 16 : ℝ) ^ 3 * (9 / 8 : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hb.2.1]
      have hv2 : |v| ^ 2 ≤ 4 := by nlinarith [abs_nonneg v]
      have h2t_nn : 0 ≤ 1 - 2 * t := le_of_lt hb.2.1
      calc _ ≤ |v| ^ 2 * |t| ^ 3 * (1 - 2 * t) * 1 :=
            mul_le_mul_of_nonneg_left hRvs_le (by positivity)
        _ ≤ 4 * (1 / 16 : ℝ) ^ 3 * (9 / 8 : ℝ) := by
            rw [mul_one]
            exact mul_le_mul (mul_le_mul hv2 ht3 (by positivity) (by norm_num)) (by linarith)
              h2t_nn (by positivity)
    linarith [(abs_le.mp hterm2).2]
  have hDin_ne : Din ≠ 0 := ne_of_gt hDin_pos
  have hDoutDin_ne : DoutDin ≠ 0 := ne_of_gt hDoutDin_pos
  have hDout_eq :
      v * (1 - 2 * t) - (1 - t) ^ 2 * (v * t ^ 2 - (1 - v) * (1 - 2 * t)) / Din =
        DoutDin / Din := by dsimp only [DoutDin]; field_simp [hDin_ne]
  rw [hDout_eq, div_div_eq_mul_div, eq_div_iff hDoutDin_ne]
  have h1 := R211GF_func_eq_no_zero ht hv (by norm_num : |(1 : ℝ)| ≤ 2)
  have hRv_eq : R211GF t v 1 = Rv - t / (1 - (1 + v) * t) := by
    linarith [R211MaxGF_eq_add_R211GF ht hv]
  have hRvs_eq :
      R211GF t (v * t / (1 - t)) 1 = Rvs - t * (1 - t) / ((1 - t) ^ 2 - v * t ^ 2) := by
    have h := R211MaxGF_eq_add_R211GF ht hv_shift
    have hvs_denom : 1 - (1 + v * t / (1 - t)) * t = ((1 - t) ^ 2 - v * t ^ 2) / (1 - t) := by
      field_simp [h1t]; ring
    rw [hvs_denom, div_div_eq_mul_div] at h; linarith
  rw [hRv_eq, hRvs_eq] at h1
  set d1 : ℝ := 1 - t; set d2 : ℝ := 1 - 2 * t
  set d3 : ℝ := 1 - (1 + v) * t; set d4 : ℝ := d1 ^ 2 - v * t ^ 2
  have hd1 : d1 ≠ 0 := h1t; have hd2 : d2 ≠ 0 := h2t
  have hd3 : d3 ≠ 0 := h1vt; have hd4 : d4 ≠ 0 := hq
  set expr : ℝ :=
    (1 - v * 1 * t / d1) * (Rv - t / d3) -
      (v * t ^ 3 / (d3 * d4) +
        v ^ 2 * t ^ 3 / d1 ^ 2 * (Rv - t / d3) * (Rvs - t * d1 / d4) -
        v * t ^ 2 * (v * t ^ 3 - d1 ^ 3) / (d1 * d2 * d4) * (Rv - t / d3) -
        v * (1 - v) * t ^ 4 / (d1 * d2 * d3) * (Rvs - t * d1 / d4))
  have hdiff : expr = 0 := sub_eq_zero.mpr h1
  have hscale : d1 ^ 2 * d2 * expr = Rv * DoutDin - t * Din := by
    dsimp only [expr]; field_simp [hd1, hd2, hd3, hd4]
    dsimp only [DoutDin, Din, d4, d3, d2, d1]; ring
  rw [hdiff, mul_zero] at hscale; linarith

/-- Specialization of `R(t; v)` at `v = 1` gives `∑_{n ≥ 1} c_n(21-1) t^n`. -/
theorem R211MaxGF_one_eq (t : ℝ) :
    R211MaxGF t 1 = ∑' n : ℕ, (c21 2 1 1 (n + 1) : ℝ) * t ^ (n + 1) := by
  rw [R211MaxGF_def]; congr 1; ext n; congr 1
  simp only [one_pow, mul_one]
  exact_mod_cast (c21_211_eq_sum_r211Max (Nat.succ_pos n)).symm

/-- `HasSum` specialization of `R(t; 1)` to `∑_{n ≥ 1} c_n(21-1) t^n` for `|t| < 1 / 4`. -/
theorem hasSum_R211MaxGF_one {t : ℝ} (ht : |t| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (c21 2 1 1 (n + 1) : ℝ) * t ^ (n + 1)) (R211MaxGF t 1) := by
  have h := hasSum_catalanAvoid21Series_real 2 1 1 ht
  rw [R211MaxGF_one_eq, h.tsum_eq]; exact h

/-- Analytic agreement `R(t; 1) = evalAt (catalanAvoid21Series ℚ 2 1 1) t` for `|t| < 1 / 4`. -/
theorem R211MaxGF_one_eq_evalAt {t : ℝ} (ht : |t| < 1 / 4) :
    R211MaxGF t 1 = evalAt (catalanAvoid21Series ℚ 2 1 1) t :=
  (hasSum_R211MaxGF_one ht).unique (hasSum_catalanAvoid21Series_real 2 1 1 ht)

end Papers.arxiv_2405_12435
