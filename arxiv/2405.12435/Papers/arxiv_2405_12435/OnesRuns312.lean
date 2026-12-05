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

public import PaperLib.Combinatorics.Enumerative.BoundedDyck.Chebyshev
public import Papers.arxiv_2405_12435.OnesRuns312Rec

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Functional Equation and Chebyshev Generating Function for `31-2`

This module formalizes the trivariate functional equation and Chebyshev `U` generating function
for the `31-2` vincular pattern in Section 3.3 of Toufik Mansour and Mark Shattuck, *"Avoidance
of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`), proved under standard Lean axioms:

- **Trivariate functional equation** (`w312Trivar_eq`): functional equation for `w(t; x, y)` on
  `|t| < 1 / 16`, `|x| ≤ 3 / 2`, `|y| ≤ 3 / 2`.
- **Chebyshev `U` generating function** (`chebyshevArg312`, `alphaSeries`, `betaSeries`,
  `hasSum_catalanAvoid21Series_312`, `c21_312_real_gf_eq_chebyshevU`,
  `tsum_c21_312_eq_chebyshevU`): formal power series expansion in `ℚ⟦X⟧` and convergent real
  Chebyshev `U` generating function for `c_n(31-2)` on `t ∈ (0, 1 / 4)`.

## Source correspondence

- `main.tex`, Section 3.3 (lines 756–802): Lemma 3.11 and Theorem 3.12.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology Topology

private lemma summable_and_tsum_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ b ∈ s, Summable (f b)) : Summable (fun j : ℕ ↦ ∑ b ∈ s, f b j) ∧
      (∑' j : ℕ, ∑ b ∈ s, f b j) = ∑ b ∈ s, ∑' j : ℕ, f b j := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    obtain ⟨hs, he⟩ := ih fun b hb ↦ hf b (mem_insert_of_mem hb)
    have ha' := hf a (mem_insert_self a s); simp_rw [sum_insert ha]
    exact ⟨ha'.add hs, by rw [ha'.tsum_add hs, he]⟩

private lemma tsum_antidiagonal_eq {H : ℕ → ℕ → ℝ} (hn : Summable fun p : ℕ × ℕ ↦ ‖H p.1 p.2‖) :
    Summable (fun k : ℕ ↦ ∑ ij ∈ antidiagonal k, H ij.1 ij.2) ∧
      (∑' k : ℕ, ∑ ij ∈ antidiagonal k, H ij.1 ij.2) = (∑' i : ℕ, ∑' j : ℕ, H i j) ∧
      (∑' k : ℕ, ∑ ij ∈ antidiagonal k, H ij.1 ij.2) = (∑' j : ℕ, ∑' i : ℕ, H i j) := by
  have hp := hn.of_norm
  let e : (Σ k : ℕ, {x : ℕ × ℕ // x ∈ antidiagonal k}) ≃ ℕ × ℕ :=
    ⟨fun p ↦ p.2.1, fun xy ↦ ⟨xy.1 + xy.2, ⟨xy, mem_antidiagonal.mpr rfl⟩⟩,
      fun ⟨_, ⟨_, h⟩⟩ ↦ by cases mem_antidiagonal.mp h; rfl, fun _ ↦ rfl⟩
  have hs := e.summable_iff.mpr hp
  have hf : (fun k : ℕ ↦ ∑' x : {x : ℕ × ℕ // x ∈ antidiagonal k}, H x.1.1 x.1.2) =
      fun k : ℕ ↦ ∑ ij ∈ antidiagonal k, H ij.1 ij.2 := funext fun k ↦ by
    rw [tsum_fintype, ← sum_coe_sort (antidiagonal k) fun ij ↦ H ij.1 ij.2]
  have heq : (∑' k : ℕ, ∑ ij ∈ antidiagonal k, H ij.1 ij.2) = ∑' p : ℕ × ℕ, H p.1 p.2 := by
    rw [← hf]; exact hs.tsum_sigma.symm.trans (e.tsum_eq fun p : ℕ × ℕ ↦ H p.1 p.2)
  exact ⟨hf ▸ hs.sigma, heq.trans hp.tsum_prod, heq.trans
    (((Equiv.prodComm ℕ ℕ).tsum_eq fun p : ℕ × ℕ ↦ H p.1 p.2).symm.trans hp.prod_symm.tsum_prod)⟩

private lemma tsum_choose_pow_of_abs_lt_one (r : ℕ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ ‖(Nat.choose n r : ℝ) * z ^ n‖) ∧
      (∑' n : ℕ, (Nat.choose n r : ℝ) * z ^ n) = z ^ r / (1 - z) ^ (r + 1) := by
  have hs := fun (w : ℝ) (hw : |w| < 1) ↦ by
    have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one r (by rwa [Real.norm_eq_abs])).mul_left
      (w ^ r)
    have h2 : HasSum (fun m : ℕ ↦ (Nat.choose (m + r) r : ℝ) * w ^ (m + r))
        (w ^ r / (1 - w) ^ (r + 1)) := by
      convert h1 using 1 <;> [ext m; skip] <;> [rw [pow_add]; skip] <;> ring
    have h3 := (_root_.hasSum_nat_add_iff (f := fun n : ℕ ↦ (Nat.choose n r : ℝ) * w ^ n) r).mp h2
    rwa [sum_eq_zero fun m hm ↦ by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hm)],
      add_zero] at h3
  exact ⟨(hs |z| (by simpa using hz)).summable.congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow], (hs z hz).tsum_eq⟩

private lemma w312_domain_bounds {t x y : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2)
    (hy : |y| ≤ 3 / 2) : 0 < 1 - t ∧ 0 < 1 - x * t ∧ 0 < 1 + x * (y - 1) * t ∧
      0 < 1 - (x + 1) * t - x * (y - 1) * t ^ 2 ∧ |x * t| < 1 ∧
      |x * t * (1 + (y - 1) * t) / (1 - t)| < 1 := by
  have ht_b := abs_lt.mp ht; have hx_b := abs_le.mp hx; have hy_b := abs_le.mp hy
  have hy1 : |y - 1| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx1 : |x + 1| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxt : |x * t| ≤ 3 / 32 :=
    abs_mul x t ▸ (mul_le_mul hx ht.le (abs_nonneg t) (by norm_num)).trans_eq (by norm_num)
  have hxyt : |x * (y - 1) * t| ≤ 15 / 64 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hx hy1 (abs_nonneg _) (by norm_num)) ht.le (abs_nonneg t)
      (by norm_num)).trans_eq (by norm_num)
  have h1t : 0 < 1 - t := by linarith
  have h1 : |(x + 1) * t| ≤ 5 / 32 :=
    abs_mul (x + 1) t ▸ (mul_le_mul hx1 ht.le (abs_nonneg t) (by norm_num)).trans_eq (by norm_num)
  have h2 : |x * (y - 1) * t ^ 2| ≤ 15 / 1024 := by
    rw [sq, ← mul_assoc, abs_mul]
    exact (mul_le_mul hxyt ht.le (abs_nonneg t) (by norm_num)).trans_eq (by norm_num)
  have hy1t : |(y - 1) * t| ≤ 5 / 32 :=
    abs_mul (y - 1) t ▸ (mul_le_mul hy1 ht.le (abs_nonneg t) (by norm_num)).trans_eq (by norm_num)
  have h1y : |1 + (y - 1) * t| ≤ 37 / 32 :=
    (abs_add_le 1 ((y - 1) * t)).trans (by rw [abs_one]; linarith)
  refine ⟨h1t, by linarith [(abs_le.mp hxt).2], by linarith [(abs_le.mp hxyt).1],
    by linarith [(abs_le.mp h1).2, (abs_le.mp h2).2], by linarith, ?_⟩
  rw [abs_div, abs_of_pos h1t, div_lt_one h1t, abs_mul]
  linarith [mul_le_mul hxt h1y (abs_nonneg _) (by norm_num)]

private lemma w312_rec_from_two (k a b : ℕ) (ha : a ∈ Icc 1 (k + 1)) (hb : b ∈ Icc 1 a) :
    w312 (k + 2) a b = Nat.choose (a - 1) (b - 1) * Nat.choose (k + 2 - a) (b - 1) +
      ∑ c ∈ Icc 1 (k + 1 - a), ∑ d ∈ Icc 1 c,
        w312 (k + 2 - a) c d * Nat.choose (a - 1) (b - 1) * Nat.choose (c - d + 1) (b - 1) := by
  rw [mem_Icc] at ha hb; cases k with
  | zero => obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := ⟨by omega, by omega⟩; simp [w312_two_one_one]
  | succ m => simpa [show m + 3 - a - 1 = m + 2 - a by omega] using
      w312_rec (n := m + 3) (by omega) hb.1 hb.2 (by omega)

private noncomputable def w312H1 (t x y : ℝ) (i j : ℕ) : ℝ :=
  (∑ b ∈ range (i + 1), (Nat.choose i b : ℝ) * (Nat.choose (j + 1) b : ℝ) * y ^ b) *
    x ^ i * t ^ (i + 1) * t ^ (j + 1)

private noncomputable def w312H2 (t x y : ℝ) (i j : ℕ) : ℝ :=
  (∑ b ∈ range (i + 1), ∑ c ∈ Icc 1 j, ∑ d ∈ Icc 1 c,
    (w312 (j + 1) c d : ℝ) * (Nat.choose i b : ℝ) * (Nat.choose (c - d + 1) b : ℝ) * y ^ b) *
    x ^ i * t ^ (i + 1) * t ^ (j + 1)

private lemma summable_norm_w312_kernel {t x y C R : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2)
    (hy : |y| ≤ 3 / 2) (hC : 0 ≤ C) (hR : 0 ≤ R) (hRt : R * |t| < 1) {F : ℕ → ℕ → ℝ}
    (hF : ∀ i j : ℕ, |F i j| ≤
      (∑ b ∈ range (i + 1), (Nat.choose i b : ℝ) * |y| ^ b * (C * R ^ j)) *
        |x| ^ i * |t| ^ (i + 1) * |t| ^ (j + 1)) : Summable fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖ := by
  have hm1 : Summable fun i : ℕ ↦ C * |t| ^ 2 * ((15 / 4 : ℝ) * |t|) ^ i :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (hm1.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) hRt)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  rw [Real.norm_eq_abs]
  have hbin : ∑ b ∈ range (p.1 + 1), (Nat.choose p.1 b : ℝ) * |y| ^ b ≤ (5 / 2 : ℝ) ^ p.1 := by
    have : ∑ b ∈ range (p.1 + 1), (Nat.choose p.1 b : ℝ) * |y| ^ b = (|y| + 1) ^ p.1 := by
      rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by ring
    exact this ▸ pow_le_pow_left₀ (by positivity) (by linarith) p.1
  have hb : ∑ b ∈ range (p.1 + 1), (Nat.choose p.1 b : ℝ) * |y| ^ b * (C * R ^ p.2) ≤
      (5 / 2 : ℝ) ^ p.1 * (C * R ^ p.2) := by
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hbin (by positivity)
  have hxp : |x| ^ p.1 ≤ (3 / 2 : ℝ) ^ p.1 := pow_le_pow_left₀ (abs_nonneg x) hx p.1
  have hple : (∑ b ∈ range (p.1 + 1), (Nat.choose p.1 b : ℝ) * |y| ^ b * (C * R ^ p.2)) *
      |x| ^ p.1 * |t| ^ (p.1 + 1) * |t| ^ (p.2 + 1) ≤ (5 / 2 : ℝ) ^ p.1 * (C * R ^ p.2) *
        (3 / 2 : ℝ) ^ p.1 * |t| ^ (p.1 + 1) * |t| ^ (p.2 + 1) := by gcongr
  refine ((hF p.1 p.2).trans hple).trans_eq ?_
  rw [pow_succ |t| p.1, pow_succ |t| p.2, mul_pow (15 / 4 : ℝ) |t| p.1, mul_pow R |t| p.2,
    show (15 / 4 : ℝ) ^ p.1 = (5 / 2 : ℝ) ^ p.1 * (3 / 2 : ℝ) ^ p.1 by rw [← mul_pow]; norm_num]
  ring

private lemma summable_norm_w312H1 {t x y : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2)
    (hy : |y| ≤ 3 / 2) : Summable fun p : ℕ × ℕ ↦ ‖w312H1 t x y p.1 p.2‖ := by
  refine summable_norm_w312_kernel ht hx hy (C := 2) (R := 2) (by norm_num) (by norm_num)
    (by linarith) fun i j ↦ ?_
  rw [w312H1, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  gcongr; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  have hc2 : ((Nat.choose (j + 1) b : ℕ) : ℝ) ≤ 2 * 2 ^ j := by
    simpa [pow_succ, mul_comm] using (Nat.cast_le (α := ℝ).mpr (Nat.choose_le_two_pow (j + 1) b))
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_pow]
  exact (by ring : (Nat.choose i b : ℝ) * (Nat.choose (j + 1) b : ℝ) * |y| ^ b =
    (Nat.choose i b : ℝ) * |y| ^ b * (Nat.choose (j + 1) b : ℝ)).trans_le
    (mul_le_mul_of_nonneg_left hc2 (by positivity))

private lemma summable_norm_w312H2 {t x y : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2)
    (hy : |y| ≤ 3 / 2) : Summable fun p : ℕ × ℕ ↦ ‖w312H2 t x y p.1 p.2‖ := by
  refine summable_norm_w312_kernel ht hx hy (C := 4) (R := 8) (by norm_num) (by norm_num)
    (by linarith) fun i j ↦ ?_
  rw [w312H2, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  gcongr; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  have hle_c : ∀ c ∈ Icc 1 j, |∑ d ∈ Icc 1 c, (w312 (j + 1) c d : ℝ) * (Nat.choose i b : ℝ) *
      (Nat.choose (c - d + 1) b : ℝ) * y ^ b| ≤
      (∑ d ∈ Icc 1 c, (w312 (j + 1) c d : ℝ)) * ((Nat.choose i b : ℝ) * |y| ^ b * 2 ^ j) :=
    fun c hc ↦ by
      rw [mem_Icc] at hc; refine (abs_sum_le_sum_abs _ _).trans ?_; rw [sum_mul]
      refine sum_le_sum fun d hd ↦ ?_; rw [mem_Icc] at hd
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast, abs_pow]
      have hcd : ((Nat.choose (c - d + 1) b : ℕ) : ℝ) ≤ 2 ^ j := by
        exact_mod_cast
          (Nat.choose_le_two_pow (c - d + 1) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by ring : (w312 (j + 1) c d : ℝ) * (Nat.choose i b : ℝ) *
          (Nat.choose (c - d + 1) b : ℝ) * |y| ^ b =
        (w312 (j + 1) c d : ℝ) * ((Nat.choose i b : ℝ) * |y| ^ b *
          (Nat.choose (c - d + 1) b : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcd (by positivity))
          (Nat.cast_nonneg _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hle_c).trans ?_); rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (sum_w312_le_four_pow_nat j) (by positivity)).trans_eq ?_
  rw [pow_succ (4 : ℝ) j, show (8 : ℝ) ^ j = 4 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; ring

private lemma tsum_w312H1_eq {t x y : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2)
    (hy : |y| ≤ 3 / 2) : (∑' i : ℕ, ∑' j : ℕ, w312H1 t x y i j) =
      (1 + x * (y - 1) * t) * t ^ 2 /
        ((1 - x * t) * (1 - (x + 1) * t - x * (y - 1) * t ^ 2)) := by
  obtain ⟨h1t, h1xt, _, hquad, hxt_lt1, hrat_lt1⟩ := w312_domain_bounds ht hx hy
  have ht_lt1 : |t| < 1 := by linarith
  have hrow : ∀ i : ℕ, (∑' j : ℕ, w312H1 t x y i j) =
      t / (1 - t) * (x * t * (1 + (y - 1) * t) / (1 - t)) ^ i - t * (x * t) ^ i := fun i ↦ by
    let C (b : ℕ) : ℝ := (Nat.choose i b : ℝ) * y ^ b * x ^ i * t ^ (i + 1)
    have htj : ∀ j : ℕ, w312H1 t x y i j =
        ∑ b ∈ range (i + 1), C b * ((Nat.choose (j + 1) b : ℝ) * t ^ (j + 1)) := fun j ↦ by
      rw [w312H1, sum_mul, sum_mul, sum_mul]; exact sum_congr rfl fun b _ ↦ by dsimp [C]; ring
    simp_rw [htj]
    rw [(summable_and_tsum_sum_finset _ fun b _ ↦ (((_root_.summable_nat_add_iff 1).mpr
      (tsum_choose_pow_of_abs_lt_one b ht_lt1).1).of_norm).mul_left _).2]
    have hbe : ∀ b ∈ range (i + 1), (∑' j : ℕ, C b * ((Nat.choose (j + 1) b : ℝ) * t ^ (j + 1))) =
        C b * (t ^ b / (1 - t) ^ (b + 1) - if b = 0 then 1 else 0) := fun b _ ↦ by
      rw [tsum_mul_left]; congr 1; obtain ⟨hbn, hbe⟩ := tsum_choose_pow_of_abs_lt_one b ht_lt1
      have h0 := hbn.of_norm.tsum_eq_zero_add
      have hc0 : ((Nat.choose 0 b : ℕ) : ℝ) * t ^ 0 = if b = 0 then 1 else 0 := by
        cases b <;> simp
      linarith
    rw [sum_congr rfl hbe]; simp_rw [mul_sub]; rw [sum_sub_distrib]
    have hs1 : ∑ b ∈ range (i + 1), C b * (t ^ b / (1 - t) ^ (b + 1)) =
        (x ^ i * t ^ (i + 1) / (1 - t)) * ((1 + (y - 1) * t) / (1 - t)) ^ i := by
      have hap := add_pow (y * t / (1 - t)) 1 i
      rw [show y * t / (1 - t) + 1 = (1 + (y - 1) * t) / (1 - t) by field_simp; ring] at hap
      rw [hap, mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
      dsimp [C]; rw [one_pow, mul_one, div_pow, pow_succ (1 - t) b]; field_simp; ring
    have hs2 : ∑ b ∈ range (i + 1), C b * (if b = 0 then 1 else 0) = x ^ i * t ^ (i + 1) := by
      rw [sum_eq_single 0] <;> [simp [C]; (intro b _ hb0; simp [hb0]); (intro h0; simp at h0)]
    rw [hs1, hs2, mul_div_assoc (x * t), mul_pow (x * t), mul_pow x t i, pow_succ t i]; field_simp
  simp_rw [hrow]
  have hs1 := (div_eq_mul_inv (t / (1 - t)) _).symm ▸
    ((hasSum_geometric_of_abs_lt_one hrat_lt1).mul_left (t / (1 - t)))
  have hs2 := (div_eq_mul_inv t _).symm ▸ ((hasSum_geometric_of_abs_lt_one hxt_lt1).mul_left t)
  rw [(hs1.sub hs2).tsum_eq, show 1 - x * t * (1 + (y - 1) * t) / (1 - t) =
      (1 - (x + 1) * t - x * (y - 1) * t ^ 2) / (1 - t) by field_simp; ring,
    div_div_div_cancel_right₀ h1t.ne', div_sub_div _ _ hquad.ne' h1xt.ne']; congr 1 <;> ring

private lemma tsum_w312H2_eq {t x y : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2)
    (hy : |y| ≤ 3 / 2) : (∑' j : ℕ, ∑' i : ℕ, w312H2 t x y i j) =
      (1 + x * (y - 1) * t) * t / (1 - x * t) ^ 2 *
        w312Trivar t ((1 + x * (y - 1) * t) / (1 - x * t))
          ((1 - x * t) / (1 + x * (y - 1) * t)) := by
  obtain ⟨_, h1xt, hnum, _, hxt_lt1, _⟩ := w312_domain_bounds ht hx hy
  obtain ⟨hi_norm, hj_norm⟩ := (summable_prod_of_nonneg fun p : ℕ × ℕ ↦
    norm_nonneg (w312H2 t x y p.2 p.1)).mp (summable_norm_w312H2 ht hx hy).prod_symm
  have hj_sum : Summable fun j : ℕ ↦ ∑' i : ℕ, w312H2 t x y i j := (Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun j ↦ norm_tsum_le_tsum_norm (hi_norm j)) hj_norm).of_norm
  rw [hj_sum.tsum_eq_zero_add, show (∑' i : ℕ, w312H2 t x y i 0) = 0 by simp [w312H2], zero_add]
  set x' := (1 + x * (y - 1) * t) / (1 - x * t); set y' := (1 - x * t) / (1 + x * (y - 1) * t)
  have h1xt_ne := h1xt.ne'; have hnum_ne := hnum.ne'
  have hcol : ∀ m : ℕ, (∑' i : ℕ, w312H2 t x y i (m + 1)) =
      ((1 + x * (y - 1) * t) * t / (1 - x * t) ^ 2) * ((∑ c ∈ Icc 1 (m + 1),
        ∑ d ∈ Icc 1 c, (w312 (m + 2) c d : ℝ) * x' ^ (c - 1) * y' ^ (d - 1)) * t ^ (m + 2)) :=
    fun m ↦ by
      let g (c d b i : ℕ) : ℝ := ((w312 (m + 2) c d : ℝ) * (Nat.choose (c - d + 1) b : ℝ) *
        y ^ b * t * t ^ (m + 2)) * ((Nat.choose i b : ℝ) * (x * t) ^ i)
      have hri : ∀ i : ℕ, w312H2 t x y i (m + 1) = ∑ c ∈ Icc 1 (m + 1),
          ∑ d ∈ Icc 1 c, ∑ b ∈ range (c - d + 2), g c d b i := fun i ↦ by
        rw [w312H2, sum_comm]
        have hsb : ∀ c ∈ Icc 1 (m + 1), ∀ d ∈ Icc 1 c,
            ∑ b ∈ range (i + 1), (w312 (m + 2) c d : ℝ) * (Nat.choose i b : ℝ) *
              (Nat.choose (c - d + 1) b : ℝ) * y ^ b =
            ∑ b ∈ range (c - d + 2), (w312 (m + 2) c d : ℝ) * (Nat.choose i b : ℝ) *
              (Nat.choose (c - d + 1) b : ℝ) * y ^ b := fun c _ d _ ↦
          (sum_subset (s₂ := range (max (i + 1) (c - d + 2))) (range_mono (le_max_left _ _))
            fun b _ hb ↦ by
              rw [mem_range, not_lt] at hb; simp [Nat.choose_eq_zero_of_lt hb]).trans
            (sum_subset (range_mono (le_max_right _ _)) fun b _ hb ↦ by
              rw [mem_range, not_lt] at hb
              simp [Nat.choose_eq_zero_of_lt (show c - d + 1 < b by omega)]).symm
        rw [sum_congr rfl fun c hc ↦ sum_comm.trans (sum_congr rfl (hsb c hc))]; simp_rw [sum_mul]
        exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ sum_congr rfl fun b _ ↦ by
          dsimp [g]; rw [pow_succ t i, mul_pow x t i]; ring
      simp_rw [hri]
      have hsb : ∀ c d b : ℕ, Summable (g c d b) :=
        fun _ _ b ↦ (tsum_choose_pow_of_abs_lt_one b hxt_lt1).1.of_norm.mul_left _
      have hsdb : ∀ c d : ℕ, Summable fun i : ℕ ↦ ∑ b ∈ range (c - d + 2), g c d b i :=
        fun c d ↦ (summable_and_tsum_sum_finset _ fun b _ ↦ hsb c d b).1
      rw [(summable_and_tsum_sum_finset _ fun c _ ↦
        (summable_and_tsum_sum_finset _ fun d _ ↦ hsdb c d).1).2]
      have hc_eq : ∀ c ∈ Icc 1 (m + 1),
          (∑' i : ℕ, ∑ d ∈ Icc 1 c, ∑ b ∈ range (c - d + 2), g c d b i) =
            ∑ d ∈ Icc 1 c, ((1 + x * (y - 1) * t) * t / (1 - x * t) ^ 2) *
              ((w312 (m + 2) c d : ℝ) * x' ^ (c - 1) * y' ^ (d - 1) * t ^ (m + 2)) :=
        fun c hc ↦ by
          rw [mem_Icc] at hc; rw [(summable_and_tsum_sum_finset _ fun d _ ↦ hsdb c d).2]
          refine sum_congr rfl fun d hd ↦ ?_; rw [mem_Icc] at hd
          rw [(summable_and_tsum_sum_finset _ fun b _ ↦ hsb c d b).2]
          have hb_eq : ∀ b ∈ range (c - d + 2), (∑' i : ℕ, g c d b i) =
              ((w312 (m + 2) c d : ℝ) * t ^ (m + 2) * (t / (1 - x * t))) *
                ((Nat.choose (c - d + 1) b : ℝ) * (x * y * t / (1 - x * t)) ^ b) :=
            fun b _ ↦ by
              dsimp [g]; rw [tsum_mul_left, (tsum_choose_pow_of_abs_lt_one b hxt_lt1).2, div_pow,
                pow_succ (1 - x * t) b, mul_pow, mul_pow]; field_simp; ring
          rw [sum_congr rfl hb_eq, ← mul_sum]
          have hbin : ∑ b ∈ range (c - d + 2), (Nat.choose (c - d + 1) b : ℝ) *
              (x * y * t / (1 - x * t)) ^ b = x' ^ (c - d + 1) := by
            have hap := add_pow (x * y * t / (1 - x * t)) 1 (c - d + 1)
            rw [show x * y * t / (1 - x * t) + 1 = x' by dsimp only [x']; field_simp; ring] at hap
            rw [hap]; exact sum_congr rfl fun b _ ↦ by simp [mul_comm]
          have hpi : x' ^ (d - 1) * y' ^ (d - 1) = 1 := by
            rw [← mul_pow, show x' * y' = 1 by dsimp only [x', y']; field_simp, one_pow]
          have hxy_pow : x' ^ (c - d + 1) = x' * x' ^ (c - 1) * y' ^ (d - 1) := by
            rw [← mul_one (x' ^ (c - d + 1)), ← hpi, ← mul_assoc, ← pow_add,
              show c - d + 1 + (d - 1) = 1 + (c - 1) by omega, pow_add, pow_one]
          rw [hbin, hxy_pow]; dsimp only [x']; field_simp
      rw [sum_congr rfl hc_eq]; simp_rw [← mul_sum, sum_mul]
  simp_rw [hcol]; rw [tsum_mul_left, w312Trivar_def]

/-- Bivariate functional equation for `w(t; x, y)` on `|t| < 1 / 16`, `|x| ≤ 3 / 2`,
`|y| ≤ 3 / 2`. -/
theorem w312Trivar_eq {t x y : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2)
    (hy : |y| ≤ 3 / 2) :
    w312Trivar t x y =
      (1 + x * (y - 1) * t) * t ^ 2 /
          ((1 - x * t) * (1 - (x + 1) * t - x * (y - 1) * t ^ 2)) +
        (1 + x * (y - 1) * t) * t / (1 - x * t) ^ 2 *
          w312Trivar t ((1 + x * (y - 1) * t) / (1 - x * t))
            ((1 - x * t) / (1 + x * (y - 1) * t)) := by
  have hslice_eq : ∀ k : ℕ, (∑ a ∈ Icc 1 (k + 1), ∑ b ∈ Icc 1 a,
      (w312 (k + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1)) * t ^ (k + 2) =
      (∑ ij ∈ antidiagonal k, w312H1 t x y ij.1 ij.2) +
        (∑ ij ∈ antidiagonal k, w312H2 t x y ij.1 ij.2) := fun k ↦ by
    rw [← sum_add_distrib, sum_mul]
    refine sum_bij (fun a _ ↦ (a - 1, k + 1 - a))
      (fun a ha ↦ by rw [mem_Icc] at ha; rw [mem_antidiagonal]; omega)
      (fun _ h₁ _ h₂ heq ↦ by
        rw [mem_Icc] at h₁ h₂; have := congrArg Prod.fst heq; dsimp only at this; omega)
      (fun ij hij ↦ by rw [mem_antidiagonal] at hij; exact ⟨ij.1 + 1,
        mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩) fun a ha_mem ↦ ?_
    have ha := mem_Icc.mp ha_mem
    have hb_bij : ∑ b ∈ Icc 1 a, (w312 (k + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1) =
        ∑ b' ∈ range (a - 1 + 1), (w312 (k + 2) a (b' + 1) : ℝ) * x ^ (a - 1) * y ^ b' :=
      sum_bij (fun b _ ↦ b - 1) (fun b hb ↦ mem_range.mpr (by rw [mem_Icc] at hb; omega))
        (fun _ h₁ _ h₂ heq ↦ by rw [mem_Icc] at h₁ h₂; omega)
        (fun b' hb' ↦ ⟨b' + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hb'; omega⟩, by omega⟩)
        fun b hb ↦ by rw [mem_Icc] at hb; rw [show b - 1 + 1 = b by omega]
    rw [hb_bij]
    have hstep : ∀ b' ∈ range (a - 1 + 1), (w312 (k + 2) a (b' + 1) : ℝ) * x ^ (a - 1) * y ^ b' =
        ((Nat.choose (a - 1) b' : ℝ) * (Nat.choose (k + 1 - a + 1) b' : ℝ) * y ^ b' +
          ∑ c ∈ Icc 1 (k + 1 - a), ∑ d ∈ Icc 1 c, (w312 (k + 1 - a + 1) c d : ℝ) *
            (Nat.choose (a - 1) b' : ℝ) * (Nat.choose (c - d + 1) b' : ℝ) * y ^ b') *
          x ^ (a - 1) := fun b' hb' ↦ by
      rw [mem_range] at hb'
      have hrec := w312_rec_from_two k a (b' + 1) ha_mem (mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show b' + 1 - 1 = b' by omega, show k + 2 - a = k + 1 - a + 1 by omega] at hrec
      rw [hrec, Nat.cast_add, Nat.cast_mul]
      have hcs : ((∑ c ∈ Icc 1 (k + 1 - a), ∑ d ∈ Icc 1 c, w312 (k + 1 - a + 1) c d *
          Nat.choose (a - 1) b' * Nat.choose (c - d + 1) b' : ℕ) : ℝ) * y ^ b' =
          ∑ c ∈ Icc 1 (k + 1 - a), ∑ d ∈ Icc 1 c, (w312 (k + 1 - a + 1) c d : ℝ) *
            (Nat.choose (a - 1) b' : ℝ) * (Nat.choose (c - d + 1) b' : ℝ) * y ^ b' := by
        simp_rw [Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ by push_cast; ring
      linear_combination x ^ (a - 1) * hcs
    rw [sum_congr rfl hstep, ← sum_mul, sum_add_distrib]; dsimp only [w312H1, w312H2]
    rw [show k + 2 = (a - 1 + 1) + (k + 1 - a + 1) by omega, pow_add t]; ring
  have hsum1 := tsum_antidiagonal_eq (summable_norm_w312H1 ht hx hy)
  have hsum2 := tsum_antidiagonal_eq (summable_norm_w312H2 ht hx hy)
  rw [w312Trivar_def]; simp_rw [hslice_eq]
  rw [hsum1.1.tsum_add hsum2.1, hsum1.2.1, hsum2.2.2,
    tsum_w312H1_eq ht hx hy, tsum_w312H2_eq ht hx hy]

/-! ### Chebyshev `U` generating function for `c_n(31-2)` -/

section ChebyshevGF

open PowerSeries (coeff constantCoeff isUnit_iff_constantCoeff coeff_one coeff_succ_X_mul
  coeff_mul coeff_zero_eq_constantCoeff coeff_mk coeff_X_pow_mul' le_order X_pow_dvd_iff
  constantCoeff_X)

/-- Chebyshev argument `s = (1 - t) / (2 * t)` for the `31-2` generating function. -/
noncomputable def chebyshevArg312 (t : ℝ) : ℝ := (1 - t) / (2 * t)

theorem chebyshevArg312_def (t : ℝ) : chebyshevArg312 t = (1 - t) / (2 * t) := by
  unfold chebyshevArg312; rfl

private noncomputable def alphaBetaSeries : ℕ → ℚ⟦X⟧ × ℚ⟦X⟧
  | 0 => (1, 1)
  | n + 1 => let p := alphaBetaSeries n
      ((1 + PowerSeries.X) * p.2 - PowerSeries.X * p.1, p.2 - PowerSeries.X * p.1)

/-- Auxiliary formal power series `α_n(X) ∈ ℚ⟦X⟧` (`α_0 = 1`, `α_{n+1} = (1 + X) β_n - X α_n`). -/
noncomputable def alphaSeries (n : ℕ) : ℚ⟦X⟧ := (alphaBetaSeries n).1

/-- Auxiliary formal power series `β_n(X) ∈ ℚ⟦X⟧` (`β_0 = 1`, `β_{n+1} = β_n - X α_n`). -/
noncomputable def betaSeries (n : ℕ) : ℚ⟦X⟧ := (alphaBetaSeries n).2

private lemma alphaBetaSeries_zero : alphaBetaSeries 0 = (1, 1) := rfl
private lemma alphaBetaSeries_succ (n : ℕ) : alphaBetaSeries (n + 1) =
    ((1 + PowerSeries.X) * (alphaBetaSeries n).2 - PowerSeries.X * (alphaBetaSeries n).1,
      (alphaBetaSeries n).2 - PowerSeries.X * (alphaBetaSeries n).1) := rfl

@[simp, grind =] theorem alphaSeries_zero : alphaSeries 0 = 1 := by
  unfold alphaSeries; rw [alphaBetaSeries_zero]
@[simp, grind =] theorem betaSeries_zero : betaSeries 0 = 1 := by
  unfold betaSeries; rw [alphaBetaSeries_zero]
@[simp, grind =] theorem alphaSeries_succ (n : ℕ) :
    alphaSeries (n + 1) = (1 + PowerSeries.X) * betaSeries n - PowerSeries.X * alphaSeries n := by
  unfold alphaSeries betaSeries; rw [alphaBetaSeries_succ]
@[simp, grind =] theorem betaSeries_succ (n : ℕ) :
    betaSeries (n + 1) = betaSeries n - PowerSeries.X * alphaSeries n := by
  unfold alphaSeries betaSeries; rw [alphaBetaSeries_succ]
theorem alphaSeries_one : alphaSeries 1 = 1 := by simp
theorem betaSeries_one : betaSeries 1 = 1 - PowerSeries.X := by simp

theorem alphaSeries_add_two (n : ℕ) :
    alphaSeries (n + 2) =
      (1 - PowerSeries.X) * alphaSeries (n + 1) - PowerSeries.X ^ 2 * alphaSeries n := by
  simp only [alphaSeries_succ, betaSeries_succ]; ring

theorem betaSeries_add_two (n : ℕ) :
    betaSeries (n + 2) =
      (1 - PowerSeries.X) * betaSeries (n + 1) - PowerSeries.X ^ 2 * betaSeries n := by
  simp only [betaSeries_succ, alphaSeries_succ]; ring

private lemma alphaSeries_succ_eq_beta_add (n : ℕ) :
    alphaSeries (n + 1) = betaSeries (n + 1) + PowerSeries.X * betaSeries n := by
  simp only [alphaSeries_succ, betaSeries_succ]; ring

private lemma isUnit_betaSeries (n : ℕ) : IsUnit (betaSeries n) :=
  isUnit_iff_constantCoeff.mpr <| by
    have hc : constantCoeff (betaSeries n) = 1 := by
      induction n with | zero => simp | succ _ ih => simp [betaSeries_succ, ih]
    rw [hc]; exact isUnit_one

private lemma absSummableAt_alphaBetaSeries (n : ℕ) (t : ℝ) :
    AbsSummableAt (alphaSeries n) t ∧ AbsSummableAt (betaSeries n) t := by
  induction n with
  | zero => exact ⟨absSummableAt_one t, absSummableAt_one t⟩
  | succ _ ih => exact ⟨((absSummableAt_one t).add (absSummableAt_X t)).mul ih.2 |>.sub
      ((absSummableAt_X t).mul ih.1), ih.2.sub ((absSummableAt_X t).mul ih.1)⟩

/-- Real evaluation of `betaSeries n` in terms of `Polynomial.Chebyshev.U`. -/
theorem evalAt_betaSeries_eq_chebyshevU (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    evalAt (betaSeries n) t =
      t ^ n * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (chebyshevArg312 t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [betaSeries_one, evalAt_sub (absSummableAt_one t) (absSummableAt_X t), evalAt_one,
      evalAt_X, Nat.cast_one, pow_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, chebyshevArg312_def]; field_simp
  | more n ih1 ih2 =>
    have ha := absSummableAt_alphaBetaSeries (n + 1) t
    have hb := absSummableAt_alphaBetaSeries n t
    rw [betaSeries_add_two, evalAt_sub (((absSummableAt_one t).sub (absSummableAt_X t)).mul ha.2)
        ((absSummableAt_X_pow 2 t).mul hb.2),
      evalAt_mul ((absSummableAt_one t).sub (absSummableAt_X t)) ha.2,
      evalAt_sub (absSummableAt_one t) (absSummableAt_X t), evalAt_one, evalAt_X,
      evalAt_mul (absSummableAt_X_pow 2 t) hb.2, evalAt_X_pow, ih1, ih2]
    have hU := congrArg (Polynomial.eval (chebyshevArg312 t)) (Polynomial.Chebyshev.U_add_two ℝ n)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hU
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, hU, chebyshevArg312_def]
    simp only [Nat.cast_add, Nat.cast_one]; field_simp; ring

/-- Real evaluation of `alphaSeries (n + 1)` in terms of `Polynomial.Chebyshev.U`. -/
theorem evalAt_alphaSeries_succ_eq_chebyshevU (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    evalAt (alphaSeries (n + 1)) t =
      t ^ (n + 1) * ((Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval (chebyshevArg312 t) +
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (chebyshevArg312 t)) := by
  have hb1 := absSummableAt_alphaBetaSeries (n + 1) t
  have hb0 := absSummableAt_alphaBetaSeries n t
  rw [alphaSeries_succ_eq_beta_add, evalAt_add hb1.2 ((absSummableAt_X t).mul hb0.2),
    evalAt_mul (absSummableAt_X t) hb0.2, evalAt_X, evalAt_betaSeries_eq_chebyshevU (n + 1) ht,
    evalAt_betaSeries_eq_chebyshevU n ht, pow_succ' t n]; ring

private lemma chebyshevU_ge_two_pow_of_mem_Ioc (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    (2 : ℝ) ^ n ≤ (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (chebyshevArg312 t) ∧
      2 * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (chebyshevArg312 t) ≤
        (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval (chebyshevArg312 t) := by
  let s := chebyshevArg312 t; let U (k : ℤ) : ℝ := (Polynomial.Chebyshev.U ℝ k).eval s
  have hs : 3 / 2 ≤ s := by
    dsimp [s]; rw [chebyshevArg312_def, le_div_iff₀ (by positivity)]; linarith
  induction n with
  | zero =>
    dsimp only [s] at hs
    simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one]; linarith
  | succ k ih =>
    have hU := congrArg (Polynomial.eval s) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hU
    change (2 : ℝ) ^ (k + 1) ≤ U ((k + 1 : ℕ) : ℤ) ∧
      2 * U ((k + 1 : ℕ) : ℤ) ≤ U ((k + 2 : ℕ) : ℤ)
    have hk_ge : (2 : ℝ) ^ (k + 1) ≤ U ((k + 1 : ℕ) : ℤ) := by
      simpa [pow_succ'] using ih.2.trans' (mul_le_mul_of_nonneg_left ih.1 (by norm_num))
    have hU1_nn : 0 ≤ U ((k + 1 : ℕ) : ℤ) := le_trans (by positivity) hk_ge
    have h3 : 3 * U ((k + 1 : ℕ) : ℤ) ≤ 2 * s * U ((k + 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by linarith) hU1_nn
    have hU2 : U ((k + 2 : ℕ) : ℤ) = 2 * s * U ((k + 1 : ℕ) : ℤ) - U (k : ℤ) := by
      dsimp only [U]; rw [show ((k + 2 : ℕ) : ℤ) = k + 2 by omega,
        show ((k + 1 : ℕ) : ℤ) = k + 1 by omega, hU]
    exact ⟨hk_ge, by linarith [ih.2]⟩

private lemma absSummableAt_inverse_one_sub_X_mul {F : ℚ⟦X⟧} {t : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ coeff (R := ℚ) k F)
    (hF : AbsSummableAt F t) (ht0 : 0 ≤ t) (htF : t * evalAt F t < 1) :
    IsUnit (1 - PowerSeries.X * F) ∧
      (∀ k : ℕ, 0 ≤ coeff (R := ℚ) k (Ring.inverse (1 - PowerSeries.X * F))) ∧
      AbsSummableAt (Ring.inverse (1 - PowerSeries.X * F)) t := by
  set I := Ring.inverse (1 - PowerSeries.X * F)
  have hu : IsUnit (1 - PowerSeries.X * F) := isUnit_iff_constantCoeff.mpr
    (by rw [map_sub, map_one, map_mul, constantCoeff_X, zero_mul, sub_zero]; exact isUnit_one)
  have hrec : I = 1 + PowerSeries.X * F * I :=
    eq_add_of_sub_eq' (by rw [mul_assoc]; linear_combination Ring.mul_inverse_cancel _ hu)
  have hcoeff_nn (k : ℕ) : 0 ≤ coeff (R := ℚ) k I := by
    induction k using Nat.strong_induction_on with | ind k ih =>
      rw [hrec, map_add, coeff_one, mul_assoc]; cases k with | zero => simp | succ m =>
        rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero m h).elim, zero_add,
          coeff_succ_X_mul, coeff_mul]
        exact sum_nonneg fun p hp ↦ mul_nonneg (hnonneg p.1)
          (ih p.2 (Nat.lt_succ_of_le ((mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1)))
  let f (k : ℕ) : ℝ := ((coeff (R := ℚ) k F) : ℝ) * t ^ k
  let g (k : ℕ) : ℝ := ((coeff (R := ℚ) k I) : ℝ) * t ^ k
  have hf_nn (k) : 0 ≤ f k := mul_nonneg (Rat.cast_nonneg.mpr (hnonneg k)) (by positivity)
  have hg_nn (k) : 0 ≤ g k := mul_nonneg (Rat.cast_nonneg.mpr (hcoeff_nn k)) (by positivity)
  have hF_nn : 0 ≤ evalAt F t := evalAt_def F t ▸ tsum_nonneg hf_nn
  have h0 : coeff (R := ℚ) 0 I = 1 := by
    simpa [coeff_zero_eq_constantCoeff] using congrArg (coeff (R := ℚ) 0) hrec
  refine ⟨hu, hcoeff_nn, (absSummableAt_def I t).mpr <| summable_of_sum_range_le
      (c := 1 / (1 - t * evalAt F t)) (fun _ ↦ abs_nonneg _) fun N ↦ ?_⟩
  induction N with | zero => simp [(sub_pos.mpr htF).le] | succ N ih =>
    have hg_abs (k) : |((coeff (R := ℚ) k I) : ℝ) * t ^ k| = g k := abs_of_nonneg (hg_nn k)
    simp_rw [hg_abs] at ih ⊢
    let A (k : ℕ) : ℝ := ∑ p ∈ antidiagonal k, f p.1 * g p.2
    have hrec_sum : ∑ k ∈ range (N + 1), g k = 1 + t * ∑ k ∈ range N, A k := by
      rw [sum_range_succ', mul_sum]; dsimp only [g]
      rw [h0, pow_zero, Rat.cast_one, mul_one, add_comm]; congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      have hk := congrArg (coeff (R := ℚ) (k + 1)) hrec
      rw [map_add, coeff_one, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
        zero_add, mul_assoc, coeff_succ_X_mul, coeff_mul] at hk
      rw [hk, Rat.cast_sum, sum_mul, mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
      rw [← mem_antidiagonal.mp hp, pow_succ', pow_add, Rat.cast_mul]; dsimp [f]; ring
    have hsub : ∑ k ∈ range N, A k ≤ (∑ i ∈ range N, f i) * ∑ j ∈ range N, g j := by
      dsimp only [A]
      rw [← sum_biUnion fun _ _ _ _ h ↦ disjoint_left.mpr fun p h1 h2 ↦
        h ((mem_antidiagonal.mp h1).symm.trans (mem_antidiagonal.mp h2)), sum_mul_sum,
        ← sum_product']
      refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦
        mul_nonneg (hf_nn p.1) (hg_nn p.2)
      obtain ⟨k, hk, hp⟩ := mem_biUnion.mp hp; rw [mem_range] at hk; rw [mem_antidiagonal] at hp
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    have hFp : ∑ i ∈ range N, f i ≤ evalAt F t :=
      evalAt_def F t ▸ hF.summable.sum_le_tsum (range N) fun k _ ↦ hf_nn k
    have hmul : t * ∑ k ∈ range N, A k ≤ t * evalAt F t * (1 / (1 - t * evalAt F t)) :=
      (mul_le_mul_of_nonneg_left (hsub.trans (mul_le_mul hFp ih
        (sum_nonneg fun j _ ↦ hg_nn j) hF_nn)) ht0).trans_eq (mul_assoc _ _ _).symm
    have h1 : 1 - t * evalAt F t ≠ 0 := (sub_pos.mpr htF).ne'
    have heq : 1 + t * evalAt F t * (1 / (1 - t * evalAt F t)) = 1 / (1 - t * evalAt F t) := by
      field_simp; ring
    linarith

private lemma inv_one_sub_X_props {t : ℝ} (ht : |t| < 1) :
    AbsSummableAt (Ring.inverse (1 - PowerSeries.X)) t ∧
      evalAt (PowerSeries.X * Ring.inverse (1 - PowerSeries.X)) t = t / (1 - t) := by
  have hu : IsUnit (1 - PowerSeries.X : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr
    (by rw [map_sub, map_one, constantCoeff_X, sub_zero]; exact isUnit_one)
  have heq : Ring.inverse (1 - PowerSeries.X : ℚ⟦X⟧) = PowerSeries.mk (fun _ ↦ 1) := by
    have hmul : (1 - PowerSeries.X : ℚ⟦X⟧) * PowerSeries.mk (fun _ ↦ 1) = 1 := by
      ext m; cases m <;> simp [coeff_succ_X_mul, sub_mul]
    calc Ring.inverse (1 - PowerSeries.X : ℚ⟦X⟧)
        = Ring.inverse (1 - PowerSeries.X) *
            ((1 - PowerSeries.X) * PowerSeries.mk fun _ ↦ 1) := by rw [hmul, mul_one]
      _ = PowerSeries.mk fun _ ↦ 1 := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have habs : AbsSummableAt (Ring.inverse (1 - PowerSeries.X)) t :=
    absSummableAt_of_coeff_le_pow (C := 1) (R := 1) (by norm_num) (by linarith) fun n ↦ by
      rw [heq, coeff_mk, Rat.cast_one]; norm_num
  have hev := evalAt_inverse hu ((absSummableAt_one t).sub (absSummableAt_X t)) habs
  rw [evalAt_sub (absSummableAt_one t) (absSummableAt_X t), evalAt_one, evalAt_X] at hev
  exact ⟨habs, by rw [evalAt_mul (absSummableAt_X t) habs, evalAt_X, hev.2, div_eq_mul_inv]⟩

private noncomputable def xSeries (n : ℕ) : ℚ⟦X⟧ := alphaSeries n * Ring.inverse (betaSeries n)

private noncomputable def XSeriesProp (t : ℝ) (m : ℕ) : Prop :=
  (∀ k : ℕ, 0 ≤ coeff (R := ℚ) k (xSeries m)) ∧
    (∀ k : ℕ, 0 ≤ coeff (R := ℚ) k (Ring.inverse (betaSeries m))) ∧
    AbsSummableAt (xSeries m) t ∧ AbsSummableAt (Ring.inverse (betaSeries m)) t ∧
    1 ≤ evalAt (xSeries m) t ∧ evalAt (xSeries m) t ≤ 3 / 2 ∧ t * evalAt (xSeries m) t ≤ 3 / 8

private lemma xSeries_step_props {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) (m : ℕ)
    (hm : XSeriesProp t m) : XSeriesProp t (m + 1) ∧
      evalAt (xSeries (m + 1)) t = 1 + t / (1 - t * evalAt (xSeries m) t) := by
  obtain ⟨hx_nn, hb_nn, hx_abs, hb_abs, _, _, htx_le⟩ := hm
  obtain ⟨hu1, hI_nn, hI_abs⟩ :=
    absSummableAt_inverse_one_sub_X_mul hx_nn hx_abs ht0.le (by linarith)
  set I := Ring.inverse (1 - PowerSeries.X * xSeries m)
  have hinv_step : 1 - PowerSeries.X * xSeries m =
      betaSeries (m + 1) * Ring.inverse (betaSeries m) := by
    rw [xSeries, betaSeries_succ, sub_mul, Ring.mul_inverse_cancel _ (isUnit_betaSeries m)]; ring
  have hinv_eq : Ring.inverse (betaSeries (m + 1)) = Ring.inverse (betaSeries m) * I := by
    rw [show betaSeries (m + 1) = (1 - PowerSeries.X * xSeries m) * betaSeries m by
      rw [hinv_step, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_betaSeries m), mul_one],
      Ring.mul_inverse_rev]
  have hx_step : xSeries (m + 1) = 1 + PowerSeries.X * I := by
    rw [xSeries, hinv_eq, alphaSeries_succ_eq_beta_add, add_mul,
      show betaSeries (m + 1) * (Ring.inverse (betaSeries m) * I) = 1 by
        rw [← mul_assoc, ← hinv_step, Ring.mul_inverse_cancel _ hu1],
      show PowerSeries.X * betaSeries m * (Ring.inverse (betaSeries m) * I) = PowerSeries.X * I by
        rw [mul_assoc PowerSeries.X, ← mul_assoc (betaSeries m),
          Ring.mul_inverse_cancel _ (isUnit_betaSeries m), one_mul]]
  have hI_eval : evalAt I t = (1 - t * evalAt (xSeries m) t)⁻¹ := by
    have hd :=
      evalAt_inverse hu1 ((absSummableAt_one t).sub ((absSummableAt_X t).mul hx_abs)) hI_abs
    rw [evalAt_sub (absSummableAt_one t) ((absSummableAt_X t).mul hx_abs), evalAt_one,
      evalAt_mul (absSummableAt_X t) hx_abs, evalAt_X] at hd; exact hd.2
  have hx'_eval : evalAt (xSeries (m + 1)) t = 1 + t / (1 - t * evalAt (xSeries m) t) := by
    rw [hx_step, evalAt_add (absSummableAt_one t) ((absSummableAt_X t).mul hI_abs), evalAt_one,
      evalAt_mul (absSummableAt_X t) hI_abs, evalAt_X, hI_eval, div_eq_mul_inv]
  have h1tx_ge : 5 / 8 ≤ 1 - t * evalAt (xSeries m) t := by linarith
  have hx'_ge : 1 ≤ evalAt (xSeries (m + 1)) t :=
    hx'_eval ▸ le_add_of_nonneg_right (div_nonneg ht0.le (by linarith))
  have hx'_le : evalAt (xSeries (m + 1)) t ≤ 3 / 2 := by
    rw [hx'_eval]; have : t / (1 - t * evalAt (xSeries m) t) ≤ (1 / 4) / (5 / 8) := by gcongr
    linarith
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, hx_step ▸ (absSummableAt_one t).add
      ((absSummableAt_X t).mul hI_abs), hinv_eq ▸ hb_abs.mul hI_abs, hx'_ge, hx'_le,
      by nlinarith⟩, hx'_eval⟩
  · rw [hx_step, map_add, coeff_one]; cases k with | zero => simp | succ r =>
      rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero r h).elim, zero_add,
        coeff_succ_X_mul]; exact hI_nn r
  · rw [hinv_eq, coeff_mul]; exact sum_nonneg fun p _ ↦ mul_nonneg (hb_nn p.1) (hI_nn p.2)

private lemma xSeries_and_invBeta_props (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    XSeriesProp t n ∧ evalAt (xSeries (n + 1)) t = 1 + t / (1 - t * evalAt (xSeries n) t) := by
  have step (m : ℕ) : XSeriesProp t m := by
    induction m with
    | zero =>
      rw [XSeriesProp, show xSeries 0 = 1 by simp [xSeries],
        show Ring.inverse (betaSeries 0) = 1 by simp]
      exact ⟨fun k ↦ by cases k <;> simp [coeff_one], fun k ↦ by cases k <;> simp [coeff_one],
        absSummableAt_one t, absSummableAt_one t, by simp, by norm_num, by simp; linarith⟩
    | succ m ih => exact (xSeries_step_props ht0 ht4 m ih).1
  exact ⟨step n, (xSeries_step_props ht0 ht4 n (step n)).2⟩

private noncomputable def th312Term (i : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.X ^ (i + 2) * (∏ j ∈ Icc 1 (i + 1), alphaSeries j) *
    Ring.inverse (∏ j ∈ Icc 1 (i + 2), betaSeries j)

private lemma th312Term_eq_xSeries (i : ℕ) : th312Term i =
    PowerSeries.X ^ (i + 2) * (∏ j ∈ Icc 1 (i + 1), xSeries j) *
      Ring.inverse (betaSeries (i + 2)) := by
  have hprod_x : (∏ j ∈ Icc 1 (i + 1), xSeries j) = (∏ j ∈ Icc 1 (i + 1), alphaSeries j) *
      Ring.inverse (∏ j ∈ Icc 1 (i + 1), betaSeries j) := by
    simp_rw [xSeries, prod_mul_distrib]; congr 1
    induction (i + 1) with | zero => simp | succ m ih =>
      rw [prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega), ih,
        Ring.mul_inverse_rev, mul_comm (Ring.inverse (betaSeries (m + 1)))]
  rw [th312Term, prod_Icc_succ_top (by omega : 1 ≤ i + 2), Ring.mul_inverse_rev,
    mul_comm (Ring.inverse (betaSeries (i + 2))), hprod_x]; ring

private lemma th312Term_props (i : ℕ) {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    (∀ k : ℕ, 0 ≤ coeff (R := ℚ) k (th312Term i)) ∧ AbsSummableAt (th312Term i) t ∧
      evalAt (th312Term i) t = (∏ j ∈ Icc 1 (i + 1),
          (1 + (Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)).eval (chebyshevArg312 t) /
            (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (chebyshevArg312 t))) /
          (Polynomial.Chebyshev.U ℝ ((i + 2 : ℕ) : ℤ)).eval (chebyshevArg312 t) ∧
      ∑' k : ℕ, |((coeff (R := ℚ) k (th312Term i)) : ℝ) * t ^ k| ≤
        (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (i + 1) := by
  have hx := fun j : ℕ ↦ xSeries_and_invBeta_props j ht0 ht4
  have hprod_nn (s : Finset ℕ) (k : ℕ) : 0 ≤ coeff (R := ℚ) k (∏ j ∈ s, xSeries j) := by
    classical induction s using Finset.induction_on generalizing k with
    | empty => cases k <;> simp [coeff_one]
    | insert a s ha ih =>
      rw [prod_insert ha, coeff_mul]
      exact sum_nonneg fun p _ ↦ mul_nonneg ((hx a).1.1 p.1) (ih p.2)
  have hterm_nn (k : ℕ) : 0 ≤ coeff (R := ℚ) k (th312Term i) := by
    rw [th312Term_eq_xSeries, mul_assoc, coeff_X_pow_mul']; split_ifs with hk
    · rw [coeff_mul]
      exact sum_nonneg fun p _ ↦ mul_nonneg (hprod_nn _ p.1) ((hx (i + 2)).1.2.1 p.2)
    · exact le_rfl
  have hprod_abs : AbsSummableAt (∏ j ∈ Icc 1 (i + 1), xSeries j) t :=
    absSummableAt_prod _ fun j _ ↦ (hx j).1.2.2.1
  have hterm_abs : AbsSummableAt (th312Term i) t := (th312Term_eq_xSeries i).symm ▸
    ((absSummableAt_X_pow (i + 2) t).mul hprod_abs).mul (hx (i + 2)).1.2.2.2.1
  let s := chebyshevArg312 t; let U (k : ℤ) : ℝ := (Polynomial.Chebyshev.U ℝ k).eval s
  have hU_ne (k : ℕ) : U (k : ℤ) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (chebyshevU_ge_two_pow_of_mem_Ioc k ht0 ht4).1).ne'
  have hx_eval : ∀ j ∈ Icc 1 (i + 1), evalAt (xSeries j) t = 1 + U ((j : ℤ) - 1) / U (j : ℤ) :=
    fun j hj ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by rw [mem_Icc] at hj; omega⟩
      have hbinv := evalAt_inverse (isUnit_betaSeries (m + 1))
        (absSummableAt_alphaBetaSeries (m + 1) t).2 (hx (m + 1)).1.2.2.2.1
      rw [xSeries, evalAt_mul (absSummableAt_alphaBetaSeries (m + 1) t).1 (hx (m + 1)).1.2.2.2.1,
        hbinv.2, evalAt_alphaSeries_succ_eq_chebyshevU m ht0.ne',
        evalAt_betaSeries_eq_chebyshevU (m + 1) ht0.ne']
      have ht_ne : t ^ (m + 1) ≠ 0 := (pow_pos ht0 (m + 1)).ne'; have hU' := hU_ne (m + 1)
      change _ = 1 + U (((m + 1 : ℕ) : ℤ) - 1) / U ((m + 1 : ℕ) : ℤ)
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
      dsimp only [U, s] at hU' ⊢; push_cast at hU' ⊢; field_simp
  have hinv_eval := (evalAt_inverse (isUnit_betaSeries (i + 2))
    (absSummableAt_alphaBetaSeries (i + 2) t).2 (hx (i + 2)).1.2.2.2.1).2
  rw [evalAt_betaSeries_eq_chebyshevU (i + 2) ht0.ne'] at hinv_eval
  have heval_eq : evalAt (th312Term i) t =
      (∏ j ∈ Icc 1 (i + 1), (1 + U ((j : ℤ) - 1) / U (j : ℤ))) / U ((i + 2 : ℕ) : ℤ) := by
    rw [th312Term_eq_xSeries, evalAt_mul ((absSummableAt_X_pow (i + 2) t).mul hprod_abs)
        (hx (i + 2)).1.2.2.2.1, evalAt_mul (absSummableAt_X_pow (i + 2) t) hprod_abs,
      evalAt_X_pow, evalAt_prod _ fun j _ ↦ (hx j).1.2.2.1, hinv_eval, prod_congr rfl hx_eval]
    have hU2_ne := hU_ne (i + 2); have ht_ne : t ^ (i + 2) ≠ 0 := (pow_pos ht0 (i + 2)).ne'
    dsimp only [U, s] at hU2_ne ⊢; field_simp
  have htsum_eq : ∑' k : ℕ, |((coeff (R := ℚ) k (th312Term i)) : ℝ) * t ^ k| =
      evalAt (th312Term i) t := (evalAt_def _ t).symm ▸ tsum_congr fun k ↦
    abs_of_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (hterm_nn k)) (pow_nonneg ht0.le k))
  have hprod_le : ∏ j ∈ Icc 1 (i + 1), evalAt (xSeries j) t ≤ (3 / 2 : ℝ) ^ (i + 1) := by
    have h := prod_le_prod₀ (s := Icc 1 (i + 1)) (f := fun j ↦ evalAt (xSeries j) t)
      (g := fun _ ↦ (3 / 2 : ℝ)) (fun j _ ↦ by linarith [(hx j).1.2.2.2.2.1])
      fun j _ ↦ (hx j).1.2.2.2.2.2.1
    rwa [prod_const, Nat.card_Icc, add_tsub_cancel_right] at h
  rw [prod_congr rfl hx_eval] at hprod_le
  have hbound : evalAt (th312Term i) t ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (i + 1) := by
    rw [heval_eq]; refine (div_le_div₀ (by positivity) hprod_le (by positivity)
      (chebyshevU_ge_two_pow_of_mem_Ioc (i + 2) ht0 ht4).1).trans_eq ?_
    rw [pow_succ' (2 : ℝ) (i + 1), div_mul_eq_div_div, div_right_comm, ← div_pow,
      show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num]; ring
  exact ⟨hterm_nn, hterm_abs, heval_eq, htsum_eq.symm ▸ hbound⟩

private lemma exists_hasSum_th312Term : ∃ S : ℚ⟦X⟧, HasSum th312Term S := by
  refine ⟨_, (PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℚ ?_).hasSum⟩
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]; intro d; rw [Filter.eventually_atTop]
  have hdiv (i : ℕ) : PowerSeries.X ^ (i + 2) ∣ th312Term i := by
    rw [th312Term, mul_assoc]; exact dvd_mul_right _ _
  refine ⟨d, fun i hi ↦ lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
    (le_order _ _ fun m hm ↦ (X_pow_dvd_iff.mp (hdiv i)) m (Nat.cast_lt.mp hm))⟩

private lemma absSummableAt_S_and_hasSum {S : ℚ⟦X⟧} (hS : HasSum th312Term S)
    {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    AbsSummableAt S t ∧ HasSum (fun i : ℕ ↦ evalAt (th312Term i) t) (evalAt S t) :=
  hasSum_evalAt_of_summable_norm hS (fun i ↦ (th312Term_props i ht0 ht4).2.1)
    (Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
      (fun i ↦ (th312Term_props i ht0 ht4).2.2.2)
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left _)
        |>.comp_injective Nat.succ_injective))

private lemma sum_th312Term_real_eq {S : ℚ⟦X⟧} (hS : HasSum th312Term S)
    {t : ℝ} (ht0 : 0 < t) (ht16 : t < 1 / 16) : evalAt S t = w312Trivar t 1 1 := by
  let x (n : ℕ) : ℝ := evalAt (xSeries n) t
  let P (n : ℕ) : ℝ := t ^ n * (∏ j ∈ Icc 1 n, x j) / ∏ j ∈ range n, (1 - t * x j)
  have hx := fun j : ℕ ↦ xSeries_and_invBeta_props j ht0 (by linarith)
  have hxy (N : ℕ) : |x N| ≤ 3 / 2 ∧ |(x N)⁻¹| ≤ 3 / 2 :=
    ⟨abs_le.mpr ⟨by linarith [(hx N).1.2.2.2.2.1], (hx N).1.2.2.2.2.2.1⟩,
      by rw [abs_of_pos (inv_pos.mpr (by linarith [(hx N).1.2.2.2.2.1]))]
         exact (inv_le_one_of_one_le₀ (hx N).1.2.2.2.2.1).trans (by norm_num)⟩
  have hb_ratio (m : ℕ) : evalAt (betaSeries m) t = ∏ j ∈ range m, (1 - t * x j) := by
    induction m with | zero => simp | succ k ih =>
      have haK := absSummableAt_alphaBetaSeries k t
      have he := evalAt_inverse (isUnit_betaSeries k) haK.2 (hx k).1.2.2.2.1
      rw [prod_range_succ, ← ih, betaSeries_succ, evalAt_sub haK.2 ((absSummableAt_X t).mul haK.1),
        evalAt_mul (absSummableAt_X t) haK.1, evalAt_X,
        show x k = evalAt (alphaSeries k) t * evalAt (Ring.inverse (betaSeries k)) t from
          evalAt_mul haK.1 (hx k).1.2.2.2.1, he.2]; field_simp [he.1]
  have hth_eq (n : ℕ) : evalAt (th312Term n) t =
      t ^ (n + 2) * (∏ j ∈ Icc 1 (n + 1), x j) / ∏ j ∈ range (n + 2), (1 - t * x j) := by
    have hpa := absSummableAt_prod (Icc 1 (n + 1)) fun j _ ↦ (hx j).1.2.2.1
    have he := (evalAt_inverse (isUnit_betaSeries (n + 2))
      (absSummableAt_alphaBetaSeries (n + 2) t).2 (hx (n + 2)).1.2.2.2.1).2
    rw [th312Term_eq_xSeries, evalAt_mul ((absSummableAt_X_pow (n + 2) t).mul hpa)
        (hx (n + 2)).1.2.2.2.1, evalAt_mul (absSummableAt_X_pow (n + 2) t) hpa,
      evalAt_X_pow, evalAt_prod _ fun j _ ↦ (hx j).1.2.2.1, he, hb_ratio, div_eq_mul_inv]
  have hiter (N : ℕ) : w312Trivar t 1 1 =
      (∑ i ∈ range N, evalAt (th312Term i) t) + P N * w312Trivar t (x N) (x N)⁻¹ := by
    induction N with | zero => simp [P, x, xSeries] | succ N ih =>
      have hN := hx N; have hN1 := hx (N + 1); have hxs : x (N + 1) = 1 + t / (1 - t * x N) := hN.2
      have hxpos : x N ≠ 0 := by linarith [hN.1.2.2.2.2.1]
      have hden : 1 - t * x N ≠ 0 := by linarith [hN.1.2.2.2.2.2.2]
      have hden' : 1 - x N * t ≠ 0 := mul_comm (x N) t ▸ hden
      have hden1 : 1 - t * x (N + 1) ≠ 0 := by linarith [hN1.1.2.2.2.2.2.2]
      have hxN1 : x (N + 1) = (1 + x N * ((x N)⁻¹ - 1) * t) / (1 - x N * t) := by
        rw [hxs]; field_simp; ring
      have hyN1 : (x (N + 1))⁻¹ = (1 - x N * t) / (1 + x N * ((x N)⁻¹ - 1) * t) := by
        rw [hxN1, inv_div]
      have hnum : 1 + x N * ((x N)⁻¹ - 1) * t = (1 - t * x N) * x (N + 1) := by
        rw [hxs]; field_simp; ring
      have hquad : 1 - (x N + 1) * t - x N * ((x N)⁻¹ - 1) * t ^ 2 =
          (1 - t * x N) * (1 - t * x (N + 1)) := by rw [hxs]; field_simp; ring
      have hP_step :
          P (N + 1) = P N * ((1 + x N * ((x N)⁻¹ - 1) * t) * t / (1 - x N * t) ^ 2) := by
        simp only [P]; rw [pow_succ t N, prod_Icc_succ_top (by omega : 1 ≤ N + 1),
          prod_range_succ, hnum]; field_simp
      have hT_step : evalAt (th312Term N) t = P N * ((1 + x N * ((x N)⁻¹ - 1) * t) * t ^ 2 /
          ((1 - x N * t) * (1 - (x N + 1) * t - x N * ((x N)⁻¹ - 1) * t ^ 2))) := by
        rw [hth_eq N]; simp only [P]; rw [prod_Icc_succ_top (by omega : 1 ≤ N + 1),
          prod_range_succ _ (N + 1), prod_range_succ _ N, hnum, hquad, pow_add t N 2]; field_simp
      rw [ih, sum_range_succ, w312Trivar_eq (by rwa [abs_of_pos ht0]) (hxy N).1 (hxy N).2,
        ← hxN1, ← hyN1, hP_step, hT_step]; ring
  have hP_bd (N : ℕ) : |P N * w312Trivar t (x N) (x N)⁻¹| ≤
      (16 * t ^ 2 / (1 - 9 * t)) * (1 / 4 : ℝ) ^ N := by
    have hPN : |P N| ≤ (1 / 4 : ℝ) ^ N := by
      simp only [P, abs_div, abs_mul, abs_pow, abs_of_pos ht0]
      have hnum : |∏ j ∈ Icc 1 N, x j| ≤ (3 / 2 : ℝ) ^ N := by
        rw [abs_prod]; exact (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (g := fun _ ↦ (3 / 2 : ℝ))
          fun j _ ↦ by rw [abs_of_pos (by linarith [(hx j).1.2.2.2.2.1])]
                       exact (hx j).1.2.2.2.2.2.1).trans_eq (by simp [div_pow])
      have hden : (5 / 8 : ℝ) ^ N ≤ |∏ j ∈ range N, (1 - t * x j)| := by
        rw [abs_prod]
        refine (by rw [prod_const, card_range] :
          (5 / 8 : ℝ) ^ N = ∏ _ ∈ range N, (5 / 8 : ℝ)).trans_le
          (prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_)
        have hp : 5 / 8 ≤ 1 - t * x j := by linarith [(hx j).1.2.2.2.2.2.2]
        rw [abs_of_pos (by linarith)]; exact hp
      exact (by gcongr : t ^ N * |∏ j ∈ Icc 1 N, x j| / |∏ j ∈ range N, (1 - t * x j)| ≤
        t ^ N * (3 / 2 : ℝ) ^ N / (5 / 8 : ℝ) ^ N).trans <| by
        rw [← mul_pow, ← div_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) N
    have hWN := (summable_and_abs_w312Trivar_le (by rwa [abs_of_pos ht0]) (hxy N).1 (hxy N).2).2
    rw [abs_of_pos ht0] at hWN
    rw [abs_mul]; exact (mul_le_mul hPN hWN (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hrem : Filter.Tendsto (fun N : ℕ ↦ P N * w312Trivar t (x N) (x N)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by simpa [Real.norm_eq_abs] using hP_bd N) <| by
      simpa using (tendsto_const_nhds (x := 16 * t ^ 2 / (1 - 9 * t))).mul
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 4 : ℝ)| < 1))
  have hlim : w312Trivar t 1 1 = evalAt S t := by
    simpa [← hiter] using
      (absSummableAt_S_and_hasSum hS ht0 (by linarith)).2.tendsto_sum_nat.add hrem
  exact hlim.symm

private lemma w312Trivar_one_one_eq {t : ℝ} (ht : |t| < 1 / 16) :
    evalAt (catalanAvoid21Series ℚ 3 1 2 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X)) t =
      w312Trivar t 1 1 := by
  have hcat_abs := absSummableAt_catalanAvoid21Series 3 1 2 (by linarith : |t| < 1 / 4)
  obtain ⟨hinv1, hinv_eval⟩ := inv_one_sub_X_props (by linarith : |t| < 1)
  have hc_eval : evalAt (catalanAvoid21Series ℚ 3 1 2) t = t / (1 - t) + w312Trivar t 1 1 := by
    have hs_geom : HasSum (fun n : ℕ ↦ (1 : ℝ) * t ^ (n + 1)) (t / (1 - t)) := by
      simpa [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_abs_lt_one (by linarith : |t| < 1)).mul_left t
    have h11 : Summable fun n : ℕ ↦
        (∑ a ∈ Icc 1 (n + 1), ∑ b ∈ Icc 1 a, (w312 (n + 2) a b : ℝ)) * t ^ (n + 2) :=
      ((summable_and_abs_w312Trivar_le ht (x := 1) (y := 1)
        (by norm_num) (by norm_num)).1.of_norm).congr fun n ↦ by simp
    have hs_w0 : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 a, (w312 (n + 1) a b : ℝ)) * t ^ (n + 1))
        (w312Trivar t 1 1) := by
      have hw : w312Trivar t 1 1 = ∑' n : ℕ,
          (∑ a ∈ Icc 1 (n + 1), ∑ b ∈ Icc 1 a, (w312 (n + 2) a b : ℝ)) * t ^ (n + 2) := by
        rw [w312Trivar_def]; simp only [one_pow, mul_one]
      rw [← _root_.hasSum_nat_add_iff' 1, sum_range_one, hw]; simp only [↓reduceIte, sub_zero]
      simpa only [Nat.succ_ne_zero, ↓reduceIte] using h11.hasSum
    have hmatch : (fun n : ℕ ↦ (c21 3 1 2 (n + 1) : ℝ) * t ^ (n + 1)) = fun n : ℕ ↦
        (1 : ℝ) * t ^ (n + 1) + if n = 0 then (0 : ℝ) else
          (∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 a, (w312 (n + 1) a b : ℝ)) * t ^ (n + 1) := by
      ext n; cases n with
      | zero => have hk := c21_312_eq_one_add_sum_w312 (n := 1) le_rfl; simp at hk; simp [hk]
      | succ m =>
        have hk := c21_312_eq_one_add_sum_w312 (n := m + 2) (by omega)
        rw [show m + 2 - 1 = m + 1 by omega] at hk
        rw [show m + 1 + 1 = m + 2 by omega, hk]; push_cast; ring
    exact (hmatch ▸ hasSum_catalanAvoid21Series_real 3 1 2 (by linarith : |t| < 1 / 4)).unique
      (hs_geom.add hs_w0)
  rw [evalAt_sub hcat_abs ((absSummableAt_X t).mul hinv1), hc_eval, hinv_eval]; ring

/-- Formal `HasSum` expansion in `ℚ⟦X⟧` of `catalanAvoid21Series ℚ 3 1 2 - X / (1 - X)`. -/
theorem hasSum_catalanAvoid21Series_312 :
    HasSum (fun i : ℕ ↦
        PowerSeries.X ^ (i + 2) * (∏ j ∈ Finset.Icc 1 (i + 1), alphaSeries j) *
          Ring.inverse (∏ j ∈ Finset.Icc 1 (i + 2), betaSeries j))
      (catalanAvoid21Series ℚ 3 1 2 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X)) := by
  obtain ⟨S, hS⟩ := exists_hasSum_th312Term
  set C := catalanAvoid21Series ℚ 3 1 2 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X)
  suffices hEq : S = C by rw [← hEq]; exact hS
  by_contra hne; let D := S - C; let d (n : ℕ) : ℝ := ((coeff (R := ℚ) n D) : ℝ)
  have hex : ∃ k : ℕ, coeff (R := ℚ) k D ≠ 0 := by
    by_contra hall; push Not at hall; exact sub_ne_zero.mpr hne (PowerSeries.ext hall)
  let k := Nat.find hex; have hk_ne := Nat.find_spec hex
  have hD_abs : AbsSummableAt D (1 / 32) :=
    (absSummableAt_S_and_hasSum hS (t := 1 / 32) (by norm_num) (by norm_num)).1.sub
      ((absSummableAt_catalanAvoid21Series 3 1 2 (t := 1 / 32) (by norm_num)).sub
        ((absSummableAt_X (1 / 32)).mul (inv_one_sub_X_props (t := 1 / 32) (by norm_num)).1))
  let c (n : ℕ) : ℝ := |d n * (1 / 32 : ℝ) ^ n|; let M : ℝ := ∑' n : ℕ, c n
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ abs_nonneg _
  have hdk_pos : 0 < |d k| := abs_pos.mpr (Rat.cast_ne_zero.mpr hk_ne)
  let t₀ : ℝ := min (1 / 32) (|d k| / (2 * (32 ^ (k + 1) * M + 1)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hdk_pos (by positivity))
  have ht₀_le32 : t₀ ≤ 1 / 32 := min_le_left _ _
  have hD_t0 : AbsSummableAt D t₀ := (absSummableAt_def D t₀).mpr <|
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos ht₀_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀_pos.le ht₀_le32 n) (abs_nonneg _))
      ((absSummableAt_def D (1 / 32)).mp hD_abs)
  have hD_tail : evalAt D t₀ = d k * t₀ ^ k + ∑' m : ℕ, d (m + (k + 1)) * t₀ ^ (m + (k + 1)) := by
    have hsplit := hD_t0.summable.sum_add_tsum_nat_add (k + 1)
    rw [sum_range_succ, sum_eq_zero fun j hj ↦ by
      rw [not_not.mp (Nat.find_min hex (mem_range.mp hj)), Rat.cast_zero, zero_mul], zero_add]
      at hsplit
    exact (evalAt_def D t₀).trans hsplit.symm
  have hterm (m : ℕ) : |d (m + (k + 1)) * t₀ ^ (m + (k + 1))| ≤
      (32 ^ (k + 1) * t₀ ^ (k + 1)) * c (m + (k + 1)) := by
    dsimp only [c]; rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos ht₀_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32), pow_add t₀, pow_add (1 / 32 : ℝ)]
    have h32 : (32 : ℝ) ^ (k + 1) * (1 / 32 : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht₀_pos.le ht₀_le32 m) (by positivity)) (abs_nonneg _)).trans_eq <| by
      linear_combination -|d (m + (k + 1))| * t₀ ^ (k + 1) * (1 / 32 : ℝ) ^ m * h32
  have hs_tail :=
    (_root_.summable_nat_add_iff (k + 1)).mpr ((absSummableAt_def D (1 / 32)).mp hD_abs)
  have hsn : Summable fun m : ℕ ↦ ‖d (m + (k + 1)) * t₀ ^ (m + (k + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa only [Real.norm_eq_abs] using hterm m) (hs_tail.mul_left _)
  have htail_le :
      |∑' m : ℕ, d (m + (k + 1)) * t₀ ^ (m + (k + 1))| ≤ 32 ^ (k + 1) * M * t₀ ^ (k + 1) := by
    have hsub := ((absSummableAt_def D (1 / 32)).mp hD_abs).sum_add_tsum_nat_add (k + 1)
    have hnn : 0 ≤ ∑ j ∈ range (k + 1), c j := sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun m ↦ by
      simpa only [Real.norm_eq_abs] using hterm m) (hs_tail.mul_left _))).trans ?_
    have htail_sum : ∑' i : ℕ, c (i + (k + 1)) ≤ M := by linarith
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left htail_sum (by positivity)).trans_eq (by ring)
  have hD_eval0 : evalAt D t₀ = 0 := by
    have hC0 : AbsSummableAt C t₀ := (absSummableAt_catalanAvoid21Series 3 1 2
      (by rw [abs_of_pos ht₀_pos]; linarith)).sub ((absSummableAt_X t₀).mul
        (inv_one_sub_X_props (by rw [abs_of_pos ht₀_pos]; linarith)).1)
    rw [evalAt_sub (absSummableAt_S_and_hasSum hS ht₀_pos (by linarith)).1 hC0,
      sum_th312Term_real_eq hS ht₀_pos (by linarith),
      w312Trivar_one_one_eq (by rw [abs_of_pos ht₀_pos]; linarith), sub_self]
  have hsmall : 32 ^ (k + 1) * M * t₀ ≤ |d k| / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans <| by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hdk_pos]
  have habs_pos : |d k| * t₀ ^ k ≤ |∑' m : ℕ, d (m + (k + 1)) * t₀ ^ (m + (k + 1))| := by
    have h1 := congrArg abs
      (show d k * t₀ ^ k = -(∑' m : ℕ, d (m + (k + 1)) * t₀ ^ (m + (k + 1))) by linarith)
    rw [abs_mul, abs_pow, abs_of_pos ht₀_pos, abs_neg] at h1; exact h1.le
  have hsmall_pow : 32 ^ (k + 1) * M * t₀ ^ (k + 1) ≤ |d k| / 2 * t₀ ^ k := by
    rw [pow_succ' t₀ k, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  linarith [hdk_pos,
    le_of_mul_le_mul_right (habs_pos.trans (htail_le.trans hsmall_pow)) (pow_pos ht₀_pos k)]

/-- Convergent real `HasSum` Chebyshev `U` generating function for `c_n(31-2)` on
`0 < t < 1 / 4`. -/
theorem c21_312_real_gf_eq_chebyshevU {t : ℝ} (ht0 : 0 < t) (ht4 : t < 1 / 4) :
    HasSum (fun i : ℕ ↦
        (∏ j ∈ Finset.Icc 1 (i + 1),
          (1 + (Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)).eval (chebyshevArg312 t) /
            (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (chebyshevArg312 t))) /
          (Polynomial.Chebyshev.U ℝ ((i + 2 : ℕ) : ℤ)).eval (chebyshevArg312 t))
      ((∑' n : ℕ, (c21 3 1 2 (n + 1) : ℝ) * t ^ (n + 1)) - t / (1 - t)) := by
  have hcat_has := hasSum_catalanAvoid21Series_real 3 1 2 (by rw [abs_of_pos ht0]; linarith)
  have h_eval := (absSummableAt_S_and_hasSum hasSum_catalanAvoid21Series_312 ht0 ht4.le).2
  have hcat_abs := absSummableAt_catalanAvoid21Series 3 1 2 (by rw [abs_of_pos ht0]; linarith)
  obtain ⟨hinv_abs, hinv_eval⟩ := inv_one_sub_X_props (by rw [abs_of_pos ht0]; linarith)
  rw [evalAt_sub hcat_abs ((absSummableAt_X t).mul hinv_abs), ← hcat_has.tsum_eq, hinv_eval]
    at h_eval
  convert h_eval using 1; ext i; exact (th312Term_props i ht0 ht4.le).2.2.1.symm

/-- Convergent `tsum` Chebyshev `U` generating function for `c_n(31-2)` on `0 < t < 1 / 4`. -/
theorem tsum_c21_312_eq_chebyshevU {t : ℝ} (ht0 : 0 < t) (ht4 : t < 1 / 4) :
    (∑' n : ℕ, (c21 3 1 2 (n + 1) : ℝ) * t ^ (n + 1)) =
      t / (1 - t) + ∑' i : ℕ,
        (∏ j ∈ Finset.Icc 1 (i + 1),
          (1 + (Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)).eval (chebyshevArg312 t) /
            (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (chebyshevArg312 t))) /
          (Polynomial.Chebyshev.U ℝ ((i + 2 : ℕ) : ℤ)).eval (chebyshevArg312 t) := by
  linarith [(c21_312_real_gf_eq_chebyshevU ht0 ht4).tsum_eq]

end ChebyshevGF

end Papers.arxiv_2405_12435
