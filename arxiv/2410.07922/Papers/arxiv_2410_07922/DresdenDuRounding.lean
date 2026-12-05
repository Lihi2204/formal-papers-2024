module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v1),
   https://arxiv.org/abs/2410.07922v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.Asymptotics

/-!
# Dresden–Du Nearest-Integer Rounding for $k$-Generalized Fibonacci Numbers

This module formalizes Remark 5.1 of S. R. Mane, *Solutions for
$k$-generalized Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v1`):
* `Papers.arxiv_2410_07922.abs_principalTerm_sub_fibSeq_lt_half`:
  $|P_k(n) - F_k(n)| < \frac{1}{2}$ for every $k \ge 2$ and $n \in \mathbb{N}$ (Theorem 2 of
  Dresden–Du).
* `Papers.arxiv_2410_07922.fibSeq_eq_floor_principalTerm_add_half`:
  $F_k(n) = \lfloor P_k(n) + \frac{1}{2} \rfloor$ for every $k \ge 2$ and $n \in \mathbb{N}$.

## Source correspondence

* Remark 5.1: `abs_principalTerm_sub_fibSeq_lt_half`,
  `fibSeq_eq_floor_principalTerm_add_half`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07922

private lemma principalRoot_two_bounds :
    (1.618 : ℝ) < principalRoot 2 ∧ principalRoot 2 < 1.619 := by
  have hr := isRoot_principalRoot_auxPoly (le_refl 2)
  rw [Polynomial.IsRoot.def, auxPoly_def] at hr
  simp only [Polynomial.eval_sub, Polynomial.eval_add, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.eval_pow, Polynomial.eval_X, map_one, one_mul, Fin.sum_univ_two] at hr
  norm_num at hr
  have hgt : (3 / 2 : ℝ) < principalRoot 2 := by
    have := (principalRoot_bounds (le_refl 2)).1; norm_num at this; linarith
  constructor <;> by_contra hle <;> push Not at hle <;> nlinarith only [hr, hgt, hle]

private lemma principalRoot_three_bounds :
    (1.839 : ℝ) < principalRoot 3 ∧ principalRoot 3 < 1.84 := by
  have hr := isRoot_principalRoot_auxPoly (by omega : 2 ≤ 3)
  rw [Polynomial.IsRoot.def, auxPoly_def] at hr
  simp only [Polynomial.eval_sub, Polynomial.eval_add, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.eval_pow, Polynomial.eval_X, map_one, one_mul, Fin.sum_univ_three] at hr
  norm_num at hr
  have hgt : (7 / 4 : ℝ) < principalRoot 3 := by
    have := (principalRoot_bounds (by omega : 2 ≤ 3)).1; norm_num at this; linarith
  have hdiff : ∀ x y : ℝ, (7 / 4 : ℝ) ≤ x → (7 / 4 : ℝ) ≤ y → x ≤ y →
      x ^ 3 - x ^ 2 - x - 1 ≤ y ^ 3 - y ^ 2 - y - 1 := fun x y hx hy hxy ↦ by
    have hfac : (y ^ 3 - y ^ 2 - y - 1) - (x ^ 3 - x ^ 2 - x - 1) =
        (y - x) * ((x ^ 2 - x) + (y ^ 2 - y) + (x * y - 1)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith only [hx, hy] :
      0 ≤ (x ^ 2 - x) + (y ^ 2 - y) + (x * y - 1))]
  constructor <;> by_contra hle <;> push Not at hle
  · have := hdiff (principalRoot 3) 1.839 hgt.le (by norm_num) hle; norm_num at this; linarith
  · have := hdiff 1.84 (principalRoot 3) (by norm_num) hgt.le hle; norm_num at this; linarith

private lemma four_mul_self_mul_succ_le_five_mul_two_pow {k : ℕ} (hk : 4 ≤ k) :
    4 * k * (k + 1) ≤ 5 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ']; nlinarith only [hm, ih]

private lemma two_pow_mul_two_sub_principalRoot_lt {k : ℕ} (hk : 4 ≤ k) :
    (2 : ℝ) ^ k * (2 - principalRoot k) < 4 / 3 := by
  have hk2 : 2 ≤ k := by omega
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
  have hlo' : 2 * (1 - 1 / (2 : ℝ) ^ k) < principalRoot k := by
    have h2k_eq : 1 / (2 : ℝ) ^ (k - 1) = 2 / (2 : ℝ) ^ k := by
      rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ (k - 1) ≠ 0)]
    linarith [(principalRoot_bounds hk2).1,
      show 2 - 2 / (2 : ℝ) ^ k = 2 * (1 - 1 / (2 : ℝ) ^ k) by ring]
  have hdiv1 : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hpow_lt := pow_lt_pow_left₀ hlo' (by linarith) (by omega : k ≠ 0)
  have hbern : 1 - (k : ℝ) / (2 : ℝ) ^ k ≤ (1 - 1 / (2 : ℝ) ^ k) ^ k := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ -(1 / (2 : ℝ) ^ k)) k
    rwa [show 1 + (k : ℝ) * (-(1 / (2 : ℝ) ^ k)) = 1 - (k : ℝ) / (2 : ℝ) ^ k by ring,
      show 1 + (-(1 / (2 : ℝ) ^ k)) = 1 - 1 / (2 : ℝ) ^ k by ring] at h
  have h4k : (4 : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 := two_mul_le_two_pow (k - 2)
    have h2 : 2 ^ k = 4 * 2 ^ (k - 2) := by rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
    exact_mod_cast (by omega : 4 * k ≤ 2 ^ k)
  have hk_div : (k : ℝ) / (2 : ℝ) ^ k ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpow_gt : (3 / 4 : ℝ) * (2 : ℝ) ^ k < principalRoot k ^ k := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (3 / 4 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ k) ^ k)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
    rw [mul_pow] at hpow_lt; linarith
  have hmul_lt := mul_lt_mul_of_pos_right hpow_gt
    (by linarith [(principalRoot_wolfram_bounds hk2).2] : 0 < 2 - principalRoot k)
  rw [mul_assoc, principalRoot_pow_k_mul_two_sub hk2] at hmul_lt; linarith

private lemma fibSeq_add_eq_two_pow {k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ k - 1) :
    fibSeq k ℝ (k + m) = (2 : ℝ) ^ m := by
  have hrange : Finset.range k = Finset.range ((k - 1) + 1) :=
    congrArg Finset.range (by omega : k = (k - 1) + 1)
  have hsplit1 (f : ℕ → ℝ) :
      (∑ i ∈ Finset.range k, f i) = f 0 + ∑ i ∈ Finset.range (k - 1), f (i + 1) := by
    rw [hrange, Finset.sum_range_succ', add_comm]
  have hsplit2 (f : ℕ → ℝ) :
      (∑ i ∈ Finset.range k, f i) = (∑ i ∈ Finset.range (k - 1), f i) + f (k - 1) := by
    rw [hrange, Finset.sum_range_succ]
  induction m with
  | zero =>
    have hrec := fibSeq_add_order (by omega : 0 < k) ℝ 0
    rw [zero_add, Fin.sum_univ_eq_sum_range (fun i ↦ fibSeq k ℝ (0 + i)), hsplit2] at hrec
    simp_rw [zero_add] at hrec
    have hzero : (∑ i ∈ Finset.range (k - 1), fibSeq k ℝ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ fibSeq_eq_zero_of_lt ℝ (Finset.mem_range.mp hi)
    rw [add_zero, hrec, hzero, zero_add, fibSeq_sub_one (by omega : 0 < k) ℝ, pow_zero]
  | succ r ih =>
    have hr1 := fibSeq_add_order (by omega : 0 < k) ℝ r
    have hr2 := fibSeq_add_order (by omega : 0 < k) ℝ (r + 1)
    rw [add_comm r k, Fin.sum_univ_eq_sum_range (fun i ↦ fibSeq k ℝ (r + i)), hsplit1] at hr1
    rw [add_comm (r + 1) k, ← add_assoc,
      Fin.sum_univ_eq_sum_range (fun i ↦ fibSeq k ℝ (r + 1 + i)), hsplit2] at hr2
    have hshift : (∑ i ∈ Finset.range (k - 1), fibSeq k ℝ (r + 1 + i)) =
        ∑ i ∈ Finset.range (k - 1), fibSeq k ℝ (r + (i + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    rw [show r + 1 + (k - 1) = k + r by omega, ih (by omega), hshift] at hr2
    rw [add_zero, fibSeq_eq_zero_of_lt ℝ (by omega : r < k - 1), zero_add] at hr1
    rw [← add_assoc, hr2, ← hr1, ih (by omega), pow_succ']; ring

private lemma principalTerm_lt_half_of_le_sub_two {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : n ≤ k - 2) :
    principalTerm k n < 1 / 2 := by
  have hgt1 := principalRoot_gt_one hk
  have hpt_le : principalTerm k n ≤ principalTerm k ((k - 2 : ℕ) : ℤ) := by
    rw [principalTerm_def, principalTerm_def]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hgt1.le (by omega))
      (div_pos (sub_pos.mpr hgt1) (k_add_one_mul_principalRoot_sub_two_k_pos hk)).le
  refine hpt_le.trans_lt ?_
  have hpt_eq : principalTerm k ((k - 2 : ℕ) : ℤ) =
      (principalRoot k - 1) / (((k + 1 : ℝ) * principalRoot k - 2 * k) * principalRoot k) := by
    rw [principalTerm_def, show ((k - 2 : ℕ) : ℤ) - (k : ℤ) + 1 = -1 by omega,
      zpow_neg_one, ← div_eq_mul_inv, div_div]
  have hden_pos :=
    mul_pos (k_add_one_mul_principalRoot_sub_two_k_pos hk) (by linarith : 0 < principalRoot k)
  rw [hpt_eq, div_lt_div_iff₀ hden_pos zero_lt_two]
  have hid : (((k : ℝ) + 1) * principalRoot k - 2 * (k : ℝ)) * principalRoot k -
      2 * (principalRoot k - 1) = ((k : ℝ) + 1) * (principalRoot k - 1) ^ 2 - ((k : ℝ) - 1) := by
    ring
  suffices hsq : (k : ℝ) - 1 < ((k : ℝ) + 1) * (principalRoot k - 1) ^ 2 by linarith
  rcases eq_or_lt_of_le hk with rfl | hk3
  · obtain ⟨hlo, _⟩ := principalRoot_two_bounds; norm_num; nlinarith only [hlo]
  · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k - 1) := by
      exact_mod_cast k_add_one_le_two_pow_sub_one hk3
    have hlo : 1 - 1 / ((k : ℝ) + 1) < principalRoot k - 1 := by
      linarith [(principalRoot_bounds hk).1, one_div_le_one_div_of_le hk_pos hk1_le]
    have h1_nonneg : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hk_pos.le; linarith
    have hsq_ge : ((k : ℝ) - 1) / ((k : ℝ) + 1) ≤ (1 - 1 / ((k : ℝ) + 1)) ^ 2 := by
      rw [show 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) by field_simp [hk_pos.ne']; ring,
        div_pow, div_le_div_iff₀ hk_pos (sq_pos_of_pos hk_pos)]
      nlinarith only [hk_pos]
    exact (div_lt_iff₀' hk_pos).mp
      (lt_of_le_of_lt hsq_ge (pow_lt_pow_left₀ hlo h1_nonneg (by omega)))

private lemma abs_principalTerm_add_sub_two_pow_lt_half {k m : ℕ} (hk : 4 ≤ k) (hm : m ≤ k - 1) :
    |principalTerm k ((k + m : ℕ) : ℤ) - (2 : ℝ) ^ m| < 1 / 2 := by
  set δ : ℝ := 2 - principalRoot k
  have hδ_pos : 0 < δ := by
    dsimp [δ]; linarith [(principalRoot_wolfram_bounds (by omega : 2 ≤ k)).2]
  have h2k_δ := two_pow_mul_two_sub_principalRoot_lt hk
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 ^ 4 ≤ 2 ^ k from Nat.pow_le_pow_right (by omega) hk)
  have hδ_lt_12 : δ < 1 / 12 := by linarith [mul_le_mul_of_nonneg_right h16 hδ_pos.le]
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ2_nonneg : 0 ≤ 1 - δ / 2 := by linarith
  have hkk1_δ : (k : ℝ) * ((k : ℝ) + 1) * δ < 5 / 3 := by
    have hnat : (4 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ≤ 5 * (2 : ℝ) ^ k := by
      exact_mod_cast four_mul_self_mul_succ_le_five_mul_two_pow hk
    linarith [mul_le_mul_of_nonneg_right hnat hδ_pos.le]
  have hk1_δ_half : ((k : ℝ) + 1) * δ / 2 < 5 / 24 := by
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (4 : ℝ) ≤ k)
      (by positivity : 0 ≤ ((k : ℝ) + 1) * δ)]
  set den : ℝ := 1 - ((k : ℝ) + 1) * δ / 2
  have hden_gt : 19 / 24 < den := by dsimp [den]; linarith
  have hden_pos : 0 < den := by linarith
  have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hm
  have h2k_sub_1 : (2 : ℝ) ^ (k - 1) * δ < 2 / 3 := by
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
    have h2k_δ' := h2k_δ; rw [hpow] at h2k_δ'; linarith
  have hpt_mul :
      principalTerm k ((k + m : ℕ) : ℤ) * den = (2 : ℝ) ^ m * (1 - δ) * (1 - δ / 2) ^ (m + 1) := by
    rw [principalTerm_def, show ((k + m : ℕ) : ℤ) - (k : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
      zpow_natCast, show principalRoot k = 2 - δ by dsimp [δ]; ring,
      show 2 - δ = 2 * (1 - δ / 2) by ring, mul_pow, pow_succ']
    have hden2 : (k + 1 : ℝ) * (2 * (1 - δ / 2)) - 2 * k = 2 * den := by dsimp [den]; ring
    rw [hden2]; field_simp [(by linarith : 2 * den ≠ 0)]; ring
  rw [abs_lt]; refine ⟨?_, ?_⟩
  · suffices ((2 : ℝ) ^ m - 1 / 2) * den < principalTerm k ((k + m : ℕ) : ℤ) * den by
      linarith [lt_of_mul_lt_mul_right this hden_pos.le]
    have hbern_lo : 1 - ((m : ℝ) + 1) * δ / 2 ≤ (1 - δ / 2) ^ (m + 1) := by
      have h := one_add_mul_le_pow (by linarith : -2 ≤ -(δ / 2)) (m + 1)
      rwa [show 1 + ((m + 1 : ℕ) : ℝ) * (-(δ / 2)) = 1 - ((m : ℝ) + 1) * δ / 2 by push_cast; ring,
        show 1 + (-(δ / 2)) = 1 - δ / 2 by ring] at h
    have hmul_bern := mul_le_mul_of_nonneg_left hbern_lo (by positivity : 0 ≤ (2 : ℝ) ^ m * (1 - δ))
    have hkm : -1 ≤ (k : ℝ) - (m : ℝ) - 2 := by
      linarith [(by exact_mod_cast (by omega : m + 1 ≤ k) : (m : ℝ) + 1 ≤ k)]
    have h3 : -(δ / 2) ≤ (1 - δ) * (1 - ((m : ℝ) + 1) * δ / 2) - den := by
      have hid : (1 - δ) * (1 - ((m : ℝ) + 1) * δ / 2) - den =
          ((k : ℝ) - (m : ℝ) - 2) * δ / 2 + ((m : ℝ) + 1) * δ ^ 2 / 2 := by dsimp [den]; ring
      linarith [mul_le_mul_of_nonneg_right hkm hδ_pos.le,
        show 0 ≤ ((m : ℝ) + 1) * δ ^ 2 / 2 by positivity]
    have hpoly : -((2 : ℝ) ^ m * (δ / 2)) ≤
        (2 : ℝ) ^ m * ((1 - δ) * (1 - ((m : ℝ) + 1) * δ / 2) - den) := by
      linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 : ℝ) ^ m)]
    linarith [mul_le_mul_of_nonneg_right h2m_le hδ_pos.le]
  · set b : ℝ := 1 + ((m : ℝ) + 1) * δ / 2
    suffices principalTerm k ((k + m : ℕ) : ℤ) * (den * b) < ((2 : ℝ) ^ m + 1 / 2) * (den * b) by
      linarith [lt_of_mul_lt_mul_right this (mul_pos hden_pos (by positivity : 0 < b)).le]
    have hbern_hi : (1 - δ / 2) ^ (m + 1) * b ≤ 1 := by
      have h := one_add_mul_le_pow (by linarith : -2 ≤ δ / 2) (m + 1)
      rw [show 1 + ((m + 1 : ℕ) : ℝ) * (δ / 2) = b by dsimp [b]; push_cast; ring] at h
      have hprod : (1 - δ / 2) ^ (m + 1) * (1 + δ / 2) ^ (m + 1) ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by nlinarith only [h1δ2_nonneg, hδ_pos]) (by nlinarith only [hδ_pos])
      exact (mul_le_mul_of_nonneg_left h (pow_nonneg h1δ2_nonneg (m + 1))).trans hprod
    have hD_gt : 19 / 24 < den * b := hden_gt.trans_le (le_mul_of_one_le_right hden_pos.le
      (by dsimp [b]; linarith [show 0 ≤ ((m : ℝ) + 1) * δ / 2 by positivity] : 1 ≤ b))
    have hle_prod : principalTerm k ((k + m : ℕ) : ℤ) * (den * b) ≤ (2 : ℝ) ^ m * (1 - δ) := by
      have h1 : principalTerm k ((k + m : ℕ) : ℤ) * (den * b) =
          (2 : ℝ) ^ m * (1 - δ) * ((1 - δ / 2) ^ (m + 1) * b) := by
        rw [← mul_assoc, hpt_mul]; ring
      rw [h1]; exact (mul_le_mul_of_nonneg_left hbern_hi
        (by positivity : 0 ≤ (2 : ℝ) ^ m * (1 - δ))).trans_eq (mul_one _)
    have hterm1 : (2 : ℝ) ^ m * ((k : ℝ) - (m : ℝ) - 2) * δ / 2 < 1 / 12 := by
      by_cases hm_ge : k - 2 ≤ m
      · have hle0 : (k : ℝ) - (m : ℝ) - 2 ≤ 0 := by
          have := (Nat.cast_le (α := ℝ)).mpr hm_ge
          rw [Nat.cast_sub (by omega : 2 ≤ k)] at this; push_cast at this; linarith
        linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2 : ℝ) ^ m * δ) hle0]
      · have hm_lt := Nat.lt_of_not_le hm_ge; set r : ℕ := k - 2 - m
        have hprod : (2 : ℝ) ^ m * (2 * (r : ℝ)) ≤ (2 : ℝ) ^ (k - 2) :=
          (mul_le_mul_of_nonneg_left
            (by exact_mod_cast two_mul_le_two_pow r : 2 * (r : ℝ) ≤ (2 : ℝ) ^ r)
            (by positivity)).trans_eq (by rw [← pow_add, show m + r = k - 2 by omega])
        have hk4 : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
          rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
        have hr_cast : (r : ℝ) = (k : ℝ) - (m : ℝ) - 2 := by
          rw [Nat.cast_sub hm_lt.le, Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
        have h2k_δ' := h2k_δ; rw [hk4] at h2k_δ'
        rw [← hr_cast]; linarith [mul_le_mul_of_nonneg_right hprod hδ_pos.le]
    have hterm2 : (2 : ℝ) ^ m * ((k : ℝ) + 1) * ((m : ℝ) + 1) * δ ^ 2 / 4 < 5 / 18 := by
      have hb := mul_le_mul (mul_le_mul_of_nonneg_right h2m_le (by positivity : 0 ≤ (k : ℝ) + 1))
        (by exact_mod_cast (by omega : m + 1 ≤ k) : (m : ℝ) + 1 ≤ k) (by positivity) (by positivity)
      have hc : (2 : ℝ) ^ m * ((k : ℝ) + 1) * ((m : ℝ) + 1) * δ ^ 2 ≤
          ((2 : ℝ) ^ (k - 1) * δ) * ((k : ℝ) * ((k : ℝ) + 1) * δ) :=
        (mul_le_mul_of_nonneg_right hb (sq_nonneg δ)).trans_eq (by ring)
      linarith [mul_lt_mul_of_nonneg h2k_sub_1 hkk1_δ (by positivity) (by positivity)]
    have hid : (1 - δ) - den * b =
        ((k : ℝ) - (m : ℝ) - 2) * δ / 2 + ((k : ℝ) + 1) * ((m : ℝ) + 1) * δ ^ 2 / 4 := by
      dsimp [den, b]; ring
    have hnum_lt : (2 : ℝ) ^ m * ((1 - δ) - den * b) < 13 / 36 := by rw [hid]; linarith
    linarith

private lemma abs_sub_lt_half_of_div_bounds {num den target : ℝ} (hden : 0 < den)
    (hlo : (target - 1 / 2) * den < num) (hhi : num < (target + 1 / 2) * den) :
    |num / den - target| < 1 / 2 := by
  have h1 := (lt_div_iff₀ hden).mpr hlo; have h2 := (div_lt_iff₀ hden).mpr hhi
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma principalTerm_add_nat_eq (k m : ℕ) :
    principalTerm k ((k + m : ℕ) : ℤ) =
      ((principalRoot k - 1) * principalRoot k ^ (m + 1)) /
        ((k + 1 : ℝ) * principalRoot k - 2 * k) := by
  rw [principalTerm_def, show ((k + m : ℕ) : ℤ) - (k : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
    zpow_natCast]; ring

private lemma norm_deriv_sq_eq_dresden (k : ℕ) (ζ : ℂ) :
    ‖(k + 1 : ℂ) * ζ - 2 * k‖ ^ 2 =
      (2 * (k : ℝ) - ((k : ℝ) + 1) * ζ.re) ^ 2 + (((k : ℝ) + 1) * ζ.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma norm_secondary_term_lt_of_two_mul_le {k : ℕ} (hk : 2 ≤ k) {j : Fin k}
    (hj0 : (j : ℕ) ≠ 0) {n : ℕ} (hn : 2 * k ≤ n) :
    ‖binetCoeff k j * fibRoot k j ^ n‖ < 1 / (2 * ((k : ℝ) - 1)) := by
  set ζ : ℂ := fibRoot k j; set t : ℝ := 1 - ζ.re
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < t := by dsimp [t]; linarith [fibRoot_re_lt_one hk hj0]
  have hden1_ge : ((k : ℝ) - 1) * (1 + t) ≤ 2 * (k : ℝ) - ((k : ℝ) + 1) * ζ.re := by
    dsimp [t]; nlinarith only [hk_ge, ht_pos]
  have hden1_sq : (((k : ℝ) - 1) * (1 + t)) ^ 2 ≤ ‖(k + 1 : ℂ) * ζ - 2 * k‖ ^ 2 := by
    rw [norm_deriv_sq_eq_dresden]
    linarith [pow_le_pow_left₀ (mul_nonneg (by linarith [hk_ge]) (by positivity)) hden1_ge 2,
      sq_nonneg (((k : ℝ) + 1) * ζ.im)]
  have hden2_sq : (1 + t) ^ 2 ≤ ‖2 - ζ‖ ^ 2 := by
    have h1 : ‖2 - ζ‖ ^ 2 = (1 + t) ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [t]; ring
    linarith [sq_nonneg ζ.im]
  have hquart : 8 * t ≤ (1 + t) ^ 4 := by
    have hid : (1 + t) ^ 4 - 8 * t = (t ^ 2 + 2 * t - 1) ^ 2 + 4 * t ^ 2 := by ring
    nlinarith only [hid, sq_nonneg (t ^ 2 + 2 * t - 1), sq_nonneg t]
  have hprod_lt : 2 * ((k : ℝ) - 1) * ‖ζ - 1‖ < ‖(k + 1 : ℂ) * ζ - 2 * k‖ * ‖2 - ζ‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have hk_sub_sq : 0 < ((k : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith [hk_ge])
    have h1 : (2 * ((k : ℝ) - 1) * ‖ζ - 1‖) ^ 2 < ((k : ℝ) - 1) ^ 2 * (8 * t) := by
      nlinarith only [norm_sub_one_sq_lt_two_mul hk hj0, hk_sub_sq]
    have h2 := mul_le_mul_of_nonneg_left hquart hk_sub_sq.le
    have h3 := mul_le_mul hden1_sq hden2_sq (by positivity) (by positivity)
    linarith [show (2 * ((k : ℝ) - 1) * ‖ζ - 1‖) ^ 2 = 4 * ((k : ℝ) - 1) ^ 2 * ‖ζ - 1‖ ^ 2 by
      ring, show ((k : ℝ) - 1) ^ 2 * (1 + t) ^ 4 = (((k : ℝ) - 1) * (1 + t)) ^ 2 * (1 + t) ^ 2 by
      ring, show ‖(k + 1 : ℂ) * ζ - 2 * k‖ ^ 2 * ‖2 - ζ‖ ^ 2 =
      (‖(k + 1 : ℂ) * ζ - 2 * k‖ * ‖2 - ζ‖) ^ 2 by ring]
  have hnorm_tri : ‖ζ‖ ^ k * ‖2 - ζ‖ = 1 := by
    have hB : (trinomialPoly k ℂ).IsRoot ζ := by
      rw [Polynomial.IsRoot.def, ← X_sub_one_mul_auxPoly, Polynomial.eval_mul]
      exact mul_eq_zero_of_right _ (isRoot_fibRoot_auxPoly hk j)
    rw [Polynomial.IsRoot.def, trinomialPoly_def] at hB
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hB
    have htri : ζ ^ k * (2 - ζ) = 1 := by
      have h1 : ζ ^ (k + 1) - 2 * ζ ^ k + 1 = 0 := hB
      rw [pow_succ] at h1; linear_combination -h1
    simpa [norm_mul, norm_pow] using congrArg norm htri
  have h2ζ_pos : 0 < ‖2 - ζ‖ := by
    by_contra h0
    have : ‖2 - ζ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [this, mul_zero] at hnorm_tri; exact zero_ne_one hnorm_tri
  have hpow_le : ‖ζ‖ ^ (n - k + 1) ≤ 1 / ‖2 - ζ‖ :=
    (pow_le_pow_of_le_one (norm_nonneg ζ) (principalRoot_dominates hk j hj0).1.le
      (by omega)).trans_eq (eq_one_div_of_mul_eq_one_left hnorm_tri)
  have hterm_eq :
      ‖binetCoeff k j * ζ ^ n‖ = (‖ζ - 1‖ / ‖(k + 1 : ℂ) * ζ - 2 * k‖) * ‖ζ‖ ^ (n - k + 1) := by
    rw [binetCoeff_mul_nat_pow hk j n,
      show (n : ℤ) - (k : ℤ) + 1 = ((n - k + 1 : ℕ) : ℤ) by omega,
      zpow_natCast, norm_mul, norm_div, norm_pow]
  have hden_pos := norm_pos_iff.mpr (k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j)
  have h1 : (‖ζ - 1‖ / ‖(k + 1 : ℂ) * ζ - 2 * k‖) * (1 / ‖2 - ζ‖) < 1 / (2 * ((k : ℝ) - 1)) := by
    rw [show (‖ζ - 1‖ / ‖(k + 1 : ℂ) * ζ - 2 * k‖) * (1 / ‖2 - ζ‖) =
        ‖ζ - 1‖ / (‖(k + 1 : ℂ) * ζ - 2 * k‖ * ‖2 - ζ‖) by ring,
      div_lt_div_iff₀ (mul_pos hden_pos h2ζ_pos) (by linarith [hk_ge] : 0 < 2 * ((k : ℝ) - 1))]
    linarith
  linarith [mul_le_mul_of_nonneg_left hpow_le
    (div_nonneg (norm_nonneg _) hden_pos.le : 0 ≤ ‖ζ - 1‖ / ‖(k + 1 : ℂ) * ζ - 2 * k‖)]

/-- Dresden–Du error bound (Theorem 2 of Dresden–Du, Remark 5.1 of `arXiv:2410.07922v1`):
for all $k \ge 2$ and $n \in \mathbb{N}$, $|P_k(n) - F_k(n)| < \frac{1}{2}$. -/
theorem abs_principalTerm_sub_fibSeq_lt_half {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    |principalTerm k n - fibSeq k ℝ n| < 1 / 2 := by
  rcases lt_or_ge n (k - 1) with hlt | hge1
  · rw [fibSeq_eq_zero_of_lt ℝ hlt, sub_zero, abs_of_pos (principalTerm_pos hk n)]
    exact principalTerm_lt_half_of_le_sub_two hk (by omega)
  · rcases eq_or_lt_of_le hge1 with rfl | hgt1
    · rw [fibSeq_sub_one (by omega : 0 < k) ℝ]
      obtain ⟨hlo, hhi⟩ := half_lt_principalTerm_sub_one_lt_one hk
      rw [abs_of_neg (by linarith)]; linarith
    · rcases le_or_gt n (2 * k - 1) with hle2k | hgt2k
      · obtain ⟨m, hm, rfl⟩ : ∃ m ≤ k - 1, n = k + m := ⟨n - k, by omega, by omega⟩
        rw [fibSeq_add_eq_two_pow hk hm]
        rcases eq_or_lt_of_le hk with rfl | hk3
        · obtain ⟨hlo, hhi⟩ := principalRoot_two_bounds
          rw [principalTerm_add_nat_eq 2 m]
          refine abs_sub_lt_half_of_div_bounds
            (k_add_one_mul_principalRoot_sub_two_k_pos (le_refl 2)) ?_ ?_ <;>
            rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
            norm_num at hlo hhi ⊢ <;> nlinarith only [hlo, hhi]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
          · obtain ⟨hlo, hhi⟩ := principalRoot_three_bounds
            have hlo3 := pow_lt_pow_left₀ hlo (by norm_num) (by omega : 3 ≠ 0)
            have hhi3 := pow_lt_pow_left₀ hhi (by linarith) (by omega : 3 ≠ 0)
            rw [principalTerm_add_nat_eq 3 m]
            refine abs_sub_lt_half_of_div_bounds (k_add_one_mul_principalRoot_sub_two_k_pos
              (by omega : 2 ≤ 3)) ?_ ?_ <;>
              rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
              norm_num at hlo hhi hlo3 hhi3 ⊢ <;> nlinarith only [hlo, hhi, hlo3, hhi3]
          · exact abs_principalTerm_add_sub_two_pow_lt_half hk4 hm
      · rw [abs_sub_comm, abs_fibSeq_sub_principalTerm_eq_norm_sum hk n]
        have hk_sub_ne : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
        refine (norm_sum_secondary_lt_of_bound hk n fun j hj0 ↦
          norm_secondary_term_lt_of_two_mul_le hk hj0 (by omega)).trans_eq ?_
        field_simp [hk_sub_ne]

/-- Dresden–Du nearest-integer rounding formula (`\label{eq:Fnk_prin_rnd}` of
`arXiv:2410.07922v1`): for all $k \ge 2$ and $n \in \mathbb{N}$,
$F_k(n) = \lfloor P_k(n) + \frac{1}{2} \rfloor$. -/
theorem fibSeq_eq_floor_principalTerm_add_half {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    fibSeq k ℤ n = ⌊principalTerm k n + 1 / 2⌋ := by
  have hcast : (fibSeq k ℤ n : ℝ) = fibSeq k ℝ n :=
    map_fibSeq (Int.castRingHom ℝ) (by omega : 0 < k) n
  have hlt := abs_lt.mp (abs_principalTerm_sub_fibSeq_lt_half hk n)
  symm; rw [Int.floor_eq_iff, hcast]; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2410_07922
