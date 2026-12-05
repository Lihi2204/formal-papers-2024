module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_11849.InverseSquareSeries

/-!
# Formal Counterexamples to Source Discrepancies in `arXiv:2411.11849v1`

This module records machine-checked Lean 4 counterexamples demonstrating each discrepancy
documented in `README.md#formalization-notes` for the compiled source
`main.tex` (`arXiv:2411.11849v1`):

1. **Half-plane of convergence (`lines 102, 168, 259, 299, 335, 382, 437, 465, 511, 563, 581, 622,
   667`)**: The paper states its infinite series identities for all $z \in \mathbb{C} \setminus
   \mathbb{Z}^-$, whereas:
   - the 2-factor series (`Eq. (1)` / `Theorem 1`, `Theorem 3`, `Theorem 5`, `Lemma 3`,
     `Theorem 7`, `Theorem 9`) diverge at $z = -3/2 \in \mathbb{C} \setminus \mathbb{Z}^-$ (their
     exact open half-plane of convergence is $\mathrm{Re}(z) > -1$);
   - the 3-factor series (`Lemma 4`, `Theorem 11`, `Theorem 13`) diverge at
     $z = -5/2 \in \mathbb{C} \setminus \mathbb{Z}^-$ (their exact open domain of convergence is
     $\mathrm{Re}(z) > -2$ with $z \ne -1$);
   - the 4-factor series (`Lemma 5`, `Theorem 15`, `Theorem 17`) diverge at
     $z = -7/2 \in \mathbb{C} \setminus \mathbb{Z}^-$ (their exact open domain of convergence is
     $\mathrm{Re}(z) > -3$ with $z \notin \{-1, -2\}$).
2. **Missing factor $1/\pi$ in Lemma 2 (`\label{lem.bin}`, line 216)**: At $u = 0, v = 1$,
   $\binom{0}{1/2 - 1} = \binom{0}{-1/2} = \frac{2}{\pi} \ne 2$.
3. **Exponent typo in Theorem 5 (`line 306`)**: For the positive-term series
   $\sum_{n=1}^\infty \frac{1}{n^2}\frac{2^{2n}}{\binom{2n}{n}}(O_n^2 + O_n^{(2)})$, the $n = 1$
   term alone is $4 > \frac{\pi^2}{4}$, and the true sum is $\frac{\pi^4}{4} \ne \frac{\pi^2}{4}$.
-/

@[expose] public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset
open scoped Topology Nat

/-! ### 1. Divergence at $z = -3/2$ in $\mathbb{C} \setminus \mathbb{Z}^-$ -/

/-- The half-integer point $z = -3/2$ lies in $\mathbb{C} \setminus \mathbb{Z}^-$
(`z + k + 1 ≠ 0` for every `k : ℕ`). -/
theorem neg_three_halves_not_neg_natCast (k : ℕ) :
    (-3 / 2 : ℂ) + (k : ℂ) + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, div_ofNat_re, neg_re, one_re, natCast_re, zero_re] at hre
  norm_num at hre
  have h2k : ((2 * k : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
  have hnat : 2 * k = 1 := Nat.cast_injective h2k
  omega

/-- The half-integer point $z = -5/2$ lies in $\mathbb{C} \setminus \mathbb{Z}^-$. -/
theorem neg_five_halves_not_neg_natCast (k : ℕ) :
    (-5 / 2 : ℂ) + (k : ℂ) + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, div_ofNat_re, neg_re, one_re, natCast_re, zero_re] at hre
  norm_num at hre
  have h2k : ((2 * k : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; linarith
  have hnat : 2 * k = 3 := Nat.cast_injective h2k
  omega

/-- The half-integer point $z = -7/2$ lies in $\mathbb{C} \setminus \mathbb{Z}^-$. -/
theorem neg_seven_halves_not_neg_natCast (k : ℕ) :
    (-7 / 2 : ℂ) + (k : ℂ) + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, div_ofNat_re, neg_re, one_re, natCast_re, zero_re] at hre
  norm_num at hre
  have h2k : ((2 * k : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by push_cast; linarith
  have hnat : 2 * k = 5 := Nat.cast_injective h2k
  omega

private lemma neg_one_half_not_neg_natCast (k : ℕ) :
    (-1 / 2 : ℂ) + (k : ℂ) + 1 ≠ 0 :=
  not_neg_natCast_of_neg_one_lt_re (by norm_num) k

private lemma centralBinom_div_four_pow_step (m : ℕ) :
    ((m + 1).centralBinom : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
        ((m.centralBinom : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  have h_inv (n : ℕ) :
      ((2 : ℂ) ^ (2 * n) / (n.centralBinom : ℂ)) =
        (n.factorial : ℂ) / ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) := by
    have h1 := inv_gammaChoose_natCast_sub_half n
    have h2 := inv_gammaChoose_natCast_add_eq_factorial_div_prod n neg_one_half_not_neg_natCast
    have harg : (n : ℂ) - 1 / 2 = (n : ℂ) + (-1 / 2 : ℂ) := by ring
    rw [← h1, harg, h2]
  have h_eq (n : ℕ) :
      ((n.centralBinom : ℂ) / (2 : ℂ) ^ (2 * n)) =
        (∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ))) / (n.factorial : ℂ) := by
    have hinv := congrArg Inv.inv (h_inv n)
    simp only [inv_div] at hinv
    exact hinv
  have hC :
      (((m + 1).centralBinom : ℂ) / (2 : ℂ) ^ (2 * (m + 1))) =
        ((2 * (m : ℂ) + 1) / (2 * (m : ℂ) + 2)) *
          ((m.centralBinom : ℂ) / (2 : ℂ) ^ (2 * m)) := by
    rw [h_eq (m + 1), h_eq m]
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hnotmem, Nat.factorial_succ, div_mul_div_comm,
      div_eq_div_iff]
    · push_cast; ring
    · push_cast
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact mul_ne_zero hm1 hfac
    · have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2m2 : 2 * (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)
      exact mul_ne_zero h2m2 hfac
  have hcast_lhs :
      (((m + 1).centralBinom : ℂ) / (2 : ℂ) ^ (2 * (m + 1))) =
        ((((m + 1).centralBinom : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  have hcast_rhs :
      ((2 * (m : ℂ) + 1) / (2 * (m : ℂ) + 2)) *
          ((m.centralBinom : ℂ) / (2 : ℂ) ^ (2 * m)) =
        ((((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((m.centralBinom : ℝ) / (2 : ℝ) ^ (2 * m)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast_lhs, hcast_rhs] at hC
  exact Complex.ofReal_injective hC

private lemma centralBinom_div_four_pow_sq_mul_le_one (n : ℕ) :
    (2 * (n : ℝ) + 1) * ((n.centralBinom : ℝ) / (2 : ℝ) ^ (2 * n)) ^ 2 ≤ 1 := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ m ih =>
    rw [centralBinom_div_four_pow_step]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsq_nn : 0 ≤ ((m.centralBinom : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 := sq_nonneg _
    have hratio :
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 ≤
          2 * (m : ℝ) + 1 := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    calc
      (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            ((m.centralBinom : ℝ) / (2 : ℝ) ^ (2 * m))) ^ 2
        = ((2 * ((m + 1 : ℕ) : ℝ) + 1) * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2) *
            ((m.centralBinom : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 := by ring
      _ ≤ (2 * (m : ℝ) + 1) * ((m.centralBinom : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 :=
          mul_le_mul_of_nonneg_right hratio hsq_nn
      _ ≤ 1 := ih

private lemma prod_Icc_succ (f : ℕ → ℂ) (r : ℕ) :
    (∏ k ∈ Finset.Icc 1 (r + 1), f k) = f (r + 1) * ∏ k ∈ Finset.Icc 1 r, f k := by
  have hnotmem : r + 1 ∉ Finset.Icc 1 r := by simp
  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert hnotmem]

private lemma prod_Icc_sub_three_halves (n : ℕ) :
    ((-1 / 2 : ℂ) + (n : ℂ)) * ∏ k ∈ Finset.Icc 1 n, ((-3 / 2 : ℂ) + (k : ℂ)) =
      (-1 / 2 : ℂ) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) := by
  induction n with
  | zero => simp
  | succ r ihr =>
    rw [prod_Icc_succ, prod_Icc_succ]
    calc
      ((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
          (((-3 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ∏ k ∈ Finset.Icc 1 r, ((-3 / 2 : ℂ) + (k : ℂ)))
        = ((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            (((-1 / 2 : ℂ) + (r : ℂ)) *
              ∏ k ∈ Finset.Icc 1 r, ((-3 / 2 : ℂ) + (k : ℂ))) := by
          push_cast; ring
      _ = ((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ((-1 / 2 : ℂ) * ∏ k ∈ Finset.Icc 1 r, ((-1 / 2 : ℂ) + (k : ℂ))) := by
          rw [ihr]
      _ = (-1 / 2 : ℂ) *
            (((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
              ∏ k ∈ Finset.Icc 1 r, ((-1 / 2 : ℂ) + (k : ℂ))) := by
          ring

private lemma prod_Icc_add_ne_zero {z : ℂ} (hz : ∀ r : ℕ, z + (r : ℂ) + 1 ≠ 0) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk; rw [Finset.mem_Icc] at hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  simpa [add_comm, add_left_comm, add_assoc] using hz r

private lemma gammaChoose_natCast_sub_three_halves (n : ℕ) :
    gammaChoose ((n : ℂ) + (-3 / 2 : ℂ)) (n : ℂ) =
      -((n.centralBinom : ℂ) / ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1))) := by
  have h1 := inv_gammaChoose_natCast_sub_half n
  have harg : (n : ℂ) - 1 / 2 = (n : ℂ) + (-1 / 2 : ℂ) := by ring
  rw [harg, inv_gammaChoose_natCast_add_eq_factorial_div_prod n neg_one_half_not_neg_natCast] at h1
  have h2 := inv_gammaChoose_natCast_add_eq_factorial_div_prod n neg_three_halves_not_neg_natCast
  have hprod1 := prod_Icc_add_ne_zero neg_one_half_not_neg_natCast n
  have hprod3 := prod_Icc_add_ne_zero neg_three_halves_not_neg_natCast n
  have hcb : (n.centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have hinv3 :
      1 / gammaChoose ((n : ℂ) + (-3 / 2 : ℂ)) (n : ℂ) =
        (-((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1))) / (n.centralBinom : ℂ) := by
    rw [h2, div_eq_div_iff hprod3 hcb]
    have h1_mul :
        (n.factorial : ℂ) * (n.centralBinom : ℂ) =
          (2 : ℂ) ^ (2 * n) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) :=
      (div_eq_div_iff hprod1 hcb).mp h1
    have hrel := prod_Icc_sub_three_halves n
    have hstep : 2 * ((-1 / 2 : ℂ) + (n : ℂ)) = 2 * (n : ℂ) - 1 := by ring
    calc
      (n.factorial : ℂ) * (n.centralBinom : ℂ)
        = (2 : ℂ) ^ (2 * n) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) := h1_mul
      _ = (-2 : ℂ) * (2 : ℂ) ^ (2 * n) *
            ((-1 / 2 : ℂ) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ))) := by ring
      _ = (-2 : ℂ) * (2 : ℂ) ^ (2 * n) *
            (((-1 / 2 : ℂ) + (n : ℂ)) *
              ∏ k ∈ Finset.Icc 1 n, ((-3 / 2 : ℂ) + (k : ℂ))) := by rw [← hrel]
      _ = -((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1)) *
            ∏ k ∈ Finset.Icc 1 n, ((-3 / 2 : ℂ) + (k : ℂ)) := by
          rw [← hstep]; ring
  have hinv_both := congrArg Inv.inv hinv3
  simp only [one_div, inv_inv, inv_div] at hinv_both
  rw [hinv_both, div_neg]

private lemma not_summable_one_div_nat_add_one :
    ¬ Summable (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ))) := by
  intro hs
  have hs' := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp
    (hs.congr fun m ↦ by simp [one_div])
  exact Real.not_summable_natCast_inv hs'

private lemma centralBinom_le_four_pow (n : ℕ) :
    (n.centralBinom : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
  have hcb_pos : (0 : ℝ) < (n.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hsq := centralBinom_div_four_pow_sq_mul_le_one n
  have h1 : ((n.centralBinom : ℝ) / (2 : ℝ) ^ (2 * n)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((n.centralBinom : ℝ) / (2 : ℝ) ^ (2 * n))]
  have h2 : (n.centralBinom : ℝ) / (2 : ℝ) ^ (2 * n) ≤ 1 := by
    nlinarith [div_nonneg hcb_pos.le h2pow_pos.le]
  exact (div_le_one h2pow_pos).mp h2

/-- **Counterexample to Theorem 1 (`Eq. (1)`, lines 102 and 168)**:
at $z = -3/2 \in \mathbb{C} \setminus \mathbb{Z}^-$, the series
$\sum_{n=1}^\infty \frac{1}{n^2 \binom{n + z}{n}}$ diverges because the $n$-th term has modulus
$\ge 1 / n$. -/
theorem not_summable_one_div_sq_mul_gammaChoose_neg_three_halves :
    ¬ Summable
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + (-3 / 2 : ℂ)) ((m + 1 : ℕ) : ℂ))) := by
  intro hs
  have hnorm := hs.norm
  refine not_summable_one_div_nat_add_one (Summable.of_nonneg_of_le
    (fun _ ↦ by positivity) (fun m ↦ ?_) hnorm)
  set n : ℕ := m + 1
  have hn : 1 ≤ n := Nat.succ_pos m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [gammaChoose_natCast_sub_three_halves n]
  have hcb_pos : (0 : ℝ) < (n.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hcast :
      1 / ((n : ℂ) ^ 2 *
          (-((n.centralBinom : ℂ) / ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1))))) =
        -((((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1)) /
          ((n : ℝ) ^ 2 * (n.centralBinom : ℝ)) : ℝ) : ℂ) := by
    have hcbC : (n.centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2powC : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2n1C : 2 * (n : ℂ) - 1 ≠ 0 := by exact_mod_cast h2n1_pos.ne'
    push_cast
    field_simp [hcbC, hnC, h2powC, h2n1C]
  rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcb_le := centralBinom_le_four_pow n
  have hnum_ge : (n : ℝ) * (n.centralBinom : ℝ) ≤ (2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1) := by
    have h1 := mul_le_mul (show (n : ℝ) ≤ 2 * (n : ℝ) - 1 by linarith) hcb_le
      hcb_pos.le h2n1_pos.le
    linarith
  rw [div_le_div_iff₀ hn_pos (by positivity)]
  nlinarith

private lemma prod_Icc_sub_five_halves (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, ((-5 / 2 : ℂ) + (k : ℂ))) *
        ((2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3)) =
      3 * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) := by
  induction n with
  | zero => simp
  | succ r ihr =>
    rw [prod_Icc_succ, prod_Icc_succ]
    have hstep :
        ((-5 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ((2 * ((r + 1 : ℕ) : ℂ) - 1) * (2 * ((r + 1 : ℕ) : ℂ) - 3)) =
          ((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ((2 * (r : ℂ) - 1) * (2 * (r : ℂ) - 3)) := by
      push_cast; ring
    calc
      (((-5 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ∏ k ∈ Finset.Icc 1 r, ((-5 / 2 : ℂ) + (k : ℂ))) *
          ((2 * ((r + 1 : ℕ) : ℂ) - 1) * (2 * ((r + 1 : ℕ) : ℂ) - 3))
        = (((-5 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
              ((2 * ((r + 1 : ℕ) : ℂ) - 1) * (2 * ((r + 1 : ℕ) : ℂ) - 3))) *
            ∏ k ∈ Finset.Icc 1 r, ((-5 / 2 : ℂ) + (k : ℂ)) := by ring
      _ = (((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
              ((2 * (r : ℂ) - 1) * (2 * (r : ℂ) - 3))) *
            ∏ k ∈ Finset.Icc 1 r, ((-5 / 2 : ℂ) + (k : ℂ)) := by rw [hstep]
      _ = ((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ((∏ k ∈ Finset.Icc 1 r, ((-5 / 2 : ℂ) + (k : ℂ))) *
              ((2 * (r : ℂ) - 1) * (2 * (r : ℂ) - 3))) := by ring
      _ = 3 * (((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ∏ k ∈ Finset.Icc 1 r, ((-1 / 2 : ℂ) + (k : ℂ))) := by rw [ihr]; ring

private lemma gammaChoose_natCast_sub_five_halves (n : ℕ) :
    gammaChoose ((n : ℂ) + (-5 / 2 : ℂ)) (n : ℂ) =
      (3 * (n.centralBinom : ℂ)) /
        ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3)) := by
  have h1 := inv_gammaChoose_natCast_sub_half n
  have harg : (n : ℂ) - 1 / 2 = (n : ℂ) + (-1 / 2 : ℂ) := by ring
  rw [harg, inv_gammaChoose_natCast_add_eq_factorial_div_prod n neg_one_half_not_neg_natCast] at h1
  have h2 := inv_gammaChoose_natCast_add_eq_factorial_div_prod n neg_five_halves_not_neg_natCast
  have hprod1 := prod_Icc_add_ne_zero neg_one_half_not_neg_natCast n
  have hprod5 := prod_Icc_add_ne_zero neg_five_halves_not_neg_natCast n
  have hcb : (n.centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have h3 : (3 * (n.centralBinom : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hcb
  have hinv5 :
      1 / gammaChoose ((n : ℂ) + (-5 / 2 : ℂ)) (n : ℂ) =
        ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3)) /
          (3 * (n.centralBinom : ℂ)) := by
    rw [h2, div_eq_div_iff hprod5 h3]
    have h1_mul :
        (n.factorial : ℂ) * (n.centralBinom : ℂ) =
          (2 : ℂ) ^ (2 * n) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) :=
      (div_eq_div_iff hprod1 hcb).mp h1
    have hrel := prod_Icc_sub_five_halves n
    calc
      (n.factorial : ℂ) * (3 * (n.centralBinom : ℂ))
        = 3 * ((n.factorial : ℂ) * (n.centralBinom : ℂ)) := by ring
      _ = (2 : ℂ) ^ (2 * n) * (3 * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ))) := by
          rw [h1_mul]; ring
      _ = ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3)) *
            ∏ k ∈ Finset.Icc 1 n, ((-5 / 2 : ℂ) + (k : ℂ)) := by
          rw [← hrel]; ring
  have hinv_both := congrArg Inv.inv hinv5
  simp only [one_div, inv_inv, inv_div] at hinv_both
  exact hinv_both

/-- **Counterexample to Lemma 4 (`\label{eq.lmcv0zf}`, line 465)**:
at $z = -5/2 \in \mathbb{C} \setminus \mathbb{Z}^-$, the three-factor series
$\sum_{n=1}^\infty \frac{1}{n(n+1)(n+2)\binom{n + z}{n}}$ diverges because the $n$-th term has
modulus $\ge \frac{1}{36n}$ for all $n \ge 2$. -/
theorem not_summable_threeFactor_neg_five_halves :
    ¬ Summable
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + (-5 / 2 : ℂ)) ((m + 1 : ℕ) : ℂ))) := by
  intro hs
  have hshift := (summable_nat_add_iff 1).mpr hs.norm
  have hnot : ¬ Summable (fun m : ℕ ↦ (1 / 36 : ℝ) * (1 / (((m + 2 : ℕ) : ℝ)))) := by
    intro h
    have h' : Summable (fun m : ℕ ↦ 1 / (((m + 1 + 1 : ℕ) : ℝ))) :=
      (h.mul_left 36).congr fun m ↦ by push_cast; field_simp; ring
    exact not_summable_one_div_nat_add_one ((summable_nat_add_iff 1).mp h')
  refine hnot (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hshift)
  set n : ℕ := m + 2
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [show m + 1 + 2 = n + 1 by omega, show m + 1 + 3 = n + 2 by omega,
    gammaChoose_natCast_sub_five_halves n]
  have hcb_pos : (0 : ℝ) < (n.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) - 3 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hcast :
      1 / ((n : ℂ) * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) *
          ((3 * (n.centralBinom : ℂ)) /
            ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3)))) =
        ((((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) /
          (3 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) *
            (n.centralBinom : ℝ)) : ℝ) : ℂ) := by
    have hcbC : (n.centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1C : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2C : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2powC : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2n1C : 2 * (n : ℂ) - 1 ≠ 0 := by exact_mod_cast h2n1_pos.ne'
    have h2n3C : 2 * (n : ℂ) - 3 ≠ 0 := by exact_mod_cast h2n3_pos.ne'
    push_cast
    field_simp [hcbC, hnC, hn1C, hn2C, h2powC, h2n1C, h2n3C]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcb_le := centralBinom_le_four_pow n
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  push_cast
  have hden_le :
      3 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n.centralBinom : ℝ) ≤
        18 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (2 * n) := by
    have h12 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
    have hpoly : 3 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 18 * (n : ℝ) ^ 3 := by
      nlinarith
    exact mul_le_mul hpoly hcb_le hcb_pos.le (by positivity)
  have hnum_ge :
      (n : ℝ) * ((n : ℝ) / 2) * (2 : ℝ) ^ (2 * n) ≤
        (2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by
    have h1 : (n : ℝ) * ((n : ℝ) / 2) ≤ (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 h2pow_pos.le
    linarith
  rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma prod_Icc_sub_seven_halves (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, ((-7 / 2 : ℂ) + (k : ℂ))) *
        ((2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3) * (2 * (n : ℂ) - 5)) =
      (-15 : ℂ) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) := by
  induction n with
  | zero => simp; norm_num
  | succ r ihr =>
    rw [prod_Icc_succ, prod_Icc_succ]
    have hstep :
        ((-7 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ((2 * ((r + 1 : ℕ) : ℂ) - 1) * (2 * ((r + 1 : ℕ) : ℂ) - 3) *
              (2 * ((r + 1 : ℕ) : ℂ) - 5)) =
          ((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ((2 * (r : ℂ) - 1) * (2 * (r : ℂ) - 3) * (2 * (r : ℂ) - 5)) := by
      push_cast; ring
    calc
      (((-7 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ∏ k ∈ Finset.Icc 1 r, ((-7 / 2 : ℂ) + (k : ℂ))) *
          ((2 * ((r + 1 : ℕ) : ℂ) - 1) * (2 * ((r + 1 : ℕ) : ℂ) - 3) *
            (2 * ((r + 1 : ℕ) : ℂ) - 5))
        = (((-7 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
              ((2 * ((r + 1 : ℕ) : ℂ) - 1) * (2 * ((r + 1 : ℕ) : ℂ) - 3) *
                (2 * ((r + 1 : ℕ) : ℂ) - 5))) *
            ∏ k ∈ Finset.Icc 1 r, ((-7 / 2 : ℂ) + (k : ℂ)) := by ring
      _ = (((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
              ((2 * (r : ℂ) - 1) * (2 * (r : ℂ) - 3) * (2 * (r : ℂ) - 5))) *
            ∏ k ∈ Finset.Icc 1 r, ((-7 / 2 : ℂ) + (k : ℂ)) := by rw [hstep]
      _ = ((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ((∏ k ∈ Finset.Icc 1 r, ((-7 / 2 : ℂ) + (k : ℂ))) *
              ((2 * (r : ℂ) - 1) * (2 * (r : ℂ) - 3) * (2 * (r : ℂ) - 5))) := by ring
      _ = (-15 : ℂ) * (((-1 / 2 : ℂ) + ((r + 1 : ℕ) : ℂ)) *
            ∏ k ∈ Finset.Icc 1 r, ((-1 / 2 : ℂ) + (k : ℂ))) := by rw [ihr]; ring

private lemma gammaChoose_natCast_sub_seven_halves (n : ℕ) :
    gammaChoose ((n : ℂ) + (-7 / 2 : ℂ)) (n : ℂ) =
      -((15 * (n.centralBinom : ℂ)) /
        ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3) * (2 * (n : ℂ) - 5))) := by
  have h1 := inv_gammaChoose_natCast_sub_half n
  have harg : (n : ℂ) - 1 / 2 = (n : ℂ) + (-1 / 2 : ℂ) := by ring
  rw [harg, inv_gammaChoose_natCast_add_eq_factorial_div_prod n neg_one_half_not_neg_natCast] at h1
  have h2 := inv_gammaChoose_natCast_add_eq_factorial_div_prod n neg_seven_halves_not_neg_natCast
  have hprod1 := prod_Icc_add_ne_zero neg_one_half_not_neg_natCast n
  have hprod7 := prod_Icc_add_ne_zero neg_seven_halves_not_neg_natCast n
  have hcb : (n.centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have h15 : (-15 * (n.centralBinom : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hcb
  have hinv7 :
      1 / gammaChoose ((n : ℂ) + (-7 / 2 : ℂ)) (n : ℂ) =
        ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3) * (2 * (n : ℂ) - 5)) /
          (-15 * (n.centralBinom : ℂ)) := by
    rw [h2, div_eq_div_iff hprod7 h15]
    have h1_mul :
        (n.factorial : ℂ) * (n.centralBinom : ℂ) =
          (2 : ℂ) ^ (2 * n) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ)) :=
      (div_eq_div_iff hprod1 hcb).mp h1
    have hrel := prod_Icc_sub_seven_halves n
    calc
      (n.factorial : ℂ) * (-15 * (n.centralBinom : ℂ))
        = (-15 : ℂ) * ((n.factorial : ℂ) * (n.centralBinom : ℂ)) := by ring
      _ = (2 : ℂ) ^ (2 * n) *
            ((-15 : ℂ) * ∏ k ∈ Finset.Icc 1 n, ((-1 / 2 : ℂ) + (k : ℂ))) := by
          rw [h1_mul]; ring
      _ = ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3) * (2 * (n : ℂ) - 5)) *
            ∏ k ∈ Finset.Icc 1 n, ((-7 / 2 : ℂ) + (k : ℂ)) := by
          rw [← hrel]; ring
  have hinv_both := congrArg Inv.inv hinv7
  simp only [one_div, inv_inv, inv_div] at hinv_both
  rw [hinv_both]; ring

/-- **Counterexample to Lemma 5 (`\label{eq.vadi1jm}`, line 581)**:
at $z = -7/2 \in \mathbb{C} \setminus \mathbb{Z}^-$, the four-factor series
$\sum_{n=1}^\infty \frac{1}{n(n+1)(n+2)(n+3)\binom{n + z}{n}}$ diverges because the $n$-th term has
modulus $\ge \frac{1}{1080n}$ for all $n \ge 3$. -/
theorem not_summable_fourFactor_neg_seven_halves :
    ¬ Summable
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          ((m + 4 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + (-7 / 2 : ℂ)) ((m + 1 : ℕ) : ℂ))) := by
  intro hs
  have hshift := (summable_nat_add_iff 2).mpr hs.norm
  have hnot : ¬ Summable (fun m : ℕ ↦ (1 / 1080 : ℝ) * (1 / (((m + 3 : ℕ) : ℝ)))) := by
    intro h
    have h' : Summable (fun m : ℕ ↦ 1 / (((m + 2 + 1 : ℕ) : ℝ))) :=
      (h.mul_left 1080).congr fun m ↦ by push_cast; field_simp; ring
    exact not_summable_one_div_nat_add_one ((summable_nat_add_iff 2).mp h')
  refine hnot (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hshift)
  set n : ℕ := m + 3
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [show m + 2 + 2 = n + 1 by omega, show m + 2 + 3 = n + 2 by omega,
    show m + 2 + 4 = n + 3 by omega, gammaChoose_natCast_sub_seven_halves n]
  have hcb_pos : (0 : ℝ) < (n.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) - 3 := by linarith
  have h2n5_pos : (0 : ℝ) < 2 * (n : ℝ) - 5 := by linarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hcast :
      1 / ((n : ℂ) * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ) *
          (-((15 * (n.centralBinom : ℂ)) /
            ((2 : ℂ) ^ (2 * n) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3) *
              (2 * (n : ℂ) - 5))))) =
        -((((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5)) /
          (15 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) *
            (n.centralBinom : ℝ)) : ℝ) : ℂ) := by
    have hcbC : (n.centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1C : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2C : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn3C : ((n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2powC : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2n1C : 2 * (n : ℂ) - 1 ≠ 0 := by exact_mod_cast h2n1_pos.ne'
    have h2n3C : 2 * (n : ℂ) - 3 ≠ 0 := by exact_mod_cast h2n3_pos.ne'
    have h2n5C : 2 * (n : ℂ) - 5 ≠ 0 := by exact_mod_cast h2n5_pos.ne'
    push_cast
    field_simp [hcbC, hnC, hn1C, hn2C, hn3C, h2powC, h2n1C, h2n3C, h2n5C]
  rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcb_le := centralBinom_le_four_pow n
  push_cast
  have hpoly :
      15 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤
        360 * (n : ℝ) ^ 4 := by
    have h12 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have h123 : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ 8 * (n : ℝ) ^ 3 := by
      have := mul_le_mul h12 (show (n : ℝ) + 3 ≤ 2 * (n : ℝ) by linarith) (by positivity)
        (by positivity)
      linarith
    nlinarith
  have hnum_ge :
      (n : ℝ) * (n : ℝ) * ((n : ℝ) / 3) * (2 : ℝ) ^ (2 * n) ≤
        (2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) := by
    have h1 : (n : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by nlinarith
    have h2 : ((n : ℝ) / 3) ≤ 2 * (n : ℝ) - 5 := by linarith
    have h3 : (n : ℝ) * (n : ℝ) * ((n : ℝ) / 3) ≤
        (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 h2pow_pos.le
    linarith
  have hden_le :
      15 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) *
          (n.centralBinom : ℝ) ≤
        360 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n) :=
    mul_le_mul hpoly hcb_le hcb_pos.le (by positivity)
  rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### 2. Missing Factor $1/\pi$ in Lemma 2 (`\label{lem.bin}`, line 216) -/

/-- **Counterexample to Lemma 2, third identity (`\label{lem.bin}`, line 216)**:
at $u = 0, v = 1$, the true value is $\binom{0}{1/2 - 1} = \binom{0}{-1/2} = \frac{2}{\pi}$,
whereas the paper's formula omits $1/\pi$ and evaluates to $2$. -/
theorem gammaChoose_zero_half_sub_one_ne_two :
    gammaChoose (0 : ℂ) (1 / 2 - (1 : ℂ)) ≠ 2 := by
  have h := gammaChoose_natCast_half_sub 0 (v := 1) (by decide)
  norm_num [Nat.centralBinom] at h
  rw [show (1 / 2 - (1 : ℂ)) = -(1 / 2 : ℂ) by ring, h]
  intro h2
  have hpi : (Real.pi : ℂ) = 1 := by
    have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hne] at h2
    linear_combination -(1 / 4 : ℂ) * h2
  have hpiR : Real.pi = 1 := Complex.ofReal_injective hpi
  linarith [Real.two_le_pi]

/-! ### 3. Exponent Typo $\pi^2 / 4$ vs. $\pi^4 / 4$ in Theorem 5 (`line 306`) -/

/-- **Counterexample to Theorem 5, second specialization (`line 306`)**:
the true value of
$\sum_{n=1}^\infty \frac{1}{n^2}\frac{2^{2n}}{\binom{2n}{n}}(O_n^2 + O_n^{(2)})$
is $\frac{\pi^4}{4}$, which strictly exceeds $\frac{\pi^2}{4}$. -/
theorem tsum_theorem5_half_ne_pi_sq_div_four :
    (∑' m : ℕ,
      (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) *
        ((2 : ℝ) ^ (2 * (m + 1)) / ((m + 1).centralBinom : ℝ)) *
        (Harmonic.oddHarmonic (m + 1) 1 ^ 2 + Harmonic.oddHarmonic (m + 1) 2)) ≠
      Real.pi ^ 2 / 4 := by
  rw [tsum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo_real]
  intro h
  have hpi2 : Real.pi ^ 2 = 1 := by
    have hne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hne] at h
    linear_combination h
  nlinarith [Real.two_le_pi]

end Papers.arxiv_2411_11849
