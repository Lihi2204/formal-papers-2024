module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2410_13555.ThetaIdentities

import Papers.arxiv_2410_13555.MainTheorem

/-!
# Corollaries of Theorem 1.1

Formalization of Corollaries 3.0.1–3.0.4 (`\label{cor1}`–`\label{cor4}`) expressing
$8 \psi^2(q^{r(k-r)}) \psi(q^2)$, $4 \psi^2(q^{r(k-r)}) \varphi(q)$,
$\varphi^2(q^{r(k-r)}) \varphi(q^2)$, and $\varphi^2(q^{r(k-r)}) \psi(q)$ as specializations of
Theorem 1.1 (`mainThm3`).

## Main declarations

* `Papers.arxiv_2410_13555.cor1`: Corollary `\label{cor1}`.
* `Papers.arxiv_2410_13555.cor2`: Corollary `\label{cor2}`.
* `Papers.arxiv_2410_13555.cor3`: Corollary `\label{cor3}`.
* `Papers.arxiv_2410_13555.cor4`: Corollary `\label{cor4}`.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Corollaries
  `\ref{cor1}`–`\ref{cor4}` (lines 629–686).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

private lemma odd_sub_of_gcd_cor {k r : ℕ} (hgcd : Nat.gcd (2 * k) (k - r) = 1) :
    (k - r) % 2 = 1 := by
  by_contra h
  have hd : 2 ∣ (k - r) := by omega
  have hdv : 2 ∣ Nat.gcd (2 * k) (k - r) := Nat.dvd_gcd (dvd_mul_right 2 k) hd
  rw [hgcd] at hdv
  omega

private lemma ramanujanF_zpow_one_eq_two_mul_psiC {q : ℂ} (hq1 : ‖q‖ < 1) {n : ℕ}
    (hn : 0 < n) : ramanujanF (q ^ (n : ℤ)) 1 = 2 * psiC (q ^ n) := by
  have hqn : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hn.ne'
  rw [zpow_natCast, ramanujanF_comm, ramanujanF_one_left hqn, ← psiC_def]

private lemma zpow_even_div_four_add_div_two {q : ℂ} {t : ℤ} (ht : t % 2 = 0) :
    q ^ ((2 * t ^ 2 / 4 + 2 * t / 2) / 2) = q ^ (t ^ 2 / 4 + t / 2) := by
  obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero ht
  have h1 : (2 * (2 * m) ^ 2 / 4 + 2 * (2 * m) / 2) / 2 = m ^ 2 + m := by
    have ha : 2 * (2 * m) ^ 2 = 4 * (2 * m ^ 2) := by ring
    have hb : 2 * (2 * m) = 2 * (2 * m) := rfl
    rw [ha, hb]; omega
  have h2 : (2 * m) ^ 2 / 4 + (2 * m) / 2 = m ^ 2 + m := by
    have ha : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
    rw [ha]; omega
  rw [h1, h2]

private lemma zpow_even_div_four {q : ℂ} {t : ℤ} (ht : t % 2 = 0) :
    q ^ ((2 * t ^ 2 / 4) / 2) = q ^ (t ^ 2 / 4) := by
  obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero ht
  have h1 : (2 * (2 * m) ^ 2 / 4) / 2 = m ^ 2 := by
    have ha : 2 * (2 * m) ^ 2 = 4 * (2 * m ^ 2) := by ring
    rw [ha]; omega
  have h2 : (2 * m) ^ 2 / 4 = m ^ 2 := by
    have ha : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
    rw [ha]; omega
  rw [h1, h2]

private lemma zpow_even_add_sq_div_four {q : ℂ} (hq0 : q ≠ 0) {c t : ℤ} (ht : t % 2 = 0) :
    q ^ ((2 * c + 4 * t ^ 2 / 4) / 2) = q ^ c * q ^ (t ^ 2 / 2) := by
  obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero ht
  have h1 : (2 * c + 4 * (2 * m) ^ 2 / 4) / 2 = c + 2 * m ^ 2 := by
    have ha : 4 * (2 * m) ^ 2 = 4 * (4 * m ^ 2) := by ring
    rw [ha]; omega
  have h2 : (2 * m) ^ 2 / 2 = 2 * m ^ 2 := by
    have ha : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
    rw [ha]; omega
  rw [h1, h2, zpow_add₀ hq0]

private lemma zpow_even_add_sq_lin_div_two {q : ℂ} (hq0 : q ≠ 0) {c t : ℤ} (ht : t % 2 = 0) :
    q ^ ((2 * c + 4 * t ^ 2 / 4 + 2 * t / 2) / 2) = q ^ c * q ^ (t ^ 2 / 2 + t / 2) := by
  obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero ht
  have h1 : (2 * c + 4 * (2 * m) ^ 2 / 4 + 2 * (2 * m) / 2) / 2 = c + (2 * m ^ 2 + m) := by
    have ha : 4 * (2 * m) ^ 2 = 4 * (4 * m ^ 2) := by ring
    have hb : 2 * (2 * m) = 2 * (2 * m) := rfl
    rw [ha, hb]; omega
  have h2 : (2 * m) ^ 2 / 2 + (2 * m) / 2 = 2 * m ^ 2 + m := by
    have ha : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
    rw [ha]; omega
  rw [h1, h2, zpow_add₀ hq0]

private lemma ediv_two_eq_of_eq_two_mul {a b : ℤ} (h : a = 2 * b) : a / 2 = b := by
  rw [h]; omega

/-- **Corollary 3.0.1**: Formula for $8 \psi^2(q^{r(k-r)}) \psi(q^2)$. -/
theorem cor1 {k r : ℕ} (hr : 0 < r) (hrk : r < k)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    8 * psiC (q ^ (r * (k - r))) ^ 2 * psiC (q ^ 2) =
      phiC (q ^ (r * (k - r))) *
          (∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
            q ^ (α * (α + 1)) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k - r + 2 * α + 1)))
                (q ^ ((r : ℤ) * (r - 2 * α - 1))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (k + r - 2 * α - 1)))
                (q ^ (((k : ℤ) - r) * (k - r + 2 * α + 1)))) +
        2 * psiC (q ^ (2 * r * (k - r))) *
          ((∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2),
            q ^ ((r : ℤ) * ((k : ℤ) - r) +
                (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 + (-(k : ℤ) + r + 2 * α - 1) / 2) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k - r + 2 * α)))
                (q ^ ((r : ℤ) * (r - 2 * α))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (2 * k + r - 2 * α)))
                (q ^ (((k : ℤ) - r) * (-r + 2 * α)))) +
           (∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2),
            q ^ (((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 + ((k : ℤ) - r - 2 * α + 1) / 2) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k - r - 2 * α + 2)))
                (q ^ ((r : ℤ) * (r + 2 * α - 2))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (r + 2 * α - 2)))
                (q ^ (((k : ℤ) - r) * (2 * k - r - 2 * α + 2))))) := by
  have hrk_pos : 0 < r * (k - r) := Nat.mul_pos hr (Nat.sub_pos_of_lt hrk)
  have h2rk_pos : 0 < 2 * r * (k - r) := by
    rw [mul_assoc]; exact Nat.mul_pos (by decide) hrk_pos
  have hS1 : (0 : ℤ) < (r * (k - r) : ℕ) + 0 := by
    rw [add_zero]; exact Nat.cast_pos.mpr hrk_pos
  have h2S1 : 2 * (((r * (k - r) : ℕ) : ℤ) + 0) = (r : ℤ) * ((k : ℤ) - r) * (2 + 0) := by
    push_cast [hrk.le]; ring
  have hkr_odd : ((k : ℤ) - r) % 2 = 1 := by
    have hnat := odd_sub_of_gcd_cor hgcd2; omega
  have hm := mainThm3 hr hrk hgcd2 (g := (r * (k - r) : ℕ)) (h := 0)
    (u := (r * (k - r) : ℕ)) (v := 0) (i := 2) (j := 0) hS1 hS1 (by norm_num) rfl h2S1
    (ε₁ := 1) (ε₂ := 1) (ε₃ := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hq0 hq1
  dsimp only at hm
  simp only [Int.cast_one, one_mul, sub_self, sub_zero, zero_add, Int.zero_ediv, add_zero,
    zpow_zero, mul_zero, zero_mul, ramanujanFδ_zero] at hm
  have hlhs : ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) 1 *
      ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) 1 * ramanujanF (q ^ (2 : ℤ)) 1 =
      8 * psiC (q ^ (r * (k - r))) ^ 2 * psiC (q ^ 2) := by
    rw [ramanujanF_zpow_one_eq_two_mul_psiC hq1 hrk_pos,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      ramanujanF_zpow_one_eq_two_mul_psiC hq1 (by decide : 0 < 2)]
    ring
  rw [hlhs] at hm
  have hp1 : ((r : ℤ) * ((k : ℤ) - r) * 2 + (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2 =
      ((r * (k - r) : ℕ) : ℤ) := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hp2 : ((r : ℤ) * ((k : ℤ) - r) * 2 - (r * (k - r) : ℕ) + (r * (k - r) : ℕ)) / 2 =
      ((r * (k - r) : ℕ) : ℤ) := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hphi : ramanujanF (q ^ (((r : ℤ) * ((k : ℤ) - r) * 2 +
        (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2))
      (q ^ (((r : ℤ) * ((k : ℤ) - r) * 2 - (r * (k - r) : ℕ) + (r * (k - r) : ℕ)) / 2)) =
      phiC (q ^ (r * (k - r))) := by
    rw [hp1, hp2, zpow_natCast, phiC_def]
  have hp3 : (2 * (r : ℤ) * ((k : ℤ) - r) * 2 + (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2 =
      ((2 * r * (k - r) : ℕ) : ℤ) := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hp4 : (-((r * (k - r) : ℕ) : ℤ) + ((r * (k - r) : ℕ) : ℤ)) / 2 = 0 := by omega
  have hpsi : ramanujanF (q ^ ((2 * (r : ℤ) * ((k : ℤ) - r) * 2 +
        (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2))
      (q ^ ((-((r * (k - r) : ℕ) : ℤ) + ((r * (k - r) : ℕ) : ℤ)) / 2)) =
      2 * psiC (q ^ (2 * r * (k - r))) := by
    rw [hp3, hp4, zpow_zero, ramanujanF_zpow_one_eq_two_mul_psiC hq1 h2rk_pos]
  rw [hphi, hpsi] at hm
  rw [hm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have he0 : α * (α * 2 + 2) / 2 = α * (α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
    have he1 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      (r : ℤ) * (2 * ((k : ℤ) + 2 * α) + 2) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
      2 * ((r : ℤ) * (2 * k - r + 2 * α + 1)))
    have he2 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      (r : ℤ) * (2 * ((k : ℤ) - 2 * α) - 2) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
      2 * ((r : ℤ) * (r - 2 * α - 1)))
    have he3 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      ((k : ℤ) - r) * (2 * ((k : ℤ) - 2 * α) - 2) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
      2 * (((k : ℤ) - r) * (k + r - 2 * α - 1)))
    have he4 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      ((k : ℤ) - r) * (2 * ((k : ℤ) + 2 * α) + 2) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
      2 * (((k : ℤ) - r) * (k - r + 2 * α + 1)))
    rw [he0, he1, he2, he3, he4]
  · refine congrArg (2 * psiC (q ^ (2 * r * (k - r))) * ·) ?_
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : (-(k : ℤ) + r + 2 * α - 1) % 2 = 0 := by omega
      have hqexp : q ^ (((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            2 * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 + 2 * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2) =
          q ^ ((r : ℤ) * ((k : ℤ) - r) + (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
            (-(k : ℤ) + r + 2 * α - 1) / 2) := by
        have hadd : ((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            2 * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 + 2 * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2 =
            (r : ℤ) * ((k : ℤ) - r) +
              (2 * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
                2 * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2 := by
          have hrk_cast : ((r * (k - r) : ℕ) : ℤ) = (r : ℤ) * ((k : ℤ) - r) := by
            push_cast [hrk.le]; ring
          omega
        rw [hadd, zpow_add₀ hq0, zpow_even_div_four_add_div_two ht, ← zpow_add₀ hq0, ← add_assoc]
      have he1 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * (2 * ((k : ℤ) + 2 * α - 1) + 2) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (2 * k - r + 2 * α)))
      have he2 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * (2 * ((k : ℤ) - 2 * α + 1) - 2) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (r - 2 * α)))
      have he3 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * (2 * (2 * (k : ℤ) - 2 * α + 1) - 2) +
          (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (2 * k + r - 2 * α)))
      have he4 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * (2 * (2 * α - 1) + 2) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (-r + 2 * α)))
      rw [hqexp, he1, he2, he3, he4]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : ((k : ℤ) - r - 2 * α + 1) % 2 = 0 := by omega
      have hqexp := zpow_even_div_four_add_div_two (q := q) ht
      have he1 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * (2 * ((k : ℤ) - 2 * α + 1) + 2) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (2 * k - r - 2 * α + 2)))
      have he2 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * (2 * ((k : ℤ) + 2 * α - 1) - 2) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (r + 2 * α - 2)))
      have he3 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * (2 * (2 * α - 1) - 2) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (r + 2 * α - 2)))
      have he4 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * (2 * (2 * (k : ℤ) - 2 * α + 1) + 2) -
          (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (2 * k - r - 2 * α + 2)))
      rw [hqexp, he1, he2, he3, he4]

/-- **Corollary 3.0.2**: Formula for $4 \psi^2(q^{r(k-r)}) \varphi(q)$. -/
theorem cor2 {k r : ℕ} (hr : 0 < r) (hrk : r < k)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    4 * psiC (q ^ (r * (k - r))) ^ 2 * phiC q =
      phiC (q ^ (r * (k - r))) *
          (∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
            q ^ (α ^ 2) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k - r + 2 * α)))
                (q ^ ((r : ℤ) * (r - 2 * α))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (k + r - 2 * α)))
                (q ^ (((k : ℤ) - r) * (k - r + 2 * α)))) +
        2 * psiC (q ^ (2 * r * (k - r))) *
          ((∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2),
            q ^ ((r : ℤ) * ((k : ℤ) - r) + (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k - r + 2 * α - 1)))
                (q ^ ((r : ℤ) * (r - 2 * α + 1))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (2 * k + r - 2 * α + 1)))
                (q ^ (((k : ℤ) - r) * (-r + 2 * α - 1)))) +
           (∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2),
            q ^ (((k : ℤ) - r - 2 * α + 1) ^ 2 / 4) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k - r - 2 * α + 1)))
                (q ^ ((r : ℤ) * (r + 2 * α - 1))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (r + 2 * α - 1)))
                (q ^ (((k : ℤ) - r) * (2 * k - r - 2 * α + 1))))) := by
  have hrk_pos : 0 < r * (k - r) := Nat.mul_pos hr (Nat.sub_pos_of_lt hrk)
  have h2rk_pos : 0 < 2 * r * (k - r) := by
    rw [mul_assoc]; exact Nat.mul_pos (by decide) hrk_pos
  have hS1 : (0 : ℤ) < (r * (k - r) : ℕ) + 0 := by
    rw [add_zero]; exact Nat.cast_pos.mpr hrk_pos
  have h2S1 : 2 * (((r * (k - r) : ℕ) : ℤ) + 0) = (r : ℤ) * ((k : ℤ) - r) * (1 + 1) := by
    push_cast [hrk.le]; ring
  have hkr_odd : ((k : ℤ) - r) % 2 = 1 := by
    have hnat := odd_sub_of_gcd_cor hgcd2; omega
  have hm := mainThm3 hr hrk hgcd2 (g := (r * (k - r) : ℕ)) (h := 0)
    (u := (r * (k - r) : ℕ)) (v := 0) (i := 1) (j := 1) hS1 hS1 (by norm_num) rfl h2S1
    (ε₁ := 1) (ε₂ := 1) (ε₃ := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hq0 hq1
  dsimp only at hm
  simp only [Int.cast_one, one_mul, sub_self, sub_zero, zero_add, Int.zero_ediv, add_zero,
    zpow_zero, mul_zero, zero_mul, zpow_one, ramanujanFδ_zero] at hm
  have hlhs : ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) 1 *
      ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) 1 * ramanujanF q q =
      4 * psiC (q ^ (r * (k - r))) ^ 2 * phiC q := by
    rw [ramanujanF_zpow_one_eq_two_mul_psiC hq1 hrk_pos, ← phiC_def]
    ring
  rw [hlhs] at hm
  have hp1 : ((r : ℤ) * ((k : ℤ) - r) * (1 + 1) + (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2 =
      ((r * (k - r) : ℕ) : ℤ) := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hp2 : ((r : ℤ) * ((k : ℤ) - r) * (1 + 1) - (r * (k - r) : ℕ) + (r * (k - r) : ℕ)) / 2 =
      ((r * (k - r) : ℕ) : ℤ) := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hphi : ramanujanF (q ^ (((r : ℤ) * ((k : ℤ) - r) * (1 + 1) +
        (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2))
      (q ^ (((r : ℤ) * ((k : ℤ) - r) * (1 + 1) -
        (r * (k - r) : ℕ) + (r * (k - r) : ℕ)) / 2)) =
      phiC (q ^ (r * (k - r))) := by
    rw [hp1, hp2, zpow_natCast, phiC_def]
  have hp3 : (2 * (r : ℤ) * ((k : ℤ) - r) * (1 + 1) +
        (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2 =
      ((2 * r * (k - r) : ℕ) : ℤ) := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hp4 : (-((r * (k - r) : ℕ) : ℤ) + ((r * (k - r) : ℕ) : ℤ)) / 2 = 0 := by omega
  have hpsi : ramanujanF (q ^ ((2 * (r : ℤ) * ((k : ℤ) - r) * (1 + 1) +
        (r * (k - r) : ℕ) - (r * (k - r) : ℕ)) / 2))
      (q ^ ((-((r * (k - r) : ℕ) : ℤ) + ((r * (k - r) : ℕ) : ℤ)) / 2)) =
      2 * psiC (q ^ (2 * r * (k - r))) := by
    rw [hp3, hp4, zpow_zero, ramanujanF_zpow_one_eq_two_mul_psiC hq1 h2rk_pos]
  rw [hphi, hpsi] at hm
  rw [hm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have he0 : α * (α * (1 + 1)) / 2 = α ^ 2 := ediv_two_eq_of_eq_two_mul (by ring)
    have he1 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      (r : ℤ) * ((1 + 1) * ((k : ℤ) + 2 * α)) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
      2 * ((r : ℤ) * (2 * k - r + 2 * α)))
    have he2 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      (r : ℤ) * ((1 + 1) * ((k : ℤ) - 2 * α)) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
      2 * ((r : ℤ) * (r - 2 * α)))
    have he3 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      ((k : ℤ) - r) * ((1 + 1) * ((k : ℤ) - 2 * α)) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
      2 * (((k : ℤ) - r) * (k + r - 2 * α)))
    have he4 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
      ((k : ℤ) - r) * ((1 + 1) * ((k : ℤ) + 2 * α)) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
      2 * (((k : ℤ) - r) * (k - r + 2 * α)))
    rw [he0, he1, he2, he3, he4]
  · refine congrArg (2 * psiC (q ^ (2 * r * (k - r))) * ·) ?_
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : (-(k : ℤ) + r + 2 * α - 1) % 2 = 0 := by omega
      have hqexp : q ^ (((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            (1 + 1) * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4) / 2) =
          q ^ ((r : ℤ) * ((k : ℤ) - r) + (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4) := by
        have hadd : ((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            (1 + 1) * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4) / 2 =
            (r : ℤ) * ((k : ℤ) - r) + (2 * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4) / 2 := by
          have hrk_cast : ((r * (k - r) : ℕ) : ℤ) = (r : ℤ) * ((k : ℤ) - r) := by
            push_cast [hrk.le]; ring
          have h11 : (1 + 1 : ℤ) = 2 := rfl
          omega
        rw [hadd, zpow_add₀ hq0, zpow_even_div_four ht, ← zpow_add₀ hq0]
      have he1 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * ((1 + 1) * ((k : ℤ) + 2 * α - 1)) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (2 * k - r + 2 * α - 1)))
      have he2 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * ((1 + 1) * ((k : ℤ) - 2 * α + 1)) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (r - 2 * α + 1)))
      have he3 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * ((1 + 1) * (2 * (k : ℤ) - 2 * α + 1)) +
          (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (2 * k + r - 2 * α + 1)))
      have he4 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * ((1 + 1) * (2 * α - 1)) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (-r + 2 * α - 1)))
      rw [hqexp, he1, he2, he3, he4]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : ((k : ℤ) - r - 2 * α + 1) % 2 = 0 := by omega
      have hqexp : q ^ (((1 + 1 : ℤ) * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4) / 2) =
          q ^ (((k : ℤ) - r - 2 * α + 1) ^ 2 / 4) := by
        rw [show (1 + 1 : ℤ) = 2 by rfl]; exact zpow_even_div_four ht
      have he1 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * ((1 + 1) * ((k : ℤ) - 2 * α + 1)) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (2 * k - r - 2 * α + 1)))
      have he2 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        (r : ℤ) * ((1 + 1) * ((k : ℤ) + 2 * α - 1)) - (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * ((r : ℤ) * (r + 2 * α - 1)))
      have he3 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * ((1 + 1) * (2 * α - 1)) + (r * (k - r) : ℕ) + (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (r + 2 * α - 1)))
      have he4 := ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring :
        ((k : ℤ) - r) * ((1 + 1) * (2 * (k : ℤ) - 2 * α + 1)) -
          (r * (k - r) : ℕ) - (r * (k - r) : ℕ) =
        2 * (((k : ℤ) - r) * (2 * k - r - 2 * α + 1)))
      rw [hqexp, he1, he2, he3, he4]

/-- **Corollary 3.0.3**: Formula for $\varphi^2(q^{r(k-r)}) \varphi(q^2)$. -/
theorem cor3 {k r : ℕ} (hr : 0 < r) (hrk : r < k)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC (q ^ (r * (k - r))) ^ 2 * phiC (q ^ 2) =
      phiC (q ^ (2 * r * (k - r))) *
          (∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
            q ^ (2 * α ^ 2) *
              ramanujanF (q ^ (2 * (r : ℤ) * (k + 2 * α)))
                (q ^ (2 * (r : ℤ) * (k - 2 * α))) *
              ramanujanF (q ^ (2 * ((k : ℤ) - r) * (k - 2 * α)))
                (q ^ (2 * ((k : ℤ) - r) * (k + 2 * α)))) +
        2 * q ^ (r * (k - r)) * psiC (q ^ (4 * r * (k - r))) *
          ((∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2),
            q ^ ((-(k : ℤ) + r + 2 * α - 1) ^ 2 / 2) *
              ramanujanF (q ^ (2 * (r : ℤ) * (k + 2 * α - 1)))
                (q ^ (2 * (r : ℤ) * (k - 2 * α + 1))) *
              ramanujanF (q ^ (2 * ((k : ℤ) - r) * (2 * k - 2 * α + 1)))
                (q ^ (2 * ((k : ℤ) - r) * (2 * α - 1)))) +
           (∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2),
            q ^ (((k : ℤ) - r - 2 * α + 1) ^ 2 / 2) *
              ramanujanF (q ^ (2 * (r : ℤ) * (k - 2 * α + 1)))
                (q ^ (2 * (r : ℤ) * (k + 2 * α - 1))) *
              ramanujanF (q ^ (2 * ((k : ℤ) - r) * (2 * α - 1)))
                (q ^ (2 * ((k : ℤ) - r) * (2 * k - 2 * α + 1))))) := by
  have hrk_pos : 0 < r * (k - r) := Nat.mul_pos hr (Nat.sub_pos_of_lt hrk)
  have h4rk_pos : 0 < 4 * r * (k - r) := by
    rw [mul_assoc]; exact Nat.mul_pos (by decide) hrk_pos
  have hS1 : (0 : ℤ) < (r * (k - r) : ℕ) + (r * (k - r) : ℕ) := by
    have := Nat.cast_pos (α := ℤ).mpr hrk_pos; omega
  have h2S1 : 2 * (((r * (k - r) : ℕ) : ℤ) + (r * (k - r) : ℕ)) =
      (r : ℤ) * ((k : ℤ) - r) * (2 + 2) := by
    push_cast [hrk.le]; ring
  have hkr_odd : ((k : ℤ) - r) % 2 = 1 := by
    have hnat := odd_sub_of_gcd_cor hgcd2; omega
  have hm := mainThm3 hr hrk hgcd2 (g := (r * (k - r) : ℕ)) (h := (r * (k - r) : ℕ))
    (u := (r * (k - r) : ℕ)) (v := (r * (k - r) : ℕ)) (i := 2) (j := 2)
    hS1 hS1 (by norm_num) rfl h2S1
    (ε₁ := 1) (ε₂ := 1) (ε₃ := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hq0 hq1
  dsimp only at hm
  simp only [Int.cast_one, one_mul, sub_self, sub_zero, neg_zero, Int.zero_ediv, add_zero,
    zpow_zero, mul_zero, zero_mul, ramanujanFδ_zero] at hm
  have hlhs : ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) (q ^ ((r * (k - r) : ℕ) : ℤ)) *
      ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) (q ^ ((r * (k - r) : ℕ) : ℤ)) *
      ramanujanF (q ^ (2 : ℤ)) (q ^ (2 : ℤ)) =
      phiC (q ^ (r * (k - r))) ^ 2 * phiC (q ^ 2) := by
    simp only [zpow_natCast, show (q ^ (2 : ℤ)) = q ^ 2 by norm_num, phiC_def]; ring
  rw [hlhs] at hm
  have hp1 : ((r : ℤ) * ((k : ℤ) - r) * (2 + 2)) / 2 = ((2 * r * (k - r) : ℕ) : ℤ) :=
    ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hphi : ramanujanF (q ^ (((r : ℤ) * ((k : ℤ) - r) * (2 + 2)) / 2))
      (q ^ (((r : ℤ) * ((k : ℤ) - r) * (2 + 2)) / 2)) =
      phiC (q ^ (2 * r * (k - r))) := by
    rw [hp1, zpow_natCast, phiC_def]
  have hp2 : (2 * (r : ℤ) * ((k : ℤ) - r) * (2 + 2)) / 2 = ((4 * r * (k - r) : ℕ) : ℤ) :=
    ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hpsi : ramanujanF (q ^ ((2 * (r : ℤ) * ((k : ℤ) - r) * (2 + 2)) / 2)) 1 =
      2 * psiC (q ^ (4 * r * (k - r))) := by
    rw [hp2, ramanujanF_zpow_one_eq_two_mul_psiC hq1 h4rk_pos]
  rw [hphi, hpsi] at hm
  rw [hm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have he0 : α * (α * (2 + 2)) / 2 = 2 * α ^ 2 := ediv_two_eq_of_eq_two_mul (by ring)
    have he1 : (r : ℤ) * ((2 + 2) * ((k : ℤ) + 2 * α)) / 2 = 2 * (r : ℤ) * (k + 2 * α) :=
      ediv_two_eq_of_eq_two_mul (by ring)
    have he2 : (r : ℤ) * ((2 + 2) * ((k : ℤ) - 2 * α)) / 2 = 2 * (r : ℤ) * (k - 2 * α) :=
      ediv_two_eq_of_eq_two_mul (by ring)
    have he3 : ((k : ℤ) - r) * ((2 + 2) * ((k : ℤ) - 2 * α)) / 2 =
        2 * ((k : ℤ) - r) * (k - 2 * α) :=
      ediv_two_eq_of_eq_two_mul (by ring)
    have he4 : ((k : ℤ) - r) * ((2 + 2) * ((k : ℤ) + 2 * α)) / 2 =
        2 * ((k : ℤ) - r) * (k + 2 * α) :=
      ediv_two_eq_of_eq_two_mul (by ring)
    rw [he0, he1, he2, he3, he4]
  · have hqpull : 2 * q ^ (r * (k - r)) * psiC (q ^ (4 * r * (k - r))) =
        2 * psiC (q ^ (4 * r * (k - r))) * q ^ ((r * (k - r) : ℕ) : ℤ) := by
      rw [zpow_natCast]; ring
    rw [hqpull, mul_assoc (2 * psiC (q ^ (4 * r * (k - r))))]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : (-(k : ℤ) + r + 2 * α - 1) % 2 = 0 := by omega
      have hq1_e : ((r * (k - r) : ℕ) : ℤ) + (r * (k - r) : ℕ) =
          2 * ((r * (k - r) : ℕ) : ℤ) := by ring
      have hqexp : q ^ (((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            (2 + 2) * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4) / 2) =
          q ^ ((r * (k - r) : ℕ) : ℤ) * q ^ ((-(k : ℤ) + r + 2 * α - 1) ^ 2 / 2) := by
        rw [hq1_e, show (2 + 2 : ℤ) = 4 by rfl]
        exact zpow_even_add_sq_div_four hq0 ht
      have he1 : (r : ℤ) * ((2 + 2) * ((k : ℤ) + 2 * α - 1)) / 2 =
          2 * (r : ℤ) * (k + 2 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he2 : (r : ℤ) * ((2 + 2) * ((k : ℤ) - 2 * α + 1)) / 2 =
          2 * (r : ℤ) * (k - 2 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he3 : ((k : ℤ) - r) * ((2 + 2) * (2 * (k : ℤ) - 2 * α + 1)) / 2 =
          2 * ((k : ℤ) - r) * (2 * k - 2 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he4 : ((k : ℤ) - r) * ((2 + 2) * (2 * α - 1)) / 2 =
          2 * ((k : ℤ) - r) * (2 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
      rw [hqexp, he1, he2, he3, he4]; ring
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : ((k : ℤ) - r - 2 * α + 1) % 2 = 0 := by omega
      have hq1_e : ((r * (k - r) : ℕ) : ℤ) + (r * (k - r) : ℕ) =
          2 * ((r * (k - r) : ℕ) : ℤ) := by ring
      have hqexp : q ^ (((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            (2 + 2) * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4) / 2) =
          q ^ ((r * (k - r) : ℕ) : ℤ) * q ^ (((k : ℤ) - r - 2 * α + 1) ^ 2 / 2) := by
        rw [hq1_e, show (2 + 2 : ℤ) = 4 by rfl]
        exact zpow_even_add_sq_div_four hq0 ht
      have he1 : (r : ℤ) * ((2 + 2) * ((k : ℤ) - 2 * α + 1)) / 2 =
          2 * (r : ℤ) * (k - 2 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he2 : (r : ℤ) * ((2 + 2) * ((k : ℤ) + 2 * α - 1)) / 2 =
          2 * (r : ℤ) * (k + 2 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he3 : ((k : ℤ) - r) * ((2 + 2) * (2 * α - 1)) / 2 =
          2 * ((k : ℤ) - r) * (2 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he4 : ((k : ℤ) - r) * ((2 + 2) * (2 * (k : ℤ) - 2 * α + 1)) / 2 =
          2 * ((k : ℤ) - r) * (2 * k - 2 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
      rw [hqexp, he1, he2, he3, he4]; ring

/-- **Corollary 3.0.4**: Formula for $\varphi^2(q^{r(k-r)}) \psi(q)$. -/
theorem cor4 {k r : ℕ} (hr : 0 < r) (hrk : r < k)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC (q ^ (r * (k - r))) ^ 2 * psiC q =
      phiC (q ^ (2 * r * (k - r))) *
          (∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
            q ^ (α * (2 * α + 1)) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k + 4 * α + 1)))
                (q ^ ((r : ℤ) * (2 * k - 4 * α - 1))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (2 * k - 4 * α - 1)))
                (q ^ (((k : ℤ) - r) * (2 * k + 4 * α + 1)))) +
        2 * q ^ (r * (k - r)) * psiC (q ^ (4 * r * (k - r))) *
          ((∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2),
            q ^ ((-(k : ℤ) + r + 2 * α - 1) ^ 2 / 2 + (-(k : ℤ) + r + 2 * α - 1) / 2) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k + 4 * α - 1)))
                (q ^ ((r : ℤ) * (2 * k - 4 * α + 1))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (4 * k - 4 * α + 1)))
                (q ^ (((k : ℤ) - r) * (4 * α - 1)))) +
           (∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2),
            q ^ (((k : ℤ) - r - 2 * α + 1) ^ 2 / 2 + ((k : ℤ) - r - 2 * α + 1) / 2) *
              ramanujanF (q ^ ((r : ℤ) * (2 * k - 4 * α + 3)))
                (q ^ ((r : ℤ) * (2 * k + 4 * α - 3))) *
              ramanujanF (q ^ (((k : ℤ) - r) * (4 * α - 3)))
                (q ^ (((k : ℤ) - r) * (4 * k - 4 * α + 3))))) := by
  have hrk_pos : 0 < r * (k - r) := Nat.mul_pos hr (Nat.sub_pos_of_lt hrk)
  have h4rk_pos : 0 < 4 * r * (k - r) := by
    rw [mul_assoc]; exact Nat.mul_pos (by decide) hrk_pos
  have hS1 : (0 : ℤ) < (r * (k - r) : ℕ) + (r * (k - r) : ℕ) := by
    have := Nat.cast_pos (α := ℤ).mpr hrk_pos; omega
  have h2S1 : 2 * (((r * (k - r) : ℕ) : ℤ) + (r * (k - r) : ℕ)) =
      (r : ℤ) * ((k : ℤ) - r) * (3 + 1) := by
    push_cast [hrk.le]; ring
  have hkr_odd : ((k : ℤ) - r) % 2 = 1 := by
    have hnat := odd_sub_of_gcd_cor hgcd2; omega
  have hm := mainThm3 hr hrk hgcd2 (g := (r * (k - r) : ℕ)) (h := (r * (k - r) : ℕ))
    (u := (r * (k - r) : ℕ)) (v := (r * (k - r) : ℕ)) (i := 3) (j := 1)
    hS1 hS1 (by norm_num) rfl h2S1
    (ε₁ := 1) (ε₂ := 1) (ε₃ := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hq0 hq1
  dsimp only at hm
  simp only [Int.cast_one, one_mul, sub_self, sub_zero, neg_zero, Int.zero_ediv, add_zero,
    zpow_zero, mul_zero, zero_mul, ramanujanFδ_zero] at hm
  have hlhs : ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) (q ^ ((r * (k - r) : ℕ) : ℤ)) *
      ramanujanF (q ^ ((r * (k - r) : ℕ) : ℤ)) (q ^ ((r * (k - r) : ℕ) : ℤ)) *
      ramanujanF (q ^ (3 : ℤ)) (q ^ (1 : ℤ)) =
      phiC (q ^ (r * (k - r))) ^ 2 * psiC q := by
    simp only [zpow_natCast, show (q ^ (3 : ℤ)) = q ^ 3 by norm_num, zpow_one,
      ramanujanF_comm (q ^ 3) q, phiC_def, psiC_def]
    ring
  rw [hlhs] at hm
  have hp1 : ((r : ℤ) * ((k : ℤ) - r) * (3 + 1)) / 2 = ((2 * r * (k - r) : ℕ) : ℤ) :=
    ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hphi : ramanujanF (q ^ (((r : ℤ) * ((k : ℤ) - r) * (3 + 1)) / 2))
      (q ^ (((r : ℤ) * ((k : ℤ) - r) * (3 + 1)) / 2)) =
      phiC (q ^ (2 * r * (k - r))) := by
    rw [hp1, zpow_natCast, phiC_def]
  have hp2 : (2 * (r : ℤ) * ((k : ℤ) - r) * (3 + 1)) / 2 = ((4 * r * (k - r) : ℕ) : ℤ) :=
    ediv_two_eq_of_eq_two_mul (by push_cast [hrk.le]; ring)
  have hpsi : ramanujanF (q ^ ((2 * (r : ℤ) * ((k : ℤ) - r) * (3 + 1)) / 2)) 1 =
      2 * psiC (q ^ (4 * r * (k - r))) := by
    rw [hp2, ramanujanF_zpow_one_eq_two_mul_psiC hq1 h4rk_pos]
  rw [hphi, hpsi] at hm
  rw [hm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have he0 : α * (α * (3 + 1) + (3 - 1)) / 2 = α * (2 * α + 1) :=
      ediv_two_eq_of_eq_two_mul (by ring)
    have he1 : (r : ℤ) * ((3 + 1) * ((k : ℤ) + 2 * α) + (3 - 1)) / 2 =
        (r : ℤ) * (2 * k + 4 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
    have he2 : (r : ℤ) * ((3 + 1) * ((k : ℤ) - 2 * α) - (3 - 1)) / 2 =
        (r : ℤ) * (2 * k - 4 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
    have he3 : ((k : ℤ) - r) * ((3 + 1) * ((k : ℤ) - 2 * α) - (3 - 1)) / 2 =
        ((k : ℤ) - r) * (2 * k - 4 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
    have he4 : ((k : ℤ) - r) * ((3 + 1) * ((k : ℤ) + 2 * α) + (3 - 1)) / 2 =
        ((k : ℤ) - r) * (2 * k + 4 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
    rw [he0, he1, he2, he3, he4]
  · have hqpull : 2 * q ^ (r * (k - r)) * psiC (q ^ (4 * r * (k - r))) =
        2 * psiC (q ^ (4 * r * (k - r))) * q ^ ((r * (k - r) : ℕ) : ℤ) := by
      rw [zpow_natCast]; ring
    rw [hqpull, mul_assoc (2 * psiC (q ^ (4 * r * (k - r))))]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : (-(k : ℤ) + r + 2 * α - 1) % 2 = 0 := by omega
      have hq1_e : ((r * (k - r) : ℕ) : ℤ) + (r * (k - r) : ℕ) =
          2 * ((r * (k - r) : ℕ) : ℤ) := by ring
      have hqexp : q ^ (((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            (3 + 1) * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
            (3 - 1) * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2) =
          q ^ ((r * (k - r) : ℕ) : ℤ) *
            q ^ ((-(k : ℤ) + r + 2 * α - 1) ^ 2 / 2 + (-(k : ℤ) + r + 2 * α - 1) / 2) := by
        rw [hq1_e, show (3 + 1 : ℤ) = 4 by rfl, show (3 - 1 : ℤ) = 2 by rfl]
        exact zpow_even_add_sq_lin_div_two hq0 ht
      have he1 : (r : ℤ) * ((3 + 1) * ((k : ℤ) + 2 * α - 1) + (3 - 1)) / 2 =
          (r : ℤ) * (2 * k + 4 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he2 : (r : ℤ) * ((3 + 1) * ((k : ℤ) - 2 * α + 1) - (3 - 1)) / 2 =
          (r : ℤ) * (2 * k - 4 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he3 : ((k : ℤ) - r) * ((3 + 1) * (2 * (k : ℤ) - 2 * α + 1) - (3 - 1)) / 2 =
          ((k : ℤ) - r) * (4 * k - 4 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
      have he4 : ((k : ℤ) - r) * ((3 + 1) * (2 * α - 1) + (3 - 1)) / 2 =
          ((k : ℤ) - r) * (4 * α - 1) := ediv_two_eq_of_eq_two_mul (by ring)
      rw [hqexp, he1, he2, he3, he4]; ring
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ht : ((k : ℤ) - r - 2 * α + 1) % 2 = 0 := by omega
      have hq1_e : ((r * (k - r) : ℕ) : ℤ) + (r * (k - r) : ℕ) =
          2 * ((r * (k - r) : ℕ) : ℤ) := by ring
      have hqexp : q ^ (((r * (k - r) : ℕ) + (r * (k - r) : ℕ) +
            (3 + 1) * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 +
            (3 - 1) * ((k : ℤ) - r - 2 * α + 1) / 2) / 2) =
          q ^ ((r * (k - r) : ℕ) : ℤ) *
            q ^ (((k : ℤ) - r - 2 * α + 1) ^ 2 / 2 + ((k : ℤ) - r - 2 * α + 1) / 2) := by
        rw [hq1_e, show (3 + 1 : ℤ) = 4 by rfl, show (3 - 1 : ℤ) = 2 by rfl]
        exact zpow_even_add_sq_lin_div_two hq0 ht
      have he1 : (r : ℤ) * ((3 + 1) * ((k : ℤ) - 2 * α + 1) + (3 - 1)) / 2 =
          (r : ℤ) * (2 * k - 4 * α + 3) := ediv_two_eq_of_eq_two_mul (by ring)
      have he2 : (r : ℤ) * ((3 + 1) * ((k : ℤ) + 2 * α - 1) - (3 - 1)) / 2 =
          (r : ℤ) * (2 * k + 4 * α - 3) := ediv_two_eq_of_eq_two_mul (by ring)
      have he3 : ((k : ℤ) - r) * ((3 + 1) * (2 * α - 1) - (3 - 1)) / 2 =
          ((k : ℤ) - r) * (4 * α - 3) := ediv_two_eq_of_eq_two_mul (by ring)
      have he4 : ((k : ℤ) - r) * ((3 + 1) * (2 * (k : ℤ) - 2 * α + 1) + (3 - 1)) / 2 =
          ((k : ℤ) - r) * (4 * k - 4 * α + 3) := ediv_two_eq_of_eq_two_mul (by ring)
      rw [hqexp, he1, he2, he3, he4]; ring

end Papers.arxiv_2410_13555
