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
public import Papers.arxiv_2410_13555.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Papers.arxiv_2410_13555.ThetaIdentities
import Papers.arxiv_2410_13555.MainTheorem

/-!
# Products of Two Theta Functions

Formalization of Section 4 of the paper: Corollary `\label{clp2}`
(the eight two-theta product identities `clp2_eq1`–`clp2_eq8`, bundled as `clp2`) and Theorem
4.1 (`\label{thm2}`, `\eqref{thm2eq1}`, `thm2`) giving a general expansion for
$f(q^s, q^t) f(\epsilon q^i, \epsilon q^j)$ when $s + t = r(k - r)(i + j)$.

## Main declarations

* `Papers.arxiv_2410_13555.exists_sq_eq_of_ne_zero_norm_lt_one`:
  complex square-root existence on the punctured open unit disc.
* `Papers.arxiv_2410_13555.eq_of_phiC_mul_eq`: left cancellation by $\varphi(z)$ on the open
  unit disc.
* `Papers.arxiv_2410_13555.clp2_eq1`–`Papers.arxiv_2410_13555.clp2_eq8`,
  `Papers.arxiv_2410_13555.clp2`: the eight two-theta product identities.
* `Papers.arxiv_2410_13555.thm2`: Theorem 4.1 (`\label{thm2}`, `\eqref{thm2eq1}`).

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Section 4, Corollary `\ref{clp2}` (lines
  694–767) and Theorem `\ref{thm2}`
  (`\eqref{thm2eq1}`, lines 781–818).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

/-! ### Square-Root and Cancellation Helpers -/

/-- For any nonzero $q \in \mathbb{C}$ with $\lVert q \rVert < 1$, there exists nonzero
$w \in \mathbb{C}$ satisfying $w^2 = q$ and $\lVert w \rVert < 1$. -/
theorem exists_sq_eq_of_ne_zero_norm_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∃ w : ℂ, w ^ 2 = q ∧ w ≠ 0 ∧ ‖w‖ < 1 := by
  refine ⟨Complex.exp (Complex.log q / 2), ?_, Complex.exp_ne_zero _, ?_⟩
  · rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hq0]
  · have hsq : ‖Complex.exp (Complex.log q / 2)‖ ^ 2 < 1 := by
      rw [← norm_pow, sq, ← Complex.exp_add, add_halves, Complex.exp_log hq0]
      exact hq1
    by_contra h
    push Not at h
    have hge : 1 ≤ ‖Complex.exp (Complex.log q / 2)‖ ^ 2 := by nlinarith
    linarith

/-- Left cancellation by $\varphi(z)$ on the open unit disc $\lVert z \rVert < 1$. -/
theorem eq_of_phiC_mul_eq {z x y : ℂ} (hz : ‖z‖ < 1) (h : phiC z * x = phiC z * y) : x = y :=
  mul_left_cancel₀ (phiC_ne_zero hz) h

private lemma norm_zpow_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {n : ℤ} (hn : 0 < n) :
    ‖q ^ n‖ < 1 := by
  simpa using norm_zpow_mul_zpow_lt_one hq0 hq1 (A := n) (B := 0) (by omega)

private lemma ediv_two_eq_of_eq_two_mul {a b : ℤ} (h : a = 2 * b) : a / 2 = b := by
  rw [h]; omega

private lemma zpow_two_mul_eq {w q : ℂ} (hw2 : w ^ 2 = q) (n : ℤ) : w ^ (2 * n) = q ^ n := by
  rw [zpow_mul, show w ^ (2 : ℤ) = w ^ 2 from zpow_natCast w 2, hw2]

private lemma zpow_eq_of_eq_two_mul {w q : ℂ} (hw2 : w ^ 2 = q) {a b : ℤ} (h : a = 2 * b) :
    w ^ a = q ^ b := by
  rw [h, zpow_two_mul_eq hw2]

private lemma zpow_eq_ediv_two {w q : ℂ} (hw2 : w ^ 2 = q) {a b : ℤ} (h : a = 2 * b) :
    w ^ a = q ^ (a / 2) := by
  rw [zpow_eq_of_eq_two_mul hw2 h, h, Int.mul_ediv_cancel_left _ (by decide)]

private lemma mainThm3_clp2_base {m : ℕ} (hm : 0 < m) {g h i j : ℤ}
    (hS1 : 0 < g + h) (hS3 : 0 < i + j) (h2S1 : 2 * (g + h) = (m : ℤ) * (i + j))
    {ε₃ : ℤ} (hε₃ : ε₃ = 1 ∨ ε₃ = -1) {b : ℂ} (hb0 : b ≠ 0) (hb1 : ‖b‖ < 1) :
    let S₃ : ℤ := i + j
    let D₃ : ℤ := i - j
    let δ₃ : ℤ := (1 - ε₃) / 2
    ramanujanF (-(b ^ 2) ^ g) (-(b ^ 2) ^ h) *
        ramanujanF ((ε₃ : ℂ) * b ^ i) ((ε₃ : ℂ) * b ^ j) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        (-1 : ℂ) ^ (α * δ₃) * b ^ (α * (α * S₃ + D₃) / 2) *
          ramanujanFδ (1 + (m : ℤ) * δ₃)
            (b ^ (((m : ℤ) * (S₃ * ((m : ℤ) + 1 + 2 * α) + D₃) + 2 * (g - h)) / 2))
            (b ^ (((m : ℤ) * (S₃ * ((m : ℤ) + 1 - 2 * α) - D₃) - 2 * (g - h)) / 2)) *
          ramanujanFδ (1 + δ₃)
            (b ^ ((S₃ * ((m : ℤ) + 1 - 2 * α) - D₃ + 2 * (g - h)) / 2))
            (b ^ ((S₃ * ((m : ℤ) + 1 + 2 * α) + D₃ - 2 * (g - h)) / 2)) := by
  have hgcd2 : Nat.gcd (2 * (m + 1)) (m + 1 - m) = 1 := by
    rw [Nat.add_sub_cancel_left]
    exact Nat.gcd_one_right _
  have h2S1' : 2 * (g + h) = (m : ℤ) * (((m + 1 : ℕ) : ℤ) - m) * (i + j) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
    exact h2S1
  have hm3 := mainThm3 hm (Nat.lt_succ_self m) hgcd2 (g := g) (h := h) (u := g) (v := h)
    (i := i) (j := j) hS1 hS1 hS3 rfl h2S1' (ε₁ := -1) (ε₂ := 1) (ε₃ := ε₃)
    (Or.inr rfl) (Or.inl rfl) hε₃ hb0 hb1
  dsimp only at hm3
  have hm_cast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  have hkr_one : (m : ℤ) + 1 - m = 1 := by ring
  have hδ1 : (1 - (-1 : ℤ)) / 2 = 1 := by norm_num
  have hδ2 : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  have hlo : (2 - ((m : ℤ) + 1)) / 2 = (1 - (m : ℤ)) / 2 := by congr 1; ring
  have hhi : ((m : ℤ) + 1) / 2 = (1 + (m : ℤ)) / 2 := by congr 1; ring
  rw [hm_cast, hkr_one, hδ1, hδ2, hlo, hhi] at hm3
  have hvan : ramanujanFδ (1 + 0)
      (b ^ ((2 * (m : ℤ) * 1 * (i + j) + (g - h) - (g - h)) / 2))
      (b ^ ((-(g - h) + (g - h)) / 2)) = 0 := by
    have he0 : (-(g - h) + (g - h)) / 2 = 0 := by simp
    have hnorm : ‖-b ^ ((2 * (m : ℤ) * 1 * (i + j) + (g - h) - (g - h)) / 2)‖ < 1 := by
      have hmS3 : (2 * (m : ℤ) * 1 * (i + j) + (g - h) - (g - h)) / 2 = (m : ℤ) * (i + j) :=
        ediv_two_eq_of_eq_two_mul (by ring)
      rw [hmS3, norm_neg]
      exact norm_zpow_lt_one hb0 hb1 (mul_pos (Int.natCast_pos.mpr hm) hS3)
    rw [add_zero, he0, zpow_zero, ramanujanFδ_one, ramanujanF_comm,
      ramanujanF_neg_one_left hnorm]
  rw [hvan, mul_zero, zero_mul, add_zero] at hm3
  have hphi_exp : ((m : ℤ) * 1 * (i + j) + (g - h) - (g - h)) / 2 = g + h :=
    ediv_two_eq_of_eq_two_mul (by linear_combination -h2S1)
  have hphi_exp' : ((m : ℤ) * 1 * (i + j) - (g - h) + (g - h)) / 2 = g + h :=
    ediv_two_eq_of_eq_two_mul (by linear_combination -h2S1)
  have hphi_fac : ramanujanFδ (1 + 0)
      (b ^ (((m : ℤ) * 1 * (i + j) + (g - h) - (g - h)) / 2))
      (b ^ (((m : ℤ) * 1 * (i + j) - (g - h) + (g - h)) / 2)) = phiC (-b ^ (g + h)) := by
    rw [hphi_exp, hphi_exp', add_zero, ramanujanFδ_one, phiC_def]
  rw [hphi_fac] at hm3
  have hlhs : ramanujanF (((-1 : ℤ) : ℂ) * b ^ g) (((-1 : ℤ) : ℂ) * b ^ h) *
      ramanujanF (((1 : ℤ) : ℂ) * b ^ g) (((1 : ℤ) : ℂ) * b ^ h) =
      phiC (-b ^ (g + h)) * ramanujanF (-(b ^ 2) ^ g) (-(b ^ 2) ^ h) := by
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [mul_comm, entry30_iv (norm_zpow_mul_zpow_lt_one hb0 hb1 hS1), mul_comm]
    have hbg : (b ^ g) ^ 2 = (b ^ 2) ^ g := by
      rw [sq, ← zpow_add₀ hb0, ← two_mul, zpow_two_mul_eq rfl]
    have hbh : (b ^ h) ^ 2 = (b ^ 2) ^ h := by
      rw [sq, ← zpow_add₀ hb0, ← two_mul, zpow_two_mul_eq rfl]
    rw [hbg, hbh, ← zpow_add₀ hb0]
  rw [hlhs, mul_assoc] at hm3
  have hphi_norm : ‖-b ^ (g + h)‖ < 1 := by
    rw [norm_neg]
    exact norm_zpow_lt_one hb0 hb1 hS1
  have hres := eq_of_phiC_mul_eq hphi_norm hm3
  dsimp only
  rw [hres]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsgn1 : (1 : ℤ) + 0 + (m : ℤ) * ((1 - ε₃) / 2) = 1 + (m : ℤ) * ((1 - ε₃) / 2) := by ring
  have hsgn2 : (1 : ℤ) + 0 + (1 - ε₃) / 2 = 1 + (1 - ε₃) / 2 := by ring
  have he1 : (m : ℤ) * ((i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j)) + (g - h) + (g - h) =
      (m : ℤ) * ((i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j)) + 2 * (g - h) := by ring
  have he2 : (m : ℤ) * ((i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j)) - (g - h) - (g - h) =
      (m : ℤ) * ((i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j)) - 2 * (g - h) := by ring
  have he3 : 1 * ((i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j)) + (g - h) + (g - h) =
      (i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j) + 2 * (g - h) := by ring
  have he4 : 1 * ((i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j)) - (g - h) - (g - h) =
      (i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j) - 2 * (g - h) := by ring
  rw [hsgn1, hsgn2, he1, he2, he3, he4]

private lemma mainThm3_clp2_sq_eps1 {m : ℕ} (hm : 0 < m) {g h i j : ℤ}
    (hS1 : 0 < g + h) (hS3 : 0 < i + j) (hgh : g + h = (m : ℤ) * (i + j))
    (hS3_ev : (i + j) % 2 = 0) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ramanujanF (-q ^ g) (-q ^ h) * ramanujanF (q ^ i) (q ^ j) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ ((α * (α * (i + j) + (i - j))) / 2) *
          ramanujanF
            (-q ^ (((m : ℤ) * ((i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j)) + (g - h)) / 2))
            (-q ^ (((m : ℤ) * ((i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j)) - (g - h)) / 2)) *
          ramanujanF
            (-q ^ (((i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j) + (g - h)) / 2))
            (-q ^ (((i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j) - (g - h)) / 2)) := by
  obtain ⟨w, hw2, hw0, hw1⟩ := exists_sq_eq_of_ne_zero_norm_lt_one hq0 hq1
  have hbase := mainThm3_clp2_base hm hS1 (i := 2 * i) (j := 2 * j) (by omega)
    (by linear_combination 2 * hgh) (ε₃ := 1) (Or.inl rfl) hw0 hw1
  dsimp only at hbase
  rw [hw2, Int.cast_one, one_mul, one_mul, zpow_two_mul_eq hw2, zpow_two_mul_eq hw2] at hbase
  rw [hbase]
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hS3_ev
  obtain ⟨b, hb⟩ : (2 : ℤ) ∣ i - j := ⟨a - j, by linear_combination ha⟩
  obtain ⟨c, hc⟩ : (2 : ℤ) ∣ g - h := ⟨(m : ℤ) * a - h, by linear_combination hgh + (m : ℤ) * ha⟩
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hδ : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  simp only [hδ, mul_zero, add_zero, zpow_zero, one_mul, ramanujanFδ_one]
  have h0 : α * (α * (2 * i + 2 * j) + (2 * i - 2 * j)) / 2 = 2 * (α * (α * a + b)) :=
    ediv_two_eq_of_eq_two_mul (by linear_combination 2 * α ^ 2 * ha + 2 * α * hb)
  have h0' : α * (α * (i + j) + (i - j)) = 2 * (α * (α * a + b)) := by
    linear_combination α ^ 2 * ha + α * hb
  have h1 : ((m : ℤ) * ((2 * i + 2 * j) * ((m : ℤ) + 1 + 2 * α) + (2 * i - 2 * j)) +
      2 * (g - h)) / 2 = 2 * ((m : ℤ) * (a * ((m : ℤ) + 1 + 2 * α) + b) + c) :=
    ediv_two_eq_of_eq_two_mul (by
      linear_combination 2 * (m : ℤ) * ((m : ℤ) + 1 + 2 * α) * ha + 2 * (m : ℤ) * hb + 2 * hc)
  have h1' : (m : ℤ) * ((i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j)) + (g - h) =
      2 * ((m : ℤ) * (a * ((m : ℤ) + 1 + 2 * α) + b) + c) := by
    linear_combination (m : ℤ) * ((m : ℤ) + 1 + 2 * α) * ha + (m : ℤ) * hb + hc
  have h2 : ((m : ℤ) * ((2 * i + 2 * j) * ((m : ℤ) + 1 - 2 * α) - (2 * i - 2 * j)) -
      2 * (g - h)) / 2 = 2 * ((m : ℤ) * (a * ((m : ℤ) + 1 - 2 * α) - b) - c) :=
    ediv_two_eq_of_eq_two_mul (by
      linear_combination 2 * (m : ℤ) * ((m : ℤ) + 1 - 2 * α) * ha - 2 * (m : ℤ) * hb - 2 * hc)
  have h2' : (m : ℤ) * ((i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j)) - (g - h) =
      2 * ((m : ℤ) * (a * ((m : ℤ) + 1 - 2 * α) - b) - c) := by
    linear_combination (m : ℤ) * ((m : ℤ) + 1 - 2 * α) * ha - (m : ℤ) * hb - hc
  have h3 : ((2 * i + 2 * j) * ((m : ℤ) + 1 - 2 * α) - (2 * i - 2 * j) + 2 * (g - h)) / 2 =
      2 * (a * ((m : ℤ) + 1 - 2 * α) - b + c) :=
    ediv_two_eq_of_eq_two_mul (by
      linear_combination 2 * ((m : ℤ) + 1 - 2 * α) * ha - 2 * hb + 2 * hc)
  have h3' : (i + j) * ((m : ℤ) + 1 - 2 * α) - (i - j) + (g - h) =
      2 * (a * ((m : ℤ) + 1 - 2 * α) - b + c) := by
    linear_combination ((m : ℤ) + 1 - 2 * α) * ha - hb + hc
  have h4 : ((2 * i + 2 * j) * ((m : ℤ) + 1 + 2 * α) + (2 * i - 2 * j) - 2 * (g - h)) / 2 =
      2 * (a * ((m : ℤ) + 1 + 2 * α) + b - c) :=
    ediv_two_eq_of_eq_two_mul (by
      linear_combination 2 * ((m : ℤ) + 1 + 2 * α) * ha + 2 * hb - 2 * hc)
  have h4' : (i + j) * ((m : ℤ) + 1 + 2 * α) + (i - j) - (g - h) =
      2 * (a * ((m : ℤ) + 1 + 2 * α) + b - c) := by
    linear_combination ((m : ℤ) + 1 + 2 * α) * ha + hb - hc
  rw [h0, zpow_two_mul_eq hw2, h0', Int.mul_ediv_cancel_left _ (by decide),
    h1, zpow_two_mul_eq hw2, h1', Int.mul_ediv_cancel_left _ (by decide),
    h2, zpow_two_mul_eq hw2, h2', Int.mul_ediv_cancel_left _ (by decide),
    h3, zpow_two_mul_eq hw2, h3', Int.mul_ediv_cancel_left _ (by decide),
    h4, zpow_two_mul_eq hw2, h4', Int.mul_ediv_cancel_left _ (by decide)]

/-! ### Corollary `clp2`: Eight Identities for Products of Two Theta Functions -/

/-- **Corollary 4.0.1, Eq. 1**: Identity for $\varphi(-q^m)\varphi(q)$. -/
theorem clp2_eq1 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC (-q ^ m) * phiC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (α ^ 2) *
          ramanujanF (-q ^ ((m : ℤ) * ((m : ℤ) + 1 + 2 * α)))
            (-q ^ ((m : ℤ) * ((m : ℤ) + 1 - 2 * α))) *
          ramanujanF (-q ^ ((m : ℤ) + 1 - 2 * α)) (-q ^ ((m : ℤ) + 1 + 2 * α)) := by
  have h := mainThm3_clp2_sq_eps1 hm (g := m) (h := m) (i := 1) (j := 1) (by omega)
    (by norm_num) (by ring) (by decide) hq0 hq1
  rw [zpow_natCast, zpow_one, ← phiC_def, ← phiC_def] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ediv_two_eq_of_eq_two_mul (by ring : α * (α * (1 + 1) + (1 - 1)) = 2 * α ^ 2),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((1 + 1) * ((m : ℤ) + 1 + 2 * α) + (1 - 1)) + ((m : ℤ) - m) =
        2 * ((m : ℤ) * ((m : ℤ) + 1 + 2 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((1 + 1) * ((m : ℤ) + 1 - 2 * α) - (1 - 1)) - ((m : ℤ) - m) =
        2 * ((m : ℤ) * ((m : ℤ) + 1 - 2 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (1 + 1) * ((m : ℤ) + 1 - 2 * α) - (1 - 1) + ((m : ℤ) - m) = 2 * ((m : ℤ) + 1 - 2 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (1 + 1) * ((m : ℤ) + 1 + 2 * α) + (1 - 1) - ((m : ℤ) - m) = 2 * ((m : ℤ) + 1 + 2 * α))]

/-- **Corollary 4.0.1, Eq. 2**: Identity for $\psi(-q^m)\psi(q)$. -/
theorem clp2_eq2 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC (-q ^ m) * psiC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2 + α) *
          ramanujanF (-q ^ (2 * (m : ℤ) * ((m : ℤ) + 2 * α + 2)))
            (-q ^ (2 * (m : ℤ) * ((m : ℤ) - 2 * α))) *
          ramanujanF (-q ^ (3 * (m : ℤ) + 1 - 4 * α)) (-q ^ ((m : ℤ) + 3 + 4 * α)) := by
  have h := mainThm3_clp2_sq_eps1 hm (g := 3 * (m : ℤ)) (h := m) (i := 3) (j := 1) (by omega)
    (by norm_num) (by ring) (by decide) hq0 hq1
  have hlhs : ramanujanF (-q ^ (3 * (m : ℤ))) (-q ^ (m : ℤ)) *
      ramanujanF (q ^ (3 : ℤ)) (q ^ (1 : ℤ)) = psiC (-q ^ m) * psiC q := by
    rw [show (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_one,
      ramanujanF_comm (-q ^ (3 * m)) (-q ^ m),
      show -q ^ (3 * m) = (-q ^ m) ^ 3 by rw [show 3 * m = m * 3 by ring, pow_mul]; ring,
      ← psiC_def, ramanujanF_comm (q ^ 3) q, ← psiC_def]
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ediv_two_eq_of_eq_two_mul (by ring : α * (α * (3 + 1) + (3 - 1)) = 2 * (2 * α ^ 2 + α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((3 + 1) * ((m : ℤ) + 1 + 2 * α) + (3 - 1)) + (3 * (m : ℤ) - m) =
        2 * (2 * (m : ℤ) * ((m : ℤ) + 2 * α + 2))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((3 + 1) * ((m : ℤ) + 1 - 2 * α) - (3 - 1)) - (3 * (m : ℤ) - m) =
        2 * (2 * (m : ℤ) * ((m : ℤ) - 2 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (3 + 1) * ((m : ℤ) + 1 - 2 * α) - (3 - 1) + (3 * (m : ℤ) - m) =
        2 * (3 * (m : ℤ) + 1 - 4 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (3 + 1) * ((m : ℤ) + 1 + 2 * α) + (3 - 1) - (3 * (m : ℤ) - m) =
        2 * ((m : ℤ) + 3 + 4 * α))]

/-- **Corollary 4.0.1, Eq. 3**: Identity for $f(-q^m) f(-q)$. -/
theorem clp2_eq3 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    fNegC (q ^ m) * fNegC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        (-1 : ℂ) ^ α * q ^ (α * (3 * α + 1) / 2) *
          ramanujanFδ ((m : ℤ) + 1)
            (q ^ ((m : ℤ) * (3 * (m : ℤ) + 6 * α + 5) / 2))
            (q ^ ((m : ℤ) * (3 * (m : ℤ) - 6 * α + 1) / 2)) *
          ramanujanF (q ^ (2 * (m : ℤ) + 1 - 3 * α)) (q ^ (2 + (m : ℤ) + 3 * α)) := by
  obtain ⟨w, hw2, hw0, hw1⟩ := exists_sq_eq_of_ne_zero_norm_lt_one hq0 hq1
  have h := mainThm3_clp2_base hm (g := 2 * (m : ℤ)) (h := m) (i := 4) (j := 2) (by omega)
    (by norm_num) (by ring) (ε₃ := -1) (Or.inr rfl) hw0 hw1
  dsimp only at h
  have hlhs : ramanujanF (-(w ^ 2) ^ (2 * (m : ℤ))) (-(w ^ 2) ^ (m : ℤ)) *
      ramanujanF (((-1 : ℤ) : ℂ) * w ^ (4 : ℤ)) (((-1 : ℤ) : ℂ) * w ^ (2 : ℤ)) =
      fNegC (q ^ m) * fNegC q := by
    rw [hw2, Int.cast_neg, Int.cast_one, neg_mul, neg_mul, one_mul, one_mul,
      show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      show w ^ (4 : ℤ) = q ^ 2 from by
        rw [show (4 : ℤ) = 2 * 2 by rfl, zpow_two_mul_eq hw2]; norm_num,
      show w ^ (2 : ℤ) = q from by
        rw [show w ^ (2 : ℤ) = w ^ 2 from zpow_natCast w 2, hw2],
      ramanujanF_comm (-q ^ (2 * m)) (-q ^ m),
      show -q ^ (2 * m) = -(q ^ m) ^ 2 by rw [show 2 * m = m * 2 by ring, pow_mul],
      ← fNegC_def, ramanujanF_comm (-q ^ 2) (-q), ← fNegC_def]
  rw [hlhs] at h
  rw [h]
  obtain ⟨tm, htm⟩ := (Int.even_mul_succ_self (m : ℤ)).two_dvd
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hδ : (1 - (-1 : ℤ)) / 2 = 1 := by norm_num
  rw [hδ, mul_one, show (1 : ℤ) + (m : ℤ) * 1 = (m : ℤ) + 1 by ring,
    show (1 : ℤ) + 1 = 2 by rfl, ramanujanFδ_even (rfl : (2 : ℤ) % 2 = 0)]
  obtain ⟨tα, htα⟩ := (Int.even_mul_succ_self α).two_dvd
  have hq0_e : α * (α * (4 + 2) + (4 - 2)) / 2 = α * (3 * α + 1) :=
    ediv_two_eq_of_eq_two_mul (by ring)
  have hq0_d : α * (3 * α + 1) = 2 * (tα + α ^ 2) := by linear_combination htα
  have hq1_e : ((m : ℤ) * ((4 + 2) * ((m : ℤ) + 1 + 2 * α) + (4 - 2)) + 2 * (2 * m - m)) / 2 =
      (m : ℤ) * (3 * (m : ℤ) + 6 * α + 5) := ediv_two_eq_of_eq_two_mul (by ring)
  have hq1_d : (m : ℤ) * (3 * (m : ℤ) + 6 * α + 5) =
      2 * (tm + (m : ℤ) ^ 2 + 2 * m + 3 * m * α) := by linear_combination htm
  have hq2_e : ((m : ℤ) * ((4 + 2) * ((m : ℤ) + 1 - 2 * α) - (4 - 2)) - 2 * (2 * m - m)) / 2 =
      (m : ℤ) * (3 * (m : ℤ) - 6 * α + 1) := ediv_two_eq_of_eq_two_mul (by ring)
  have hq2_d : (m : ℤ) * (3 * (m : ℤ) - 6 * α + 1) =
      2 * (tm + (m : ℤ) ^ 2 - 3 * m * α) := by linear_combination htm
  have hq3_e : ((4 + 2) * ((m : ℤ) + 1 - 2 * α) - (4 - 2) + 2 * (2 * m - m)) / 2 =
      2 * (2 * (m : ℤ) + 1 - 3 * α) := ediv_two_eq_of_eq_two_mul (by ring)
  have hq4_e : ((4 + 2) * ((m : ℤ) + 1 + 2 * α) + (4 - 2) - 2 * (2 * m - m)) / 2 =
      2 * (2 + (m : ℤ) + 3 * α) := ediv_two_eq_of_eq_two_mul (by ring)
  rw [hq0_e, zpow_eq_ediv_two hw2 hq0_d, hq1_e, zpow_eq_ediv_two hw2 hq1_d,
    hq2_e, zpow_eq_ediv_two hw2 hq2_d, hq3_e, zpow_two_mul_eq hw2, hq4_e, zpow_two_mul_eq hw2]

/-- **Corollary 4.0.1, Eq. 4**: Identity for $2\varphi(-q^m)\psi(q^2)$. -/
theorem clp2_eq4 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    2 * phiC (-q ^ m) * psiC (q ^ 2) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (α ^ 2 + α) *
          ramanujanF (-q ^ ((m : ℤ) * ((m : ℤ) + 2 * α + 2)))
            (-q ^ ((m : ℤ) * ((m : ℤ) - 2 * α))) *
          ramanujanF (-q ^ ((m : ℤ) - 2 * α)) (-q ^ ((m : ℤ) + 2 * α + 2)) := by
  have h := mainThm3_clp2_sq_eps1 hm (g := m) (h := m) (i := 2) (j := 0) (by omega)
    (by norm_num) (by ring) (by decide) hq0 hq1
  have hq2_norm : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hlhs : ramanujanF (-q ^ (m : ℤ)) (-q ^ (m : ℤ)) * ramanujanF (q ^ (2 : ℤ)) (q ^ (0 : ℤ)) =
      2 * phiC (-q ^ m) * psiC (q ^ 2) := by
    rw [zpow_natCast, ← phiC_def, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_zero,
      ramanujanF_comm (q ^ 2) 1, ramanujanF_one_left hq2_norm, ← psiC_def]
    ring
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ediv_two_eq_of_eq_two_mul (by ring : α * (α * (2 + 0) + (2 - 0)) = 2 * (α ^ 2 + α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((2 + 0) * ((m : ℤ) + 1 + 2 * α) + (2 - 0)) + ((m : ℤ) - m) =
        2 * ((m : ℤ) * ((m : ℤ) + 2 * α + 2))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((2 + 0) * ((m : ℤ) + 1 - 2 * α) - (2 - 0)) - ((m : ℤ) - m) =
        2 * ((m : ℤ) * ((m : ℤ) - 2 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (2 + 0) * ((m : ℤ) + 1 - 2 * α) - (2 - 0) + ((m : ℤ) - m) = 2 * ((m : ℤ) - 2 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (2 + 0) * ((m : ℤ) + 1 + 2 * α) + (2 - 0) - ((m : ℤ) - m) = 2 * ((m : ℤ) + 2 * α + 2))]

/-- **Corollary 4.0.1, Eq. 5**: Identity for $\varphi(-q^{2m})\psi(q)$. -/
theorem clp2_eq5 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC (-q ^ (2 * m)) * psiC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2 + α) *
          ramanujanF (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 3 + 4 * α)))
            (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 1 - 4 * α))) *
          ramanujanF (-q ^ (2 * (m : ℤ) + 1 - 4 * α)) (-q ^ (2 * (m : ℤ) + 3 + 4 * α)) := by
  have h := mainThm3_clp2_base hm (g := m) (h := m) (i := 3) (j := 1) (by omega)
    (by norm_num) (by ring) (ε₃ := 1) (Or.inl rfl) hq0 hq1
  dsimp only at h
  rw [Int.cast_one, one_mul, one_mul] at h
  have hlhs : ramanujanF (-(q ^ 2) ^ (m : ℤ)) (-(q ^ 2) ^ (m : ℤ)) *
      ramanujanF (q ^ (3 : ℤ)) (q ^ (1 : ℤ)) = phiC (-q ^ (2 * m)) * psiC q := by
    rw [zpow_natCast, ← pow_mul, mul_comm 2 m, ← phiC_def,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_one, ramanujanF_comm (q ^ 3) q,
      ← psiC_def]
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hδ : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  simp only [hδ, mul_zero, add_zero, zpow_zero, one_mul, ramanujanFδ_one]
  rw [ediv_two_eq_of_eq_two_mul (by ring : α * (α * (3 + 1) + (3 - 1)) = 2 * (2 * α ^ 2 + α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((3 + 1) * ((m : ℤ) + 1 + 2 * α) + (3 - 1)) + 2 * ((m : ℤ) - m) =
        2 * ((m : ℤ) * (2 * (m : ℤ) + 3 + 4 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((3 + 1) * ((m : ℤ) + 1 - 2 * α) - (3 - 1)) - 2 * ((m : ℤ) - m) =
        2 * ((m : ℤ) * (2 * (m : ℤ) + 1 - 4 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (3 + 1) * ((m : ℤ) + 1 - 2 * α) - (3 - 1) + 2 * ((m : ℤ) - m) =
        2 * (2 * (m : ℤ) + 1 - 4 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (3 + 1) * ((m : ℤ) + 1 + 2 * α) + (3 - 1) - 2 * ((m : ℤ) - m) =
        2 * (2 * (m : ℤ) + 3 + 4 * α))]

/-- **Corollary 4.0.1, Eq. 6**: Identity for $f(-q^{2m})\varphi(q^3)$. -/
theorem clp2_eq6 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    fNegC (q ^ (2 * m)) * phiC (q ^ 3) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (3 * α ^ 2) *
          ramanujanF (-q ^ ((m : ℤ) * (3 * (m : ℤ) + 6 * α + 4)))
            (-q ^ ((m : ℤ) * (3 * (m : ℤ) - 6 * α + 2))) *
          ramanujanF (-q ^ (4 * (m : ℤ) + 3 - 6 * α)) (-q ^ (2 * (m : ℤ) + 3 + 6 * α)) := by
  have h := mainThm3_clp2_base hm (g := 2 * (m : ℤ)) (h := m) (i := 3) (j := 3) (by omega)
    (by norm_num) (by ring) (ε₃ := 1) (Or.inl rfl) hq0 hq1
  dsimp only at h
  simp only [Int.cast_one, one_mul] at h
  have hlhs : ramanujanF (-(q ^ 2) ^ (2 * (m : ℤ))) (-(q ^ 2) ^ (m : ℤ)) *
      ramanujanF (q ^ (3 : ℤ)) (q ^ (3 : ℤ)) = fNegC (q ^ (2 * m)) * phiC (q ^ 3) := by
    rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm 2 (2 * m), pow_mul,
      ramanujanF_comm (-((q ^ (2 * m)) ^ 2)) (-q ^ (2 * m)), ← fNegC_def,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, ← phiC_def]
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hδ : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  simp only [hδ, mul_zero, add_zero, zpow_zero, one_mul, ramanujanFδ_one]
  rw [ediv_two_eq_of_eq_two_mul (by ring : α * (α * (3 + 3) + (3 - 3)) = 2 * (3 * α ^ 2)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((3 + 3) * ((m : ℤ) + 1 + 2 * α) + (3 - 3)) + 2 * (2 * m - m) =
        2 * ((m : ℤ) * (3 * (m : ℤ) + 6 * α + 4))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((3 + 3) * ((m : ℤ) + 1 - 2 * α) - (3 - 3)) - 2 * (2 * m - m) =
        2 * ((m : ℤ) * (3 * (m : ℤ) - 6 * α + 2))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (3 + 3) * ((m : ℤ) + 1 - 2 * α) - (3 - 3) + 2 * (2 * m - m) =
        2 * (4 * (m : ℤ) + 3 - 6 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (3 + 3) * ((m : ℤ) + 1 + 2 * α) + (3 - 3) - 2 * (2 * m - m) =
        2 * (2 * (m : ℤ) + 3 + 6 * α))]

/-- **Corollary 4.0.1, Eq. 7**: Identity for $\psi(-q^m)\varphi(q^2)$. -/
theorem clp2_eq7 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC (-q ^ m) * phiC (q ^ 2) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2) *
          ramanujanF (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 3 + 4 * α)))
            (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 1 - 4 * α))) *
          ramanujanF (-q ^ (3 * (m : ℤ) + 2 - 4 * α)) (-q ^ ((m : ℤ) + 2 + 4 * α)) := by
  have h := mainThm3_clp2_sq_eps1 hm (g := 3 * (m : ℤ)) (h := m) (i := 2) (j := 2) (by omega)
    (by norm_num) (by ring) (by decide) hq0 hq1
  have hlhs : ramanujanF (-q ^ (3 * (m : ℤ))) (-q ^ (m : ℤ)) *
      ramanujanF (q ^ (2 : ℤ)) (q ^ (2 : ℤ)) = psiC (-q ^ m) * phiC (q ^ 2) := by
    rw [show (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← phiC_def,
      ramanujanF_comm (-q ^ (3 * m)) (-q ^ m),
      show -q ^ (3 * m) = (-q ^ m) ^ 3 by rw [show 3 * m = m * 3 by ring, pow_mul]; ring,
      ← psiC_def]
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ediv_two_eq_of_eq_two_mul (by ring : α * (α * (2 + 2) + (2 - 2)) = 2 * (2 * α ^ 2)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((2 + 2) * ((m : ℤ) + 1 + 2 * α) + (2 - 2)) + (3 * (m : ℤ) - m) =
        2 * ((m : ℤ) * (2 * (m : ℤ) + 3 + 4 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((2 + 2) * ((m : ℤ) + 1 - 2 * α) - (2 - 2)) - (3 * (m : ℤ) - m) =
        2 * ((m : ℤ) * (2 * (m : ℤ) + 1 - 4 * α))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (2 + 2) * ((m : ℤ) + 1 - 2 * α) - (2 - 2) + (3 * (m : ℤ) - m) =
        2 * (3 * (m : ℤ) + 2 - 4 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (2 + 2) * ((m : ℤ) + 1 + 2 * α) + (2 - 2) - (3 * (m : ℤ) - m) =
        2 * ((m : ℤ) + 2 + 4 * α))]

/-- **Corollary 4.0.1, Eq. 8**: Identity for $2\psi(-q^m)\psi(q^4)$. -/
theorem clp2_eq8 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    2 * psiC (-q ^ m) * psiC (q ^ 4) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2 + 2 * α) *
          ramanujanF (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 4 * α + 5)))
            (-q ^ ((m : ℤ) * (2 * (m : ℤ) - 4 * α - 1))) *
          ramanujanF (-q ^ (3 * (m : ℤ) - 4 * α)) (-q ^ ((m : ℤ) + 4 + 4 * α)) := by
  have h := mainThm3_clp2_sq_eps1 hm (g := 3 * (m : ℤ)) (h := m) (i := 4) (j := 0) (by omega)
    (by norm_num) (by ring) (by decide) hq0 hq1
  have hq4_norm : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  have hlhs : ramanujanF (-q ^ (3 * (m : ℤ))) (-q ^ (m : ℤ)) *
      ramanujanF (q ^ (4 : ℤ)) (q ^ (0 : ℤ)) = 2 * psiC (-q ^ m) * psiC (q ^ 4) := by
    rw [show (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_zero,
      ramanujanF_comm (-q ^ (3 * m)) (-q ^ m),
      show -q ^ (3 * m) = (-q ^ m) ^ 3 by rw [show 3 * m = m * 3 by ring, pow_mul]; ring,
      ← psiC_def, ramanujanF_comm (q ^ 4) 1, ramanujanF_one_left hq4_norm, ← psiC_def]
    ring
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ediv_two_eq_of_eq_two_mul (by ring : α * (α * (4 + 0) + (4 - 0)) = 2 * (2 * α ^ 2 + 2 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((4 + 0) * ((m : ℤ) + 1 + 2 * α) + (4 - 0)) + (3 * (m : ℤ) - m) =
        2 * ((m : ℤ) * (2 * (m : ℤ) + 4 * α + 5))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (m : ℤ) * ((4 + 0) * ((m : ℤ) + 1 - 2 * α) - (4 - 0)) - (3 * (m : ℤ) - m) =
        2 * ((m : ℤ) * (2 * (m : ℤ) - 4 * α - 1))),
    ediv_two_eq_of_eq_two_mul (by ring :
      (4 + 0) * ((m : ℤ) + 1 - 2 * α) - (4 - 0) + (3 * (m : ℤ) - m) =
        2 * (3 * (m : ℤ) - 4 * α)),
    ediv_two_eq_of_eq_two_mul (by ring :
      (4 + 0) * ((m : ℤ) + 1 + 2 * α) + (4 - 0) - (3 * (m : ℤ) - m) =
        2 * ((m : ℤ) + 4 + 4 * α))]

/-- **Corollary 4.0.1**: Bundled eight-part corollary giving products of two
classical Ramanujan theta functions for any positive integer $m$ and $0 < \lVert q \rVert < 1$. -/
theorem clp2 {m : ℕ} (hm : 0 < m) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (phiC (-q ^ m) * phiC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (α ^ 2) *
          ramanujanF (-q ^ ((m : ℤ) * ((m : ℤ) + 1 + 2 * α)))
            (-q ^ ((m : ℤ) * ((m : ℤ) + 1 - 2 * α))) *
          ramanujanF (-q ^ ((m : ℤ) + 1 - 2 * α)) (-q ^ ((m : ℤ) + 1 + 2 * α))) ∧
    (psiC (-q ^ m) * psiC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2 + α) *
          ramanujanF (-q ^ (2 * (m : ℤ) * ((m : ℤ) + 2 * α + 2)))
            (-q ^ (2 * (m : ℤ) * ((m : ℤ) - 2 * α))) *
          ramanujanF (-q ^ (3 * (m : ℤ) + 1 - 4 * α)) (-q ^ ((m : ℤ) + 3 + 4 * α))) ∧
    (fNegC (q ^ m) * fNegC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        (-1 : ℂ) ^ α * q ^ (α * (3 * α + 1) / 2) *
          ramanujanFδ ((m : ℤ) + 1)
            (q ^ ((m : ℤ) * (3 * (m : ℤ) + 6 * α + 5) / 2))
            (q ^ ((m : ℤ) * (3 * (m : ℤ) - 6 * α + 1) / 2)) *
          ramanujanF (q ^ (2 * (m : ℤ) + 1 - 3 * α)) (q ^ (2 + (m : ℤ) + 3 * α))) ∧
    (2 * phiC (-q ^ m) * psiC (q ^ 2) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (α ^ 2 + α) *
          ramanujanF (-q ^ ((m : ℤ) * ((m : ℤ) + 2 * α + 2)))
            (-q ^ ((m : ℤ) * ((m : ℤ) - 2 * α))) *
          ramanujanF (-q ^ ((m : ℤ) - 2 * α)) (-q ^ ((m : ℤ) + 2 * α + 2))) ∧
    (phiC (-q ^ (2 * m)) * psiC q =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2 + α) *
          ramanujanF (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 3 + 4 * α)))
            (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 1 - 4 * α))) *
          ramanujanF (-q ^ (2 * (m : ℤ) + 1 - 4 * α)) (-q ^ (2 * (m : ℤ) + 3 + 4 * α))) ∧
    (fNegC (q ^ (2 * m)) * phiC (q ^ 3) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (3 * α ^ 2) *
          ramanujanF (-q ^ ((m : ℤ) * (3 * (m : ℤ) + 6 * α + 4)))
            (-q ^ ((m : ℤ) * (3 * (m : ℤ) - 6 * α + 2))) *
          ramanujanF (-q ^ (4 * (m : ℤ) + 3 - 6 * α)) (-q ^ (2 * (m : ℤ) + 3 + 6 * α))) ∧
    (psiC (-q ^ m) * phiC (q ^ 2) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2) *
          ramanujanF (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 3 + 4 * α)))
            (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 1 - 4 * α))) *
          ramanujanF (-q ^ (3 * (m : ℤ) + 2 - 4 * α)) (-q ^ ((m : ℤ) + 2 + 4 * α))) ∧
    (2 * psiC (-q ^ m) * psiC (q ^ 4) =
      ∑ α ∈ Finset.Icc ((1 - (m : ℤ)) / 2) ((1 + (m : ℤ)) / 2),
        q ^ (2 * α ^ 2 + 2 * α) *
          ramanujanF (-q ^ ((m : ℤ) * (2 * (m : ℤ) + 4 * α + 5)))
            (-q ^ ((m : ℤ) * (2 * (m : ℤ) - 4 * α - 1))) *
          ramanujanF (-q ^ (3 * (m : ℤ) - 4 * α)) (-q ^ ((m : ℤ) + 4 + 4 * α))) :=
  ⟨clp2_eq1 hm hq0 hq1, clp2_eq2 hm hq0 hq1, clp2_eq3 hm hq0 hq1, clp2_eq4 hm hq0 hq1,
   clp2_eq5 hm hq0 hq1, clp2_eq6 hm hq0 hq1, clp2_eq7 hm hq0 hq1, clp2_eq8 hm hq0 hq1⟩

/-! ### Theorem `thm2`: General Formula for the Product of Two Theta Functions -/

private lemma ramanujanFδ_two_add (x : ℤ) (a b : ℂ) :
    ramanujanFδ (1 + 1 + x) a b = ramanujanFδ x a b :=
  ramanujanFδ_congr (by omega) a b

private lemma ramanujanFδ_two (a b : ℂ) : ramanujanFδ (1 + 1) a b = ramanujanF a b := by
  rw [← ramanujanFδ_zero a b]
  exact ramanujanFδ_congr (by omega) a b

private lemma sum_neg_one_cancel4 {s : Finset ℤ} (a : ℤ → ℤ) (f g h : ℤ → ℂ) :
    (∑ α ∈ s, (-1 : ℂ) ^ (a α + 0) * f α * g α * h α) +
      (∑ α ∈ s, (-1 : ℂ) ^ (a α + 1) * f α * g α * h α) = 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [add_zero, zpow_add₀ (by norm_num), zpow_one]
  ring

private lemma pair_sum_cancel_braces {F S B A0 B0 A1 B1 : ℂ}
    (hA : A0 + A1 = 0) (hB : B0 + B1 = 0) :
    (F * S + B * (A0 + B0)) + (F * S + B * (A1 + B1)) = 2 * F * S := by
  linear_combination B * hA + B * hB

/-- **Theorem 4.1 (`\label{thm2}`, `\eqref{thm2eq1}`)**: General expansion for
$f(q^s, q^t) f(\epsilon q^i, \epsilon q^j)$ when $s + t = r(k - r)(i + j) > 0$ and
$i + j > 0$. -/
theorem thm2 {k r : ℕ} (hr : 0 < r) (hrk : r < k)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1)
    {s t i j : ℤ} (hS : 0 < s + t) (hS3 : 0 < i + j)
    (hS_eq : s + t = (r : ℤ) * ((k : ℤ) - r) * (i + j))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    let S₃ : ℤ := i + j
    let D₃ : ℤ := i - j
    let D : ℤ := s - t
    let δ : ℤ := (1 - ε) / 2
    ramanujanF (q ^ s) (q ^ t) * ramanujanF ((ε : ℂ) * q ^ i) ((ε : ℂ) * q ^ j) =
      ∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
        (-1 : ℂ) ^ (α * δ) * q ^ (α * (α * S₃ + D₃) / 2) *
          ramanujanFδ ((r : ℤ) * δ)
            (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α) + D₃) + D) / 2))
            (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α) - D₃) - D) / 2)) *
          ramanujanFδ δ
            (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + D) / 2))
            (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - D) / 2)) := by
  intro S₃ D₃ D δ
  obtain ⟨w, hw2, hw0, hw1⟩ := exists_sq_eq_of_ne_zero_norm_lt_one hq0 hq1
  have h2S : 2 * (s + t) = (r : ℤ) * ((k : ℤ) - r) * (2 * i + 2 * j) := by
    linear_combination 2 * hS_eq
  have hm_pos := mainThm3 hr hrk hgcd2 (g := s) (h := t) (u := s) (v := t)
    (i := 2 * i) (j := 2 * j) hS hS (by omega) rfl h2S
    (ε₁ := 1) (ε₂ := 1) (ε₃ := ε) (Or.inl rfl) (Or.inl rfl) hε hw0 hw1
  have hm_neg := mainThm3 hr hrk hgcd2 (g := s) (h := t) (u := s) (v := t)
    (i := 2 * i) (j := 2 * j) hS hS (by omega) rfl h2S
    (ε₁ := -1) (ε₂ := -1) (ε₃ := ε) (Or.inr rfl) (Or.inr rfl) hε hw0 hw1
  dsimp only at hm_pos hm_neg
  have hδ0 : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  have hδ1 : (1 - (-1 : ℤ)) / 2 = 1 := by norm_num
  rw [hδ0] at hm_pos
  rw [hδ1] at hm_neg
  simp only [zero_add, ramanujanFδ_zero] at hm_pos
  simp only [ramanujanFδ_two_add, ramanujanFδ_two] at hm_neg
  have hadd := congrArg₂ (· + ·) hm_pos hm_neg
  have hwi : w ^ (2 * i) = q ^ i := zpow_two_mul_eq hw2 i
  have hwj : w ^ (2 * j) = q ^ j := zpow_two_mul_eq hw2 j
  have hlhs_pos :
      ramanujanF (((1 : ℤ) : ℂ) * w ^ s) (((1 : ℤ) : ℂ) * w ^ t) *
        ramanujanF (((1 : ℤ) : ℂ) * w ^ s) (((1 : ℤ) : ℂ) * w ^ t) *
        ramanujanF ((ε : ℂ) * w ^ (2 * i)) ((ε : ℂ) * w ^ (2 * j)) =
      (ramanujanF (w ^ s) (w ^ t) * ramanujanF (w ^ s) (w ^ t)) *
        ramanujanF ((ε : ℂ) * q ^ i) ((ε : ℂ) * q ^ j) := by
    rw [Int.cast_one, one_mul, one_mul, hwi, hwj]
  have hlhs_neg :
      ramanujanF (((-1 : ℤ) : ℂ) * w ^ s) (((-1 : ℤ) : ℂ) * w ^ t) *
        ramanujanF (((-1 : ℤ) : ℂ) * w ^ s) (((-1 : ℤ) : ℂ) * w ^ t) *
        ramanujanF ((ε : ℂ) * w ^ (2 * i)) ((ε : ℂ) * w ^ (2 * j)) =
      (ramanujanF (-w ^ s) (-w ^ t) * ramanujanF (-w ^ s) (-w ^ t)) *
        ramanujanF ((ε : ℂ) * q ^ i) ((ε : ℂ) * q ^ j) := by
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, hwi, hwj]
  have hlem1 := lemma1 (a := w ^ s) (b := w ^ t) (c := w ^ s) (d := w ^ t)
    (norm_zpow_mul_zpow_lt_one hw0 hw1 hS) rfl
  have hws2 : w ^ s * w ^ s = q ^ s := by
    rw [← zpow_add₀ hw0, ← two_mul, zpow_two_mul_eq hw2]
  have hwt2 : w ^ t * w ^ t = q ^ t := by
    rw [← zpow_add₀ hw0, ← two_mul, zpow_two_mul_eq hw2]
  have hwst : w ^ s * w ^ t = w ^ (s + t) := (zpow_add₀ hw0 s t).symm
  have hwts : w ^ t * w ^ s = w ^ (s + t) := by rw [mul_comm, hwst]
  rw [hws2, hwt2, hwst, hwts, ← phiC_def] at hlem1
  rw [hlhs_pos, hlhs_neg, ← add_mul, hlem1] at hadd
  rw [pair_sum_cancel_braces (sum_neg_one_cancel4 _ _ _ _)
    (sum_neg_one_cancel4 _ _ _ _)] at hadd
  have ha_m : ((r : ℤ) * ((k : ℤ) - r) * (2 * i + 2 * j) + (s - t) - (s - t)) / 2 = s + t :=
    ediv_two_eq_of_eq_two_mul (by linear_combination -h2S)
  have hb_m : ((r : ℤ) * ((k : ℤ) - r) * (2 * i + 2 * j) - (s - t) + (s - t)) / 2 = s + t :=
    ediv_two_eq_of_eq_two_mul (by linear_combination -h2S)
  rw [ha_m, hb_m, ← phiC_def] at hadd
  rw [show 2 * ramanujanF (q ^ s) (q ^ t) * phiC (w ^ (s + t)) *
        ramanujanF ((ε : ℂ) * q ^ i) ((ε : ℂ) * q ^ j) =
      2 * (phiC (w ^ (s + t)) *
        (ramanujanF (q ^ s) (q ^ t) * ramanujanF ((ε : ℂ) * q ^ i) ((ε : ℂ) * q ^ j))) by ring,
    mul_assoc (2 : ℂ)] at hadd
  have hsw := eq_of_phiC_mul_eq (norm_zpow_lt_one hw0 hw1 hS)
    (mul_left_cancel₀ (two_ne_zero (α := ℂ)) hadd)
  rw [hsw]
  have hkr_odd : ((k : ℤ) - r) % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ k - r := by omega
    have hdv : 2 ∣ Nat.gcd (2 * k) (k - r) := Nat.dvd_gcd (dvd_mul_right 2 k) hd
    rw [hgcd2] at hdv
    omega
  have hrk_dvd : (2 : ℤ) ∣ (r : ℤ) * k := by
    have hpar : (r : ℤ) % 2 = 0 ∨ (k : ℤ) % 2 = 0 := by omega
    rcases hpar with hr2 | hk2
    · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hr2
      exact ⟨a * k, by rw [ha]; ring⟩
    · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hk2
      exact ⟨r * a, by rw [ha]; ring⟩
  obtain ⟨p, hp⟩ := hrk_dvd
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, (k : ℤ) - r = 2 * m₀ + 1 := ⟨((k : ℤ) - r) / 2, by omega⟩
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  obtain ⟨u, hu⟩ := (Int.even_mul_succ_self α).two_dvd
  have he0 : α * (α * (2 * i + 2 * j) + (2 * i - 2 * j)) / 2 = α * (α * S₃ + D₃) :=
    ediv_two_eq_of_eq_two_mul (by dsimp [S₃, D₃]; ring)
  have he0_d : α * (α * S₃ + D₃) = 2 * (u * D₃ + j * α ^ 2) := by
    dsimp [S₃, D₃]; linear_combination D₃ * hu
  have he1 : ((r : ℤ) * ((2 * i + 2 * j) * ((k : ℤ) + 2 * α) + (2 * i - 2 * j)) +
      (s - t) + (s - t)) / 2 = (r : ℤ) * (S₃ * ((k : ℤ) + 2 * α) + D₃) + D :=
    ediv_two_eq_of_eq_two_mul (by dsimp [S₃, D₃, D]; ring)
  have he1_d : (r : ℤ) * (S₃ * ((k : ℤ) + 2 * α) + D₃) + D =
      2 * (p * S₃ + (r : ℤ) * α * S₃ - (r : ℤ) * j + (r : ℤ) * (m₀ + 1) * S₃ - t) := by
    dsimp [S₃, D₃, D]; linear_combination S₃ * hp + (r : ℤ) * S₃ * hm₀ + hS_eq
  have he2 : ((r : ℤ) * ((2 * i + 2 * j) * ((k : ℤ) - 2 * α) - (2 * i - 2 * j)) -
      (s - t) - (s - t)) / 2 = (r : ℤ) * (S₃ * ((k : ℤ) - 2 * α) - D₃) - D :=
    ediv_two_eq_of_eq_two_mul (by dsimp [S₃, D₃, D]; ring)
  have he2_d : (r : ℤ) * (S₃ * ((k : ℤ) - 2 * α) - D₃) - D =
      2 * (p * S₃ - (r : ℤ) * α * S₃ + (r : ℤ) * j - (r : ℤ) * (m₀ + 1) * S₃ + t) := by
    dsimp [S₃, D₃, D]; linear_combination S₃ * hp - (r : ℤ) * S₃ * hm₀ - hS_eq
  have he3 : (((k : ℤ) - r) * ((2 * i + 2 * j) * ((k : ℤ) - 2 * α) - (2 * i - 2 * j)) +
      (s - t) + (s - t)) / 2 = ((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + D :=
    ediv_two_eq_of_eq_two_mul (by dsimp [S₃, D₃, D]; ring)
  have he3_d : ((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + D =
      2 * (((k : ℤ) - r) * S₃ * (m₀ + r) - α * ((k : ℤ) - r) * S₃ +
        j * ((k : ℤ) - r) - t) := by
    dsimp [S₃, D₃, D]; linear_combination ((k : ℤ) - r) * S₃ * hm₀ + hS_eq
  have he4 : (((k : ℤ) - r) * ((2 * i + 2 * j) * ((k : ℤ) + 2 * α) + (2 * i - 2 * j)) -
      (s - t) - (s - t)) / 2 = ((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - D :=
    ediv_two_eq_of_eq_two_mul (by dsimp [S₃, D₃, D]; ring)
  have he4_d : ((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - D =
      2 * (((k : ℤ) - r) * S₃ * (m₀ + 1) + α * ((k : ℤ) - r) * S₃ -
        j * ((k : ℤ) - r) + t) := by
    dsimp [S₃, D₃, D]; linear_combination ((k : ℤ) - r) * S₃ * hm₀ - hS_eq
  rw [he0, zpow_eq_ediv_two hw2 he0_d, he1, zpow_eq_ediv_two hw2 he1_d,
    he2, zpow_eq_ediv_two hw2 he2_d, he3, zpow_eq_ediv_two hw2 he3_d,
    he4, zpow_eq_ediv_two hw2 he4_d]

end Papers.arxiv_2410_13555
