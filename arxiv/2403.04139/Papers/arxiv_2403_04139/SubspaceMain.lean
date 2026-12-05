module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuqiang Liu, Guihai Yu, Lihua Feng,
   Yongjiang Wu, "Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems
   and its Analogue on Vector Spaces", arXiv:2403.04139 (v1), https://arxiv.org/abs/2403.04139.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04139.SubspacePrelims
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Main Vector-Space Analogues of Snevily's Conjecture (`arXiv:2403.04139v1`, Theorems 1.15--1.16)

This module proves the main vector-space theorems of `arXiv:2403.04139v1` (Theorems 1.15 and 1.16
and Corollary 1.17), including a self-contained proof of the shifted subspace Frankl--Wilson bound
of Liu, Zhang, and Xiao (`subspace_lzx_bound`, cited as Theorem 1.15 of `[13]` at `main.tex:772`)
and concrete attainment witnesses over `𝔽₂`.

## Main declarations

- `Papers.arxiv_2403_04139.subspace_lzx_bound`: shifted subspace `L`-intersecting bound
  `#𝒱 ≤ ∑ j ∈ range (#L + 1), qBinom q (n - l₁) j` under
  `(q^s - 1) * qBinom q (k^2) (l₁ + 1) + 1 ≤ q^(n - l₁)` (`main.tex:772`).
- `Papers.arxiv_2403_04139.thm1_15`: strict upper bound `#𝒱 < qBinom q n #L` when `0 < l₁` and
  `subspaceSnevilyThreshold q #L (maxSubspaceDim 𝒱) l₁ ≤ n` (`\label{thm1.15}`, `main.tex:303-309`).
- `Papers.arxiv_2403_04139.thm1_16`: Sperner vector-space analogue of Snevily's conjecture
  `#𝒱 ≤ qBinom q n #L` with equality forcing `L = range #L` (`\label{thm1.16}`, `main.tex:311-318`).
- `Papers.arxiv_2403_04139.cor1_17`: `dim(V) ∉ L` vector-space analogue of Theorem 1.9
  (`\label{cor1.17}`, `main.tex:324-331`).
- `Papers.arxiv_2403_04139.exists_thm1_16_attainment_zmod_two`: concrete sharpness witness over
  `𝔽₂⁵` (`s = 1, L = {0}, k = 1, #𝒱 = 31 = qBinom 2 5 1`).

## Source correspondence

- `main.tex` (`arXiv:2403.04139v1`), lines 303--331 and 772--830:
  `\label{thm1.15}`, and `\label{cor1.17}`.

## Formalization Notes

- None in the statements of Theorem 1.15, Theorem 1.16, or Corollary 1.17. In the proof of Theorem
  1.16 Case 2 (`main.tex:808-809`), applying the induction hypothesis directly to the quotient
  family `𝒱'_R` in `W / R` would require verifying the dimension threshold for `l₂ - 1` when
  `1 ∉ L`; we avoid any unverified threshold hypothesis on `𝒱'_R` by bounding `|𝒱_R|` via Theorem
  1.13 (`∑_{j < s} qBinom q (n - 1) j`) and proving the sharp inequality
  `qBinom q n (s - 1) * qBinom q (s + 1) 1 + qBinom q n 1 * ∑_{j < s} qBinom q (n - 1) j <
   qBinom q n s * qBinom q (s + 1) 1` directly for all `q ≥ 2, s ≥ 2, n ≥ 2s + 1`.
-/

public section

namespace Papers.arxiv_2403_04139

universe u v

open Finset

section GaussianBinomialArithmetic

/-- Monotonicity of `qBinom q a j` in the ambient dimension `a` (`1 ≤ q`). -/
private lemma qBinom_mono_left {q a b j : ℕ} (hq : 1 ≤ q) (hab : a ≤ b) :
    qBinom q a j ≤ qBinom q b j := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d generalizing a j with
  | zero => simp
  | succ d ih =>
    refine (ih (a := a) (j := j)).trans ?_
    cases j with
    | zero => simp
    | succ j =>
      rw [← add_assoc a d 1, qBinom_succ_succ]
      have hpow : 1 ≤ q ^ (j + 1) := Nat.one_le_pow _ _ hq
      calc qBinom q (a + d) (j + 1)
        _ = 1 * qBinom q (a + d) (j + 1) := (one_mul _).symm
        _ ≤ q ^ (j + 1) * qBinom q (a + d) (j + 1) := Nat.mul_le_mul_right _ hpow
        _ ≤ q ^ (j + 1) * qBinom q (a + d) (j + 1) + qBinom q (a + d) j := Nat.le_add_right _ _

/-- Diagonal-and-top monotonicity `qBinom q a j ≤ qBinom q b (j + t)` when `a + t ≤ b` (`1 ≤ q`). -/
private lemma qBinom_le_qBinom_add_of_add_le {q a b j t : ℕ} (hq : 1 ≤ q) (hab : a + t ≤ b) :
    qBinom q a j ≤ qBinom q b (j + t) := by
  have hdiag : ∀ u, qBinom q a j ≤ qBinom q (a + u) (j + u) := fun u ↦ by
    induction u with
    | zero => simp
    | succ u ih =>
      refine ih.trans ?_
      rw [Nat.add_succ a u, Nat.add_succ j u, qBinom_succ_succ]
      exact Nat.le_add_left _ _
  exact (hdiag t).trans (qBinom_mono_left hq hab)

/-- Subdiagonal absorption identity `qBinom q (m + 1) (j + 1) * (q^(j + 1) - 1) =
qBinom q m j * (q^(m + 1) - 1)` for `2 ≤ q` (`main.tex:827`). -/
private lemma qBinom_succ_succ_mul_pow_sub_one {q : ℕ} (hq : 2 ≤ q) (m j : ℕ) :
    qBinom q (m + 1) (j + 1) * (q ^ (j + 1) - 1) = qBinom q m j * (q ^ (m + 1) - 1) := by
  induction j generalizing m with
  | zero =>
    rw [zero_add, pow_one, qBinom_one_right_mul_sub_one, qBinom_zero_right, one_mul]
  | succ j ih =>
    by_cases hmj : m < j + 1
    · rw [qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hmj), qBinom_eq_zero_of_lt q hmj,
        zero_mul, zero_mul]
    · have hpos : 0 < q ^ (j + 1) - 1 := by
        have hgt : 1 < q ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) (by omega)
        omega
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have h1 := qBinom_mul_pow_sub_one q (m + 1) (j + 1)
      rw [Nat.succ_sub_succ_eq_sub] at h1
      have h2 := qBinom_mul_pow_sub_one q m j
      calc qBinom q (m + 1) (j + 2) * (q ^ (j + 2) - 1) * (q ^ (j + 1) - 1)
        _ = qBinom q (m + 1) (j + 1) * (q ^ (m - j) - 1) * (q ^ (j + 1) - 1) := by rw [h1]
        _ = (qBinom q (m + 1) (j + 1) * (q ^ (j + 1) - 1)) * (q ^ (m - j) - 1) := by ring
        _ = (qBinom q m j * (q ^ (m + 1) - 1)) * (q ^ (m - j) - 1) := by rw [ih m]
        _ = (qBinom q m j * (q ^ (m - j) - 1)) * (q ^ (m + 1) - 1) := by ring
        _ = (qBinom q m (j + 1) * (q ^ (j + 1) - 1)) * (q ^ (m + 1) - 1) := by rw [← h2]
        _ = qBinom q m (j + 1) * (q ^ (m + 1) - 1) * (q ^ (j + 1) - 1) := by ring

/-- Weighted sum absorption `c * ∑_{j < s} qBinom q (N - 1) j ≤ ∑_{j ≤ s} qBinom q N j` when
`2 ≤ q`, `1 ≤ N`, and `(q^s - 1) * c + 1 ≤ q^N`. -/
private lemma lzx_qBinom_sum_bound {q s c N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hexp : (q ^ s - 1) * c + 1 ≤ q ^ N) :
    c * ∑ j ∈ range s, qBinom q (N - 1) j ≤ ∑ j ∈ range (s + 1), qBinom q N j := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hterm : ∀ j ∈ range s, c * qBinom q m j ≤ qBinom q (m + 1) (j + 1) := by
    intro j hj
    have hjs : j + 1 ≤ s := mem_range.mp hj
    have hpos : 0 < q ^ (j + 1) - 1 := by
      have hgt : 1 < q ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) (by omega)
      omega
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hpow_le : q ^ (j + 1) - 1 ≤ q ^ s - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hjs) 1
    have hcm : (q ^ (j + 1) - 1) * c ≤ q ^ (m + 1) - 1 := by
      calc (q ^ (j + 1) - 1) * c
        _ ≤ (q ^ s - 1) * c := Nat.mul_le_mul_right c hpow_le
        _ ≤ q ^ (m + 1) - 1 := by omega
    calc c * qBinom q m j * (q ^ (j + 1) - 1)
      _ = ((q ^ (j + 1) - 1) * c) * qBinom q m j := by ring
      _ ≤ (q ^ (m + 1) - 1) * qBinom q m j := Nat.mul_le_mul_right _ hcm
      _ = qBinom q m j * (q ^ (m + 1) - 1) := mul_comm _ _
      _ = qBinom q (m + 1) (j + 1) * (q ^ (j + 1) - 1) :=
        (qBinom_succ_succ_mul_pow_sub_one hq m j).symm
  calc c * ∑ j ∈ range s, qBinom q m j
    _ = ∑ j ∈ range s, c * qBinom q m j := mul_sum _ _ _
    _ ≤ ∑ j ∈ range s, qBinom q (m + 1) (j + 1) := sum_le_sum hterm
    _ ≤ ∑ j ∈ range s, qBinom q (m + 1) (j + 1) + qBinom q (m + 1) 0 := Nat.le_add_right _ _
    _ = ∑ j ∈ range (s + 1), qBinom q (m + 1) j := (sum_range_succ' _ _).symm

/-- Tail dominance `2 * ∑_{j < s} qBinom q m j ≤ 3 * qBinom q m (s - 1)` for `2 ≤ q`, `2 ≤ s`, and
`2 * s ≤ m`. -/
private lemma two_mul_sum_range_qBinom_le {q s m : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s)
    (hm : 2 * s ≤ m) :
    2 * ∑ j ∈ range s, qBinom q m j ≤ 3 * qBinom q m (s - 1) := by
  have hqm1 : 2 ≤ qBinom q m 1 := by
    have h21 : 2 ≤ qBinom q 2 1 := by
      rw [qBinom_succ_succ, pow_one, qBinom_self, mul_one, qBinom_zero_right]
      omega
    exact h21.trans (qBinom_mono_left (by omega) (by omega : 2 ≤ m))
  rcases eq_or_lt_of_le hs with rfl | hs3
  · rw [show range 2 = {0, 1} by decide]
    simp only [Nat.reduceSubDiff]
    rw [sum_pair (by decide : (0 : ℕ) ≠ 1), qBinom_zero_right]
    omega
  · have htail : ∀ u, 1 ≤ u → u ≤ s - 1 → 2 * ∑ j ∈ range u, qBinom q m j ≤ qBinom q m u := by
      intro u hu1 hus
      obtain ⟨r, rfl⟩ : ∃ r, u = r + 1 := ⟨u - 1, by omega⟩
      clear hu1
      induction r with
      | zero =>
        rw [range_one, sum_singleton, qBinom_zero_right, mul_one]
        exact hqm1
      | succ r ih =>
        have hr_le : r + 1 ≤ s - 2 := by omega
        have hprev := ih (by omega)
        rw [sum_range_succ, Nat.mul_add]
        have hsum3 : 2 * (∑ x ∈ range (r + 1), qBinom q m x) + 2 * qBinom q m (r + 1) ≤
            3 * qBinom q m (r + 1) := by omega
        refine hsum3.trans ?_
        have hpos : 0 < q ^ (r + 2) - 1 := by
          have hgt : 1 < q ^ (r + 2) := Nat.one_lt_pow (by omega) (by omega)
          omega
        refine Nat.le_of_mul_le_mul_right ?_ hpos
        have hgap : r + 4 ≤ m - (r + 1) := by omega
        have h3_le : 3 * (q ^ (r + 2) - 1) ≤ q ^ (m - (r + 1)) - 1 := by
          have hq2 : 4 ≤ q ^ 2 := by
            simpa using Nat.pow_le_pow_left hq 2
          have hpow1 : 1 ≤ q ^ (r + 2) := Nat.one_le_pow _ _ (by omega)
          have h4_le : 4 * (q ^ (r + 2) - 1) ≤ q ^ (r + 4) - 1 := by
            calc 4 * (q ^ (r + 2) - 1)
              _ ≤ q ^ 2 * (q ^ (r + 2) - 1) := Nat.mul_le_mul_right _ hq2
              _ = q ^ 2 * q ^ (r + 2) - q ^ 2 := by rw [Nat.mul_sub_left_distrib, mul_one]
              _ = q ^ (r + 4) - q ^ 2 := by rw [← pow_add, show 2 + (r + 2) = r + 4 by omega]
              _ ≤ q ^ (r + 4) - 1 := Nat.sub_le_sub_left (by omega : 1 ≤ q ^ 2) _
          exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)).trans
            (h4_le.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hgap) 1))
        calc 3 * qBinom q m (r + 1) * (q ^ (r + 2) - 1)
          _ = qBinom q m (r + 1) * (3 * (q ^ (r + 2) - 1)) := by ring
          _ ≤ qBinom q m (r + 1) * (q ^ (m - (r + 1)) - 1) := Nat.mul_le_mul_left _ h3_le
          _ = qBinom q m (r + 2) * (q ^ (r + 2) - 1) := (qBinom_mul_pow_sub_one q m (r + 1)).symm
    have hs_eq : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs_eq, sum_range_succ, Nat.mul_add]
    have hlow := htail (s - 1) (by omega) le_rfl
    omega

/-- Strict Gaussian binomial inequality for Case 2 of Theorem 1.16 (`main.tex:816-828`): for
`2 ≤ q`, `2 ≤ s`, and `2 * s + 1 ≤ n`,
`qBinom q n (s - 1) * qBinom q (s + 1) 1 + qBinom q n 1 * ∑_{j < s} qBinom q (n - 1) j <
 qBinom q n s * qBinom q (s + 1) 1`. -/
private lemma thm1_16_case2_qBinom_lt {q s n : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s)
    (hn : 2 * s + 1 ≤ n) :
    qBinom q n (s - 1) * qBinom q (s + 1) 1 +
        qBinom q n 1 * ∑ j ∈ range s, qBinom q (n - 1) j <
      qBinom q n s * qBinom q (s + 1) 1 := by
  set m : ℕ := n - 1
  have hnm : n = m + 1 := by omega
  set B : ℕ := qBinom q m (s - 1)
  have hB_pos : 0 < B := Nat.qBinom_pos q (by omega : s - 1 ≤ m)
  have hns1_le : qBinom q n (s - 1) ≤ (q ^ (s - 1) + 1) * B := by
    obtain ⟨r, hr⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
    have hs1 : s - 1 = r + 1 := by omega
    rw [hnm, hs1, qBinom_succ_succ]
    have hle : qBinom q m r ≤ qBinom q m (r + 1) :=
      qBinom_le_qBinom_of_le_of_le_half hq (Nat.le_succ r) (by omega : r + 1 ≤ m / 2)
    have hB_eq : B = qBinom q m (r + 1) := by simp [B, hs1]
    rw [← hB_eq] at hle ⊢
    calc q ^ (r + 1) * B + qBinom q m r
      _ ≤ q ^ (r + 1) * B + B := Nat.add_le_add_left hle _
      _ = (q ^ (r + 1) + 1) * B := by ring
  have hsum_le : 2 * ∑ j ∈ range s, qBinom q m j ≤ 3 * B :=
    two_mul_sum_range_qBinom_le hq hs (by omega : 2 * s ≤ m)
  have hpos_fac : 0 < 2 * (q - 1) * (q ^ s - 1) := by
    have hgt : 1 < q ^ s := Nat.one_lt_pow (by omega) (by omega)
    have : 0 < q - 1 := by omega
    have : 0 < q ^ s - 1 := by omega
    positivity
  by_contra hnot
  have hge : qBinom q n s * qBinom q (s + 1) 1 ≤
      qBinom q n (s - 1) * qBinom q (s + 1) 1 +
        qBinom q n 1 * ∑ j ∈ range s, qBinom q m j := Nat.le_of_not_lt hnot
  have hmul_ge := Nat.mul_le_mul_right (2 * (q - 1) * (q ^ s - 1)) hge
  have hrhs_eq :
      qBinom q n s * qBinom q (s + 1) 1 * (2 * (q - 1) * (q ^ s - 1)) =
        2 * (q ^ (s + 1) - 1) * (q ^ n - 1) * B := by
    have hs_eq : s = (s - 1) + 1 := by omega
    have h1 : qBinom q n s * (q ^ s - 1) = B * (q ^ n - 1) := by
      have htmp := qBinom_succ_succ_mul_pow_sub_one hq m (s - 1)
      rwa [← hs_eq, ← hnm] at htmp
    have h2 := qBinom_one_right_mul_sub_one q (s + 1)
    calc qBinom q n s * qBinom q (s + 1) 1 * (2 * (q - 1) * (q ^ s - 1))
      _ = 2 * (qBinom q (s + 1) 1 * (q - 1)) * (qBinom q n s * (q ^ s - 1)) := by ring
      _ = 2 * (q ^ (s + 1) - 1) * (B * (q ^ n - 1)) := by rw [h2, h1]
      _ = 2 * (q ^ (s + 1) - 1) * (q ^ n - 1) * B := by ring
  have hlhs_le :
      (qBinom q n (s - 1) * qBinom q (s + 1) 1 +
        qBinom q n 1 * ∑ j ∈ range s, qBinom q m j) * (2 * (q - 1) * (q ^ s - 1)) ≤
        (2 * (q ^ (s - 1) + 1) * (q ^ (s + 1) - 1) * (q ^ s - 1) +
          3 * (q ^ s - 1) * (q ^ n - 1)) * B := by
    have h2 := qBinom_one_right_mul_sub_one q (s + 1)
    have h3 := qBinom_one_right_mul_sub_one q n
    have ht1 : qBinom q n (s - 1) * qBinom q (s + 1) 1 * (2 * (q - 1) * (q ^ s - 1)) ≤
        2 * (q ^ (s - 1) + 1) * (q ^ (s + 1) - 1) * (q ^ s - 1) * B := by
      calc qBinom q n (s - 1) * qBinom q (s + 1) 1 * (2 * (q - 1) * (q ^ s - 1))
        _ = 2 * qBinom q n (s - 1) * (qBinom q (s + 1) 1 * (q - 1)) * (q ^ s - 1) := by ring
        _ = 2 * qBinom q n (s - 1) * (q ^ (s + 1) - 1) * (q ^ s - 1) := by rw [h2]
        _ ≤ 2 * ((q ^ (s - 1) + 1) * B) * (q ^ (s + 1) - 1) * (q ^ s - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hns1_le))
        _ = 2 * (q ^ (s - 1) + 1) * (q ^ (s + 1) - 1) * (q ^ s - 1) * B := by ring
    have ht2 : qBinom q n 1 * (∑ j ∈ range s, qBinom q m j) * (2 * (q - 1) * (q ^ s - 1)) ≤
        3 * (q ^ s - 1) * (q ^ n - 1) * B := by
      calc qBinom q n 1 * (∑ j ∈ range s, qBinom q m j) * (2 * (q - 1) * (q ^ s - 1))
        _ = (2 * ∑ j ∈ range s, qBinom q m j) * (qBinom q n 1 * (q - 1)) * (q ^ s - 1) := by ring
        _ = (2 * ∑ j ∈ range s, qBinom q m j) * (q ^ n - 1) * (q ^ s - 1) := by rw [h3]
        _ ≤ (3 * B) * (q ^ n - 1) * (q ^ s - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum_le)
        _ = 3 * (q ^ s - 1) * (q ^ n - 1) * B := by ring
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add ht1 ht2
  have hcoeff_ge :
      2 * (q ^ (s + 1) - 1) * (q ^ n - 1) ≤
        2 * (q ^ (s - 1) + 1) * (q ^ (s + 1) - 1) * (q ^ s - 1) +
          3 * (q ^ s - 1) * (q ^ n - 1) := by
    refine Nat.le_of_mul_le_mul_right ?_ hB_pos
    rw [← hrhs_eq]
    exact hmul_ge.trans hlhs_le
  -- Cast to `ℤ` and apply the positive-coefficient polynomial decomposition in
  -- `a = q - 2 ≥ 0`, `b = q^(s - 1) - 2 ≥ 0`, `c = q^n - q^(2s + 1) ≥ 0`.
  have hX_ge2 : 2 ≤ q ^ (s - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ q ^ (s - 1) := Nat.pow_le_pow_left hq _
  have hqn_ge : q ^ (2 * s + 1) ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hqs_eq : q ^ s = q * q ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
  have hqs1_eq : q ^ (s + 1) = q ^ 2 * q ^ (s - 1) := by
    conv_lhs => rw [show s + 1 = 2 + (s - 1) by omega, pow_add]
  have hq2s1_eq : q ^ (2 * s + 1) = q ^ 3 * (q ^ (s - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hqs_pos : 1 ≤ q ^ s := Nat.one_le_pow _ _ (by omega)
  have hqs1_pos : 1 ≤ q ^ (s + 1) := Nat.one_le_pow _ _ (by omega)
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have hint_le :
      (2 : ℤ) * ((q : ℤ) ^ (s + 1) - 1) * ((q : ℤ) ^ n - 1) ≤
        2 * ((q : ℤ) ^ (s - 1) + 1) * ((q : ℤ) ^ (s + 1) - 1) * ((q : ℤ) ^ s - 1) +
          3 * ((q : ℤ) ^ s - 1) * ((q : ℤ) ^ n - 1) := by
    have hcast : ((2 * (q ^ (s + 1) - 1) * (q ^ n - 1) : ℕ) : ℤ) ≤
        ((2 * (q ^ (s - 1) + 1) * (q ^ (s + 1) - 1) * (q ^ s - 1) +
          3 * (q ^ s - 1) * (q ^ n - 1) : ℕ) : ℤ) := by exact_mod_cast hcoeff_ge
    push_cast [hqs_pos, hqs1_pos, hqn_pos] at hcast
    exact hcast
  set a : ℤ := (q : ℤ) - 2
  set b : ℤ := (q : ℤ) ^ (s - 1) - 2
  set c : ℤ := (q : ℤ) ^ n - (q : ℤ) ^ (2 * s + 1)
  have ha' : 0 ≤ a := by
    have : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    linarith
  have hb' : 0 ≤ b := by
    have : (2 : ℤ) ≤ (q : ℤ) ^ (s - 1) := by exact_mod_cast hX_ge2
    linarith
  have hc' : 0 ≤ c := by
    have : (q : ℤ) ^ (2 * s + 1) ≤ (q : ℤ) ^ n := by exact_mod_cast hqn_ge
    linarith
  have hq_sub : (q : ℤ) = a + 2 := by dsimp [a]; ring
  have hX_sub : (q : ℤ) ^ (s - 1) = b + 2 := by dsimp [b]; ring
  have hqs_z : (q : ℤ) ^ s = (a + 2) * (b + 2) := by
    have : (q : ℤ) ^ s = (q : ℤ) * (q : ℤ) ^ (s - 1) := by exact_mod_cast hqs_eq
    rw [this, hX_sub, hq_sub]
  have hqs1_z : (q : ℤ) ^ (s + 1) = (a + 2) ^ 2 * (b + 2) := by
    have : (q : ℤ) ^ (s + 1) = (q : ℤ) ^ 2 * (q : ℤ) ^ (s - 1) := by exact_mod_cast hqs1_eq
    rw [this, hX_sub, hq_sub]
  have hqn_z : (q : ℤ) ^ n = c + (a + 2) ^ 3 * (b + 2) ^ 2 := by
    have : (q : ℤ) ^ (2 * s + 1) = (q : ℤ) ^ 3 * ((q : ℤ) ^ (s - 1)) ^ 2 := by
      exact_mod_cast hq2s1_eq
    dsimp [c]
    rw [this, hX_sub, hq_sub]
    ring
  rw [hX_sub, hqs_z, hqs1_z, hqn_z] at hint_le
  have hident :
      2 * ((a + 2) ^ 2 * (b + 2) - 1) * (c + (a + 2) ^ 3 * (b + 2) ^ 2 - 1) =
        (2 * (b + 2 + 1) * ((a + 2) ^ 2 * (b + 2) - 1) * ((a + 2) * (b + 2) - 1) +
          3 * ((a + 2) * (b + 2) - 1) * (c + (a + 2) ^ 3 * (b + 2) ^ 2 - 1)) +
          (29 + 5 * c + 24 * b + 2 * b * c + 4 * b ^ 2 + 322 * a + 10 * a * c + 477 * a * b +
            5 * a * b * c + 238 * a * b ^ 2 + 40 * a * b ^ 3 + 592 * a ^ 2 + 4 * a ^ 2 * c +
            896 * a ^ 2 * b + 2 * a ^ 2 * b * c + 452 * a ^ 2 * b ^ 2 + 76 * a ^ 2 * b ^ 3 +
            428 * a ^ 3 + 644 * a ^ 3 * b + 323 * a ^ 3 * b ^ 2 + 54 * a ^ 3 * b ^ 3 +
            136 * a ^ 4 + 204 * a ^ 4 * b + 102 * a ^ 4 * b ^ 2 + 17 * a ^ 4 * b ^ 3 +
            16 * a ^ 5 + 24 * a ^ 5 * b + 12 * a ^ 5 * b ^ 2 + 2 * a ^ 5 * b ^ 3) := by ring
  have hpos_rem :
      (0 : ℤ) ≤ 5 * c + 24 * b + 2 * b * c + 4 * b ^ 2 + 322 * a + 10 * a * c + 477 * a * b +
        5 * a * b * c + 238 * a * b ^ 2 + 40 * a * b ^ 3 + 592 * a ^ 2 + 4 * a ^ 2 * c +
        896 * a ^ 2 * b + 2 * a ^ 2 * b * c + 452 * a ^ 2 * b ^ 2 + 76 * a ^ 2 * b ^ 3 +
        428 * a ^ 3 + 644 * a ^ 3 * b + 323 * a ^ 3 * b ^ 2 + 54 * a ^ 3 * b ^ 3 +
        136 * a ^ 4 + 204 * a ^ 4 * b + 102 * a ^ 4 * b ^ 2 + 17 * a ^ 4 * b ^ 3 +
        16 * a ^ 5 + 24 * a ^ 5 * b + 12 * a ^ 5 * b ^ 2 + 2 * a ^ 5 * b ^ 3 := by positivity
  linarith

end GaussianBinomialArithmetic

section SubspaceQuotientAndLatticeHelpers

/-- Membership in `𝒮.inf' h𝒮 id` for a nonempty finite set of submodules. -/
private lemma mem_inf'_submodules {F W : Type*} [Semiring F] [AddCommMonoid W] [Module F W]
    {𝒮 : Finset (Submodule F W)} (h𝒮 : 𝒮.Nonempty) {x : W} :
    x ∈ 𝒮.inf' h𝒮 id ↔ ∀ V ∈ 𝒮, x ∈ V := by
  classical
  induction 𝒮 using Finset.induction_on with
  | empty => exact absurd h𝒮 not_nonempty_empty
  | insert V₀ 𝒮 hV₀ ih =>
    rcases 𝒮.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp only [inf'_insert hne, Submodule.mem_inf, mem_insert, forall_eq_or_imp]
      change (x ∈ V₀ ∧ x ∈ 𝒮.inf' hne id) ↔ _
      rw [ih hne]

/-- Preimage under `Z.mkQ` of `V.map Z.mkQ` equals `V` whenever `Z ≤ V`. -/
private lemma comap_mkQ_map_eq_of_le {F W : Type*} [Ring F] [AddCommGroup W] [Module F W]
    {Z V : Submodule F W} (hZV : Z ≤ V) :
    (V.map Z.mkQ).comap Z.mkQ = V := by
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_map]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hsub : y - x ∈ Z := (Submodule.Quotient.eq Z).mp hyx
  have hx_eq : x = y - (y - x) := by abel
  rw [hx_eq]
  exact V.sub_mem hy (hZV hsub)

/-- Injectivity of `V ↦ V.map Z.mkQ` on subspaces containing `Z`. -/
private lemma injOn_map_mkQ {F W : Type*} [Ring F] [AddCommGroup W] [Module F W]
    {Z : Submodule F W} {𝒱 : Set (Submodule F W)} (hZ : ∀ V ∈ 𝒱, Z ≤ V) :
    Set.InjOn (fun V : Submodule F W ↦ V.map Z.mkQ) 𝒱 := by
  intro U hU V hV heq
  dsimp only at heq
  rw [← comap_mkQ_map_eq_of_le (hZ U hU), ← comap_mkQ_map_eq_of_le (hZ V hV), heq]

/-- Quotient map `Z.mkQ` commutes with binary intersection on subspaces containing `Z`. -/
private lemma map_mkQ_inf_eq {F W : Type*} [Ring F] [AddCommGroup W] [Module F W]
    {Z U V : Submodule F W} (hZU : Z ≤ U) (hZV : Z ≤ V) :
    (U ⊓ V).map Z.mkQ = U.map Z.mkQ ⊓ V.map Z.mkQ := by
  refine le_antisymm (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)) ?_
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Z q
  rcases Submodule.mem_inf.mp hq with ⟨hxU, hxV⟩
  have hU : x ∈ U := by
    rw [← comap_mkQ_map_eq_of_le hZU]
    exact hxU
  have hV : x ∈ V := by
    rw [← comap_mkQ_map_eq_of_le hZV]
    exact hxV
  exact Submodule.mem_map_of_mem (Submodule.mem_inf.mpr ⟨hU, hV⟩)

/-- Dimension of `V.map Z.mkQ` equals `dim V - dim Z` when `Z ≤ V`. -/
private lemma finrank_map_mkQ_eq {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {Z V : Submodule F W} (hZV : Z ≤ V) :
    Module.finrank F ↥(V.map Z.mkQ) = Module.finrank F V - Module.finrank F Z := by
  let f : V →ₗ[F] (W ⧸ Z) := Z.mkQ.comp V.subtype
  have hrange : LinearMap.range f = V.map Z.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = Z.comap V.subtype := by
    ext v
    simp [f]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hZV).finrank_eq] at hrn
  omega

/-- Dimension of `W ⧸ Z` equals `dim W - dim Z`. -/
private lemma finrank_quotient_eq_sub {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (Z : Submodule F W) :
    Module.finrank F (W ⧸ Z) = Module.finrank F W - Module.finrank F Z := by
  have h := Submodule.finrank_quotient_add_finrank Z
  omega

/-- Extraction of a subfamily `ℋ ⊆ 𝒱` with `2 ≤ #ℋ ≤ k + 1` and trivial total intersection when
`𝒱.inf' hne id = ⊥` and `dim V ≤ k` for all `V ∈ 𝒱`. -/
private lemma exists_subfamily_inf_eq_bot {F W : Type*} [DivisionRing F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {k : ℕ} {𝒱 : Finset (Submodule F W)}
    (hcard : 2 ≤ #𝒱) (hne : 𝒱.Nonempty) (hdim : ∀ V ∈ 𝒱, Module.finrank F V ≤ k)
    (hbot : 𝒱.inf' hne id = ⊥) :
    ∃ (ℋ : Finset (Submodule F W)) (hℋne : ℋ.Nonempty),
      ℋ ⊆ 𝒱 ∧ 2 ≤ #ℋ ∧ #ℋ ≤ k + 1 ∧ ℋ.inf' hℋne id = ⊥ := by
  classical
  obtain ⟨V₀, V₁, hV₀, hV₁, hne01⟩ := one_lt_card_iff.mp (by omega : 1 < #𝒱)
  rcases Nat.eq_zero_or_pos (Module.finrank F V₀) with h0 | hpos0
  · have hV₀_bot : V₀ = ⊥ := Submodule.finrank_eq_zero.mp h0
    let ℋ : Finset (Submodule F W) := {V₀, V₁}
    have hℋne : ℋ.Nonempty := insert_nonempty V₀ {V₁}
    have hℋ_sub : ℋ ⊆ 𝒱 := insert_subset_iff.mpr ⟨hV₀, singleton_subset_iff.mpr hV₁⟩
    have hℋ_card : #ℋ = 2 := card_pair hne01
    have h1_le_k : 1 ≤ k := by
      by_contra hk0
      have hV₁_bot : V₁ = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((hdim V₁ hV₁).trans (by omega)))
      exact hne01 (hV₀_bot.trans hV₁_bot.symm)
    have hinf_bot : ℋ.inf' hℋne id = ⊥ :=
      le_bot_iff.mp ((inf'_le id (mem_insert_self V₀ {V₁})).trans_eq hV₀_bot)
    exact ⟨ℋ, hℋne, hℋ_sub, by omega, by omega, hinf_bot⟩
  · have hstep_down : ∀ d : ℕ, ∀ (𝒮 : Finset (Submodule F W)) (h𝒮ne : 𝒮.Nonempty),
        𝒮 ⊆ 𝒱 → 1 ≤ #𝒮 → Module.finrank F ↥(𝒮.inf' h𝒮ne id) = d → 1 ≤ d →
        ∃ (ℋ : Finset (Submodule F W)) (hℋne : ℋ.Nonempty),
          ℋ ⊆ 𝒱 ∧ 2 ≤ #ℋ ∧ #ℋ ≤ #𝒮 + d ∧ ℋ.inf' hℋne id = ⊥ := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro 𝒮 h𝒮ne h𝒮_sub h𝒮_card hd hd_pos
        set I : Submodule F W := 𝒮.inf' h𝒮ne id
        have hI_ne_bot : I ≠ ⊥ := fun hb ↦ by
          rw [hb, finrank_bot] at hd; omega
        have hnot_all : ¬ ∀ V ∈ 𝒱, I ≤ V := by
          intro hall
          apply hI_ne_bot
          refine le_bot_iff.mp (hbot ▸ fun x hx ↦ (mem_inf'_submodules hne).mpr fun V hV ↦ ?_)
          exact hall V hV hx
        push Not at hnot_all
        obtain ⟨U, hU_mem, hnIU⟩ := hnot_all
        have hU_not_𝒮 : U ∉ 𝒮 := fun hU𝒮 ↦ hnIU (inf'_le id hU𝒮)
        let 𝒮' : Finset (Submodule F W) := insert U 𝒮
        have h𝒮'ne : 𝒮'.Nonempty := insert_nonempty U 𝒮
        have h𝒮'_sub : 𝒮' ⊆ 𝒱 := insert_subset_iff.mpr ⟨hU_mem, h𝒮_sub⟩
        have h𝒮'_card : #𝒮' = #𝒮 + 1 := card_insert_of_notMem hU_not_𝒮
        have hinf_eq : 𝒮'.inf' h𝒮'ne id = U ⊓ I := by
          dsimp only [𝒮', I]
          simp [inf'_insert h𝒮ne]
        have hd'_lt : Module.finrank F ↥(𝒮'.inf' h𝒮'ne id) < d := by
          rw [hinf_eq, ← hd]
          refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_right) fun heq ↦ ?_
          have hUI : U ⊓ I = I := Submodule.eq_of_le_of_finrank_eq inf_le_right heq
          exact hnIU (inf_eq_right.mp hUI)
        rcases Nat.eq_zero_or_pos (Module.finrank F ↥(𝒮'.inf' h𝒮'ne id)) with hd'0 | hd'_pos
        · exact ⟨𝒮', h𝒮'ne, h𝒮'_sub, by omega, by omega, Submodule.finrank_eq_zero.mp hd'0⟩
        · obtain ⟨ℋ, hℋne, hℋ_sub, hℋ2, hℋ_le, hℋ_bot⟩ :=
            ih _ hd'_lt 𝒮' h𝒮'ne h𝒮'_sub (by omega) rfl hd'_pos
          exact ⟨ℋ, hℋne, hℋ_sub, hℋ2, by omega, hℋ_bot⟩
    let 𝒮₀ : Finset (Submodule F W) := {V₀}
    have h𝒮₀ne : 𝒮₀.Nonempty := singleton_nonempty V₀
    have hd₀ : Module.finrank F ↥(𝒮₀.inf' h𝒮₀ne id) = Module.finrank F V₀ := by
      have hsing : 𝒮₀.inf' h𝒮₀ne id = V₀ := by simp [𝒮₀]
      rw [hsing]
    obtain ⟨ℋ, hℋne, hℋ_sub, hℋ2, hℋ_le, hℋ_bot⟩ :=
      hstep_down (Module.finrank F V₀) 𝒮₀ h𝒮₀ne (singleton_subset_iff.mpr hV₀)
        (by simp [𝒮₀]) hd₀ hpos0
    have hV₀_le : Module.finrank F V₀ ≤ k := hdim V₀ hV₀
    rw [card_singleton] at hℋ_le
    exact ⟨ℋ, hℋne, hℋ_sub, hℋ2, by omega, hℋ_bot⟩

/-- Subspace analogue of Corollary 2.4: if `2 ≤ #ℋ`, every `H ∈ ℋ` has `dim H ≤ k` (`1 ≤ k`), and
distinct members intersect in dimension `≥ 1`, then
`dim(⨆_{H ∈ ℋ} H) ≤ k + (#ℋ - 1) * (k - 1)`. -/
private lemma finrank_sup'_le_of_pairwise_inf_pos {F W : Type*} [DivisionRing F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {k : ℕ} (hk : 1 ≤ k) {ℋ : Finset (Submodule F W)}
    (hℋ2 : 2 ≤ #ℋ) (hℋne : ℋ.Nonempty) (hdim : ∀ H ∈ ℋ, Module.finrank F H ≤ k)
    (hinf : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, H₁ ≠ H₂ → 1 ≤ Module.finrank F ↥(H₁ ⊓ H₂)) :
    Module.finrank F ↥(ℋ.sup' hℋne id) ≤ k + (#ℋ - 1) * (k - 1) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, #ℋ = m + 2 := ⟨#ℋ - 2, by omega⟩
  induction m generalizing ℋ with
  | zero =>
    obtain ⟨H₁, H₂, hne12, rfl⟩ := card_eq_two.mp hm
    have hsup_eq : ({H₁, H₂} : Finset (Submodule F W)).sup' hℋne id = H₁ ⊔ H₂ := by
      simp [sup'_insert (singleton_nonempty H₂)]
    rw [hsup_eq, hm]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
    have h1 := hdim H₁ (mem_insert_self H₁ {H₂})
    have h2 := hdim H₂ (mem_insert_of_mem (mem_singleton_self H₂))
    have hi := hinf H₁ (mem_insert_self H₁ {H₂}) H₂
      (mem_insert_of_mem (mem_singleton_self H₂)) hne12
    omega
  | succ m ih =>
    obtain ⟨H₀, hH₀⟩ := card_pos.mp (by omega : 0 < #ℋ)
    let ℋ' : Finset (Submodule F W) := ℋ.erase H₀
    have hℋ'_card : #ℋ' = m + 2 := by
      rw [card_erase_of_mem hH₀, hm]
      omega
    have hℋ'ne : ℋ'.Nonempty := card_pos.mp (by omega)
    have hℋ'_sub : ℋ' ⊆ ℋ := erase_subset H₀ ℋ
    have hsup_split : ℋ.sup' hℋne id = H₀ ⊔ ℋ'.sup' hℋ'ne id := by
      refine le_antisymm (sup'_le _ _ fun H hH ↦ ?_)
        (sup_le (le_sup' id hH₀) (sup'_le _ _ fun H hH ↦ le_sup' id (hℋ'_sub hH)))
      by_cases hHH₀ : H = H₀
      · subst hHH₀
        exact le_sup_left
      · exact le_sup_of_le_right (le_sup' id (mem_erase.mpr ⟨hHH₀, hH⟩))
    obtain ⟨H₁, hH₁⟩ := card_pos.mp (by omega : 0 < #ℋ')
    have hne01 : H₀ ≠ H₁ := (ne_of_mem_erase hH₁).symm
    have hinf_pos : 1 ≤ Module.finrank F ↥(H₀ ⊓ ℋ'.sup' hℋ'ne id) := by
      have hle_inf : H₀ ⊓ H₁ ≤ H₀ ⊓ ℋ'.sup' hℋ'ne id :=
        inf_le_inf_left H₀ (le_sup' id hH₁)
      exact (hinf H₀ hH₀ H₁ (hℋ'_sub hH₁) hne01).trans (Submodule.finrank_mono hle_inf)
    have hprev := ih (by omega) hℋ'ne (fun H hH ↦ hdim H (hℋ'_sub hH))
      (fun A hA B hB hne ↦ hinf A (hℋ'_sub hA) B (hℋ'_sub hB) hne) hℋ'_card
    rw [hℋ'_card] at hprev
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq H₀ (ℋ'.sup' hℋ'ne id)
    have h0 := hdim H₀ hH₀
    rw [hsup_split, hm]
    have hexpand : k + (m + 3 - 1) * (k - 1) = k + (m + 2 - 1) * (k - 1) + (k - 1) := by
      rw [show m + 3 - 1 = (m + 2 - 1) + 1 by omega, Nat.add_mul, one_mul, add_assoc]
    rw [hexpand]
    omega

end SubspaceQuotientAndLatticeHelpers

section MainSubspaceTheorems

/-- **Shifted Subspace Frankl--Wilson Bound** (Liu, Zhang, and Xiao `[13]`, Theorem 1.15, cited at
`main.tex:772`): over a finite field `F` of order `q = Fintype.card F`, if `L : Finset ℕ` is
nonempty with `l₁ = L.min' hL ≤ Module.finrank F W`, `𝒱` is an `L`-intersecting family of subspaces
of `W`, and `(q ^ #L - 1) * qBinom q ((maxSubspaceDim 𝒱) ^ 2) (l₁ + 1) + 1 ≤ q ^ (n - l₁)`, then
`#𝒱 ≤ ∑ j ∈ range (#L + 1), qBinom q (Module.finrank F W - l₁) j`. -/
theorem subspace_lzx_bound {F : Type u} {W : Type v} [Field F] [Fintype F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {L : Finset ℕ} (hL : L.Nonempty)
    {𝒱 : Finset (Submodule F W)}
    (h𝒱 : IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule F W)))
    (hl₁_le : L.min' hL ≤ Module.finrank F W)
    (hexp : (Fintype.card F ^ #L - 1) *
        qBinom (Fintype.card F) ((maxSubspaceDim 𝒱) ^ 2) (L.min' hL + 1) + 1 ≤
      Fintype.card F ^ (Module.finrank F W - L.min' hL)) :
    #𝒱 ≤ ∑ j ∈ range (#L + 1),
      qBinom (Fintype.card F) (Module.finrank F W - L.min' hL) j := by
  suffices hmain : ∀ (l₀ : ℕ) {W' : Type v} [AddCommGroup W'] [Module F W']
      [FiniteDimensional F W'] {L' : Finset ℕ} (hL' : L'.Nonempty)
      {𝒱' : Finset (Submodule F W')},
      L'.min' hL' = l₀ →
      IsSubspaceIntersectingOf (L' : Set ℕ) (𝒱' : Set (Submodule F W')) →
      l₀ ≤ Module.finrank F W' →
      (Fintype.card F ^ #L' - 1) *
          qBinom (Fintype.card F) ((maxSubspaceDim 𝒱') ^ 2) (l₀ + 1) + 1 ≤
        Fintype.card F ^ (Module.finrank F W' - l₀) →
      #𝒱' ≤ ∑ j ∈ range (#L' + 1),
        qBinom (Fintype.card F) (Module.finrank F W' - l₀) j from
    hmain (L.min' hL) hL rfl h𝒱 hl₁_le hexp
  intro l₀
  induction l₀ using Nat.strong_induction_on with
  | ind l₀ ih =>
    intro W' _ _ _ L' hL' 𝒱' hl₀ h𝒱' hl₀_n hexp'
    have : Finite W' := Module.finite_of_finite F
    cases nonempty_fintype W'
    classical
    set q : ℕ := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    set s : ℕ := #L'
    have hs_pos : 1 ≤ s := card_pos.mpr hL'
    set n : ℕ := Module.finrank F W'
    set k : ℕ := maxSubspaceDim 𝒱'
    rcases Nat.eq_zero_or_pos l₀ with rfl | hl₀_pos
    · simpa using thm1_13 h𝒱'
    by_cases hcard1 : #𝒱' ≤ 1
    · have h0_mem : 0 ∈ range (s + 1) := mem_range.mpr (Nat.succ_pos s)
      have h1_le : 1 ≤ ∑ j ∈ range (s + 1), qBinom q (n - l₀) j := by
        calc 1 = qBinom q (n - l₀) 0 := (qBinom_zero_right _ _).symm
          _ ≤ ∑ j ∈ range (s + 1), qBinom q (n - l₀) j :=
            single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem
      exact hcard1.trans h1_le
    have hcard2 : 2 ≤ #𝒱' := by omega
    have hne : 𝒱'.Nonempty := card_pos.mp (by omega)
    let Z : Submodule F W' := 𝒱'.inf' hne id
    set t : ℕ := Module.finrank F Z
    by_cases hlt : l₀ ≤ t
    · obtain ⟨Z₀, hZ₀Z, hZ₀dim⟩ := Submodule.exists_le_and_finrank_eq Z hlt
      have hZ₀V : ∀ V ∈ 𝒱', Z₀ ≤ V := fun V hV ↦ hZ₀Z.trans (inf'_le id hV)
      let 𝒱q : Finset (Submodule F (W' ⧸ Z₀)) := 𝒱'.image fun V ↦ V.map Z₀.mkQ
      let Lq : Finset ℕ := L'.image (· - l₀)
      have hinj : Set.InjOn (fun V : Submodule F W' ↦ V.map Z₀.mkQ) (𝒱' : Set (Submodule F W')) :=
        injOn_map_mkQ fun V hV ↦ hZ₀V V (mem_coe.mp hV)
      have h𝒱q_int : IsSubspaceIntersectingOf (Lq : Set ℕ)
          (𝒱q : Set (Submodule F (W' ⧸ Z₀))) := by
        rw [isSubspaceIntersectingOf_iff]
        intro U' hU' V' hV' hne'
        rcases mem_image.mp (mem_coe.mp hU') with ⟨U, hU, rfl⟩
        rcases mem_image.mp (mem_coe.mp hV') with ⟨V, hV, rfl⟩
        have hUV : U ≠ V := fun h ↦ hne' (congrArg _ h)
        have hmemL : Module.finrank F ↥(U ⊓ V) ∈ L' :=
          mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱' hU hV hUV)
        rw [← map_mkQ_inf_eq (hZ₀V U hU) (hZ₀V V hV),
          finrank_map_mkQ_eq (le_inf (hZ₀V U hU) (hZ₀V V hV)), hZ₀dim]
        exact mem_coe.mpr (mem_image_of_mem (· - l₀) hmemL)
      have h13 := thm1_13 h𝒱q_int
      rw [card_image_of_injOn hinj, finrank_quotient_eq_sub Z₀, hZ₀dim] at h13
      have hLq_le : #Lq ≤ s := card_image_le
      exact h13.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun _ _ _ ↦ Nat.zero_le _)
    push Not at hlt
    -- Every `V ∈ 𝒱'` has `l₀ + 1 ≤ dim V`.
    have hV_ge : ∀ V ∈ 𝒱', l₀ + 1 ≤ Module.finrank F V := by
      intro V hV
      obtain ⟨U₀, hU₀, hUV₀⟩ : ∃ U₀ ∈ 𝒱', U₀ ≠ V := by
        obtain ⟨U₁, U₂, hU₁, hU₂, hne12⟩ := one_lt_card_iff.mp (by omega : 1 < #𝒱')
        by_cases hVU₁ : V = U₁
        · exact ⟨U₂, hU₂, fun h ↦ hne12 (hVU₁.symm.trans h.symm)⟩
        · exact ⟨U₁, hU₁, Ne.symm hVU₁⟩
      have hge_l₀ : l₀ ≤ Module.finrank F V := by
        have hmemL := mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱' hV hU₀ hUV₀.symm)
        have hl_le : l₀ ≤ Module.finrank F ↥(V ⊓ U₀) := hl₀ ▸ min'_le L' _ hmemL
        exact hl_le.trans (Submodule.finrank_mono inf_le_left)
      by_contra hnot_gt
      have hdim_eq : Module.finrank F V = l₀ := by omega
      have hnVZ : ¬ V ≤ Z := fun hle ↦ by
        have := Submodule.finrank_mono hle
        omega
      have hnall : ¬ ∀ U ∈ 𝒱', V ≤ U := fun hall ↦
        hnVZ fun x hx ↦ (mem_inf'_submodules hne).mpr fun U hU ↦ hall U hU hx
      push Not at hnall
      obtain ⟨U, hU, hnVU⟩ := hnall
      have hVU_ne : V ≠ U := fun h ↦ hnVU (h ▸ le_rfl)
      have hinf_lt : Module.finrank F ↥(V ⊓ U) < l₀ := by
        rw [← hdim_eq]
        refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_left) fun heq ↦ ?_
        exact hnVU (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left heq))
      have hmemL := mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱' hV hU hVU_ne)
      have := hl₀ ▸ min'_le L' _ hmemL
      omega
    obtain ⟨V_wit, hV_wit⟩ := card_pos.mp (by omega : 0 < #𝒱')
    have hkl : l₀ + 1 ≤ k := (hV_ge V_wit hV_wit).trans (finrank_le_maxSubspaceDim hV_wit)
    have hk1 : 1 ≤ k := by omega
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · -- `t = 0`, so `Z = ⊥`.
      have hZ_bot : Z = ⊥ := Submodule.finrank_eq_zero.mp ht0
      obtain ⟨ℋ, hℋne, hℋ_sub, hℋ2, hℋ_le, hℋ_bot⟩ :=
        exists_subfamily_inf_eq_bot hcard2 hne (fun V hV ↦ finrank_le_maxSubspaceDim hV) hZ_bot
      have hpair_ge : ∀ U ∈ 𝒱', ∀ V ∈ 𝒱', U ≠ V → l₀ ≤ Module.finrank F ↥(U ⊓ V) := by
        intro U hU V hV hUV
        exact hl₀ ▸ min'_le L' _ (mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱' hU hV hUV))
      let M : Submodule F W' := ℋ.sup' hℋne id
      have hM_dim : Module.finrank F M ≤ k ^ 2 := by
        have hsup_le : Module.finrank F M ≤ k + (#ℋ - 1) * (k - 1) :=
          finrank_sup'_le_of_pairwise_inf_pos hk1 hℋ2 hℋne
            (fun H hH ↦ finrank_le_maxSubspaceDim (hℋ_sub hH))
            (fun H₁ h₁ H₂ h₂ hne12 ↦
              (Nat.succ_le_of_lt hl₀_pos).trans (hpair_ge H₁ (hℋ_sub h₁) H₂ (hℋ_sub h₂) hne12))
        have hmul_le : (#ℋ - 1) * (k - 1) ≤ k * (k - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hk_sq : k + k * (k - 1) = k ^ 2 := by
          obtain ⟨r, hkr⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
          rw [hkr, Nat.add_sub_cancel]
          ring
        omega
      have hMV_ge : ∀ V ∈ 𝒱', l₀ + 1 ≤ Module.finrank F ↥(M ⊓ V) := by
        intro V hV
        by_cases hVℋ : V ∈ ℋ
        · have hVM : V ≤ M := le_sup' id hVℋ
          rw [inf_eq_right.mpr hVM]
          exact hV_ge V hV
        · by_contra hnot_ge
          have hle_l₀ : Module.finrank F ↥(M ⊓ V) ≤ l₀ := by omega
          have hall_eq : ∀ H ∈ ℋ, H ⊓ V = M ⊓ V := by
            intro H hH
            have hHV_ne : H ≠ V := fun h ↦ hVℋ (h ▸ hH)
            have hsub_MV : H ⊓ V ≤ M ⊓ V := inf_le_inf_right V (le_sup' id hH)
            have hl₀_HV : l₀ ≤ Module.finrank F ↥(H ⊓ V) := hpair_ge H (hℋ_sub hH) V hV hHV_ne
            have hdim_MV : Module.finrank F ↥(H ⊓ V) = Module.finrank F ↥(M ⊓ V) :=
              le_antisymm (Submodule.finrank_mono hsub_MV) (hle_l₀.trans hl₀_HV)
            exact Submodule.eq_of_le_of_finrank_eq hsub_MV hdim_MV
          have hMV_bot : M ⊓ V = ⊥ := by
            refine le_bot_iff.mp (hℋ_bot ▸ fun x hx ↦ (mem_inf'_submodules hℋne).mpr fun H hH ↦ ?_)
            have hx' : x ∈ H ⊓ V := (hall_eq H hH).symm ▸ hx
            exact (Submodule.mem_inf.mp hx').1
          obtain ⟨H₀, hH₀⟩ := hℋne
          have hH₀V_bot : H₀ ⊓ V = ⊥ := (hall_eq H₀ hH₀).trans hMV_bot
          have h0_dim : Module.finrank F ↥(H₀ ⊓ V) = 0 := by rw [hH₀V_bot, finrank_bot]
          have hH₀V_ne : H₀ ≠ V := fun h ↦ hVℋ (h ▸ hH₀)
          have := hpair_ge H₀ (hℋ_sub hH₀) V hV hH₀V_ne
          omega
      let 𝒯 : Finset (Submodule F W') :=
        univ.filter fun T : Submodule F W' ↦ T ≤ M ∧ Module.finrank F T = l₀ + 1
      have h𝒯_card : #𝒯 ≤ qBinom q (k ^ 2) (l₀ + 1) := by
        rw [Submodule.card_le_and_finrank_eq M (l₀ + 1)]
        exact qBinom_mono_left (by omega) hM_dim
      have hcover : 𝒱' ⊆ 𝒯.biUnion (fun T ↦ 𝒱'.filter fun V ↦ T ≤ V) := by
        intro V hV
        obtain ⟨T, hTMV, hTdim⟩ := Submodule.exists_le_and_finrank_eq (M ⊓ V) (hMV_ge V hV)
        exact mem_biUnion.mpr ⟨T,
          mem_filter.mpr ⟨mem_univ T, hTMV.trans inf_le_left, hTdim⟩,
          mem_filter.mpr ⟨hV, hTMV.trans inf_le_right⟩⟩
      have hslice : ∀ T ∈ 𝒯,
          #(𝒱'.filter fun V ↦ T ≤ V) ≤ ∑ j ∈ range s, qBinom q (n - l₀ - 1) j := by
        intro T hT
        have hTdim : Module.finrank F T = l₀ + 1 := (mem_filter.mp hT).2.2
        let slice : Finset (Submodule F W') := 𝒱'.filter fun V ↦ T ≤ V
        have hTV : ∀ V ∈ slice, T ≤ V := fun V hV ↦ (mem_filter.mp hV).2
        have hinjT : Set.InjOn (fun V : Submodule F W' ↦ V.map T.mkQ) (slice : Set _) :=
          injOn_map_mkQ fun V hV ↦ hTV V (mem_coe.mp hV)
        let Lstar : Finset ℕ := (L'.erase l₀).image (· - (l₀ + 1))
        have hintT : IsSubspaceIntersectingOf (Lstar : Set ℕ)
            ((slice.image fun V ↦ V.map T.mkQ) : Set (Submodule F (W' ⧸ T))) := by
          rw [isSubspaceIntersectingOf_iff]
          intro U' hU' V' hV' hne'
          rcases mem_image.mp (mem_coe.mp hU') with ⟨U, hU, rfl⟩
          rcases mem_image.mp (mem_coe.mp hV') with ⟨V, hV, rfl⟩
          have hUV : U ≠ V := fun h ↦ hne' (congrArg _ h)
          have hmemL : Module.finrank F ↥(U ⊓ V) ∈ L' :=
            mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱'
              (mem_filter.mp hU).1 (mem_filter.mp hV).1 hUV)
          have hT_UV : T ≤ U ⊓ V := le_inf (hTV U hU) (hTV V hV)
          have hge_succ : l₀ + 1 ≤ Module.finrank F ↥(U ⊓ V) :=
            hTdim ▸ Submodule.finrank_mono hT_UV
          have hmem_erase : Module.finrank F ↥(U ⊓ V) ∈ L'.erase l₀ :=
            mem_erase.mpr ⟨by omega, hmemL⟩
          rw [← map_mkQ_inf_eq (hTV U hU) (hTV V hV), finrank_map_mkQ_eq hT_UV, hTdim]
          exact mem_coe.mpr (mem_image_of_mem _ hmem_erase)
        have h13 := thm1_13 hintT
        have hdim_quot : Module.finrank F (W' ⧸ T) = n - l₀ - 1 := by
          rw [finrank_quotient_eq_sub T, hTdim]
          omega
        rw [card_image_of_injOn hinjT, hdim_quot] at h13
        have hLstar_lt : #Lstar < s := by
          have hl₀_mem : l₀ ∈ L' := hl₀ ▸ min'_mem L' hL'
          exact card_image_le.trans_lt (card_erase_lt_of_mem hl₀_mem)
        exact h13.trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (Nat.succ_le_of_lt hLstar_lt)) fun _ _ _ ↦ Nat.zero_le _)
      have hNl₀_pos : 1 ≤ n - l₀ := by
        have hk2_ge : l₀ + 1 ≤ k ^ 2 :=
          hkl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) k)
        have hqb_pos : 1 ≤ qBinom q (k ^ 2) (l₀ + 1) := Nat.qBinom_pos q hk2_ge
        have hqs_gt : 1 ≤ q ^ s - 1 := by
          have : 1 < q ^ s := Nat.one_lt_pow (by omega) (by omega)
          omega
        have hge2 : 2 ≤ q ^ (n - l₀) := by
          have : 1 ≤ (q ^ s - 1) * qBinom q (k ^ 2) (l₀ + 1) := Nat.mul_le_mul hqs_gt hqb_pos
          omega
        by_contra h0
        have hn0 : n - l₀ = 0 := by omega
        rw [hn0, pow_zero] at hge2
        omega
      calc #𝒱' ≤ #(𝒯.biUnion (fun T ↦ 𝒱'.filter fun V ↦ T ≤ V)) := card_le_card hcover
        _ ≤ ∑ T ∈ 𝒯, #(𝒱'.filter fun V ↦ T ≤ V) := card_biUnion_le
        _ ≤ ∑ _ ∈ 𝒯, ∑ j ∈ range s, qBinom q (n - l₀ - 1) j := sum_le_sum hslice
        _ = #𝒯 * ∑ j ∈ range s, qBinom q (n - l₀ - 1) j := by simp
        _ ≤ qBinom q (k ^ 2) (l₀ + 1) * ∑ j ∈ range s, qBinom q (n - l₀ - 1) j :=
          Nat.mul_le_mul_right _ h𝒯_card
        _ ≤ ∑ j ∈ range (s + 1), qBinom q (n - l₀) j :=
          lzx_qBinom_sum_bound hq hNl₀_pos hexp'
    · -- `1 ≤ t < l₀`: quotient `W'` by `Z` and apply strong induction at `l₀ - t < l₀`.
      have hZV : ∀ V ∈ 𝒱', Z ≤ V := fun V hV ↦ inf'_le id hV
      have hinjZ : Set.InjOn (fun V : Submodule F W' ↦ V.map Z.mkQ) (𝒱' : Set _) :=
        injOn_map_mkQ fun V hV ↦ hZV V (mem_coe.mp hV)
      let 𝒱q : Finset (Submodule F (W' ⧸ Z)) := 𝒱'.image fun V ↦ V.map Z.mkQ
      let Lq : Finset ℕ := L'.image (· - t)
      have hLq_ne : Lq.Nonempty := hL'.image _
      have hLq_card : #Lq = s := by
        refine card_image_of_injOn fun x hx y hy hxy ↦ ?_
        have hxl : l₀ ≤ x := hl₀ ▸ min'_le L' x (mem_coe.mp hx)
        have hyl : l₀ ≤ y := hl₀ ▸ min'_le L' y (mem_coe.mp hy)
        omega
      have hLq_min : Lq.min' hLq_ne = l₀ - t := by
        refine le_antisymm ?_ ?_
        · have hl₀_mem : l₀ ∈ L' := hl₀ ▸ min'_mem L' hL'
          exact min'_le Lq (l₀ - t) (mem_image_of_mem (· - t) hl₀_mem)
        · refine le_min' Lq _ _ fun y hy ↦ ?_
          rcases mem_image.mp hy with ⟨x, hx, rfl⟩
          exact Nat.sub_le_sub_right (hl₀ ▸ min'_le L' x hx) t
      have h𝒱q_int : IsSubspaceIntersectingOf (Lq : Set ℕ)
          (𝒱q : Set (Submodule F (W' ⧸ Z))) := by
        rw [isSubspaceIntersectingOf_iff]
        intro U' hU' V' hV' hne'
        rcases mem_image.mp (mem_coe.mp hU') with ⟨U, hU, rfl⟩
        rcases mem_image.mp (mem_coe.mp hV') with ⟨V, hV, rfl⟩
        have hUV : U ≠ V := fun h ↦ hne' (congrArg _ h)
        have hmemL : Module.finrank F ↥(U ⊓ V) ∈ L' :=
          mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱' hU hV hUV)
        rw [← map_mkQ_inf_eq (hZV U hU) (hZV V hV),
          finrank_map_mkQ_eq (le_inf (hZV U hU) (hZV V hV))]
        exact mem_coe.mpr (mem_image_of_mem (· - t) hmemL)
      have hkq_le : maxSubspaceDim 𝒱q ≤ k - t := by
        rw [maxSubspaceDim_def]
        refine Finset.sup_le fun U' hU' ↦ ?_
        rcases mem_image.mp hU' with ⟨U, hU, rfl⟩
        rw [finrank_map_mkQ_eq (hZV U hU)]
        exact Nat.sub_le_sub_right (finrank_le_maxSubspaceDim hU) t
      have hsq_add : (maxSubspaceDim 𝒱q) ^ 2 + t ≤ k ^ 2 := by
        have h1 : (maxSubspaceDim 𝒱q) ^ 2 ≤ (k - t) ^ 2 := Nat.pow_le_pow_left hkq_le 2
        obtain ⟨d, hkd⟩ : ∃ d, k = d + t := ⟨k - t, by omega⟩
        have hd1 : 1 ≤ d := by omega
        have h2 : d ^ 2 + t ≤ (d + t) ^ 2 := by
          calc d ^ 2 + t ≤ d ^ 2 + 2 * d * t + t ^ 2 := by
                have : t ≤ 2 * d * t := by
                  calc t = 1 * t := (one_mul t).symm
                    _ ≤ 2 * d * t := Nat.mul_le_mul_right t (by omega)
                omega
            _ = (d + t) ^ 2 := by ring
        rw [hkd, Nat.add_sub_cancel] at h1
        rw [hkd]
        omega
      have hqb_le : qBinom q ((maxSubspaceDim 𝒱q) ^ 2) (l₀ - t + 1) ≤
          qBinom q (k ^ 2) (l₀ + 1) := by
        have hshift := qBinom_le_qBinom_add_of_add_le (j := l₀ - t + 1)
          (by omega : 1 ≤ q) hsq_add
        rwa [show l₀ - t + 1 + t = l₀ + 1 by omega] at hshift
      have hdim_W'Z : Module.finrank F (W' ⧸ Z) = n - t := finrank_quotient_eq_sub Z
      have hsub_eq : Module.finrank F (W' ⧸ Z) - (l₀ - t) = n - l₀ := by
        rw [hdim_W'Z]
        omega
      have hexp_q :
          (q ^ #Lq - 1) * qBinom q ((maxSubspaceDim 𝒱q) ^ 2) (l₀ - t + 1) + 1 ≤
            q ^ (Module.finrank F (W' ⧸ Z) - (l₀ - t)) := by
        rw [hLq_card, hsub_eq]
        exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hqb_le) 1).trans hexp'
      have hres := ih (l₀ - t) (by omega) hLq_ne hLq_min h𝒱q_int
        (by rw [hdim_W'Z]; omega) hexp_q
      rwa [card_image_of_injOn hinjZ, hLq_card, hsub_eq] at hres

/-- **Theorem 1.15** (`\label{thm1.15}`, `main.tex:303-309`): over a finite field `F` of order
`q = Fintype.card F`, let `L : Finset ℕ` be a nonempty set of `s = #L` positive integers
(`1 ≤ L.min' hL`) and let `𝒱` be an `L`-intersecting family of subspaces of `W`. If
`subspaceSnevilyThreshold (Fintype.card F) #L (maxSubspaceDim 𝒱) (L.min' hL) ≤
 (Module.finrank F W : ℝ)`, then `#𝒱 < qBinom (Fintype.card F) (Module.finrank F W) #L`. -/
theorem thm1_15 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {L : Finset ℕ} (hL : L.Nonempty) (hl₁_pos : 1 ≤ L.min' hL)
    {𝒱 : Finset (Submodule F W)}
    (h𝒱 : IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule F W)))
    (hn : subspaceSnevilyThreshold (Fintype.card F) #L (maxSubspaceDim 𝒱) (L.min' hL) ≤
      (Module.finrank F W : ℝ)) :
    #𝒱 < qBinom (Fintype.card F) (Module.finrank F W) #L := by
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨h2s, hl₁_le, hexp⟩ := (subspaceSnevilyThreshold_le_iff hq).mp hn
  have hlzx := subspace_lzx_bound hL h𝒱 hl₁_le hexp
  have hmono : ∑ j ∈ range (#L + 1), qBinom q (Module.finrank F W - L.min' hL) j ≤
      ∑ j ∈ range (#L + 1), qBinom q (Module.finrank F W - 1) j :=
    sum_le_sum fun j _ ↦ qBinom_mono_left (by omega) (by omega)
  exact (hlzx.trans hmono).trans_lt (lem3_2 (card_pos.mpr hL) hq h2s)

/-- **Theorem 1.16** (`\label{thm1.16}`, `main.tex:311-318`): over a finite field `F` of order
`q = Fintype.card F`, let `L : Finset ℕ` be a nonempty set of `s = #L` nonnegative integers and let
`𝒱` be a Sperner `L`-intersecting family of subspaces of `W`. If
`subspaceSnevilyThreshold (Fintype.card F) #L (maxSubspaceDim 𝒱) (L.min' hL) ≤
 (Module.finrank F W : ℝ)`, then `#𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) #L`, and
equality holds only if `L = range #L`. -/
theorem thm1_16 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {L : Finset ℕ} (hL : L.Nonempty)
    {𝒱 : Finset (Submodule F W)}
    (hSperner : IsSpernerSubspaceFamily (𝒱 : Set (Submodule F W)))
    (h𝒱 : IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule F W)))
    (hn : subspaceSnevilyThreshold (Fintype.card F) #L (maxSubspaceDim 𝒱) (L.min' hL) ≤
      (Module.finrank F W : ℝ)) :
    #𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) #L ∧
      (#𝒱 = qBinom (Fintype.card F) (Module.finrank F W) #L → L = range #L) := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set n : ℕ := Module.finrank F W
  suffices hmain : ∀ (s : ℕ) {L' : Finset ℕ} (hL' : L'.Nonempty)
      {𝒱' : Finset (Submodule F W)},
      #L' = s →
      IsSpernerSubspaceFamily (𝒱' : Set (Submodule F W)) →
      IsSubspaceIntersectingOf (L' : Set ℕ) (𝒱' : Set (Submodule F W)) →
      subspaceSnevilyThreshold q s (maxSubspaceDim 𝒱') (L'.min' hL') ≤ (n : ℝ) →
      #𝒱' ≤ qBinom q n s ∧ (#𝒱' = qBinom q n s → L' = range s) from
    hmain #L hL rfl hSperner h𝒱 hn
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro L' hL' 𝒱' hs_eq hSp hInt hthresh
    rcases Nat.eq_zero_or_pos (L'.min' hL') with hl₀ | hl_pos
    · obtain ⟨h2s, -, hexp⟩ := (subspaceSnevilyThreshold_le_iff hq).mp hthresh
      rw [hl₀, zero_add, Nat.sub_zero] at hexp
      by_cases hL_range : L' = range s
      · -- Case 1 (`main.tex:782-789`): `L' = {0, 1, ..., s - 1}`.
        refine ⟨?_, fun _ ↦ hL_range⟩
        let shrink : Submodule F W → Submodule F W := fun V ↦
          if hge : s ≤ Module.finrank F V then
            Classical.choose (Submodule.exists_le_and_finrank_eq V hge)
          else V
        have hshrink_pos : ∀ {V : Submodule F W} (hge : s ≤ Module.finrank F V),
            shrink V = Classical.choose (Submodule.exists_le_and_finrank_eq V hge) := by
          intro V hge
          simp [shrink, hge]
        have hshrink_neg : ∀ {V : Submodule F W}, ¬ s ≤ Module.finrank F V → shrink V = V := by
          intro V hnge
          simp [shrink, hnge]
        have hshrink_le : ∀ V : Submodule F W, shrink V ≤ V := by
          intro V
          by_cases hge : s ≤ Module.finrank F V
          · rw [hshrink_pos hge]
            exact (Classical.choose_spec (Submodule.exists_le_and_finrank_eq V hge)).1
          · rw [hshrink_neg hge]
        have hshrink_dim : ∀ V : Submodule F W, Module.finrank F (shrink V) ≤ s := by
          intro V
          by_cases hge : s ≤ Module.finrank F V
          · rw [hshrink_pos hge]
            exact (Classical.choose_spec (Submodule.exists_le_and_finrank_eq V hge)).2.le
          · rw [hshrink_neg hge]
            omega
        have hno_le : ∀ U ∈ 𝒱', ∀ V ∈ 𝒱', U ≠ V → ¬ shrink U ≤ shrink V := by
          intro U hU V hV hUV hle
          by_cases hUge : s ≤ Module.finrank F U
          · have hdim_s : Module.finrank F (shrink U) = s := by
              rw [hshrink_pos hUge]
              exact (Classical.choose_spec (Submodule.exists_le_and_finrank_eq U hUge)).2
            have hle_inf : shrink U ≤ U ⊓ V :=
              le_inf (hshrink_le U) (hle.trans (hshrink_le V))
            have hs_le_inf : s ≤ Module.finrank F ↥(U ⊓ V) :=
              hdim_s ▸ Submodule.finrank_mono hle_inf
            have hmemL : Module.finrank F ↥(U ⊓ V) ∈ L' :=
              mem_coe.mp (isSubspaceIntersectingOf_iff.mp hInt hU hV hUV)
            rw [hL_range, mem_range] at hmemL
            omega
          · have hshrink_U : shrink U = U := hshrink_neg hUge
            have hUV_le : U ≤ V := (hshrink_U ▸ hle).trans (hshrink_le V)
            exact isSpernerSubspaceFamily_iff.mp hSp hU hV hUV hUV_le
        have hinj : Set.InjOn shrink (𝒱' : Set (Submodule F W)) := by
          intro U hU V hV heq
          by_contra hUV
          exact hno_le U hU V hV hUV heq.le
        have hSp_img : IsSpernerSubspaceFamily ((𝒱'.image shrink) : Set (Submodule F W)) := by
          rw [isSpernerSubspaceFamily_iff]
          intro U' hU' V' hV' hne' hle'
          rcases mem_image.mp (mem_coe.mp hU') with ⟨U, hU, rfl⟩
          rcases mem_image.mp (mem_coe.mp hV') with ⟨V, hV, rfl⟩
          exact hno_le U hU V hV (fun h ↦ hne' (congrArg shrink h)) hle'
        have hdim_img : ∀ U' ∈ 𝒱'.image shrink, Module.finrank F U' ≤ s := by
          intro U' hU'
          rcases mem_image.mp hU' with ⟨U, _, rfl⟩
          exact hshrink_dim U
        rw [← card_image_of_injOn hinj]
        exact (thm3_4 h2s hSp_img hdim_img).1
      · -- Case 2 (`main.tex:791-829`): `0 ∈ L'` and `L' ≠ range s`, we prove `#𝒱' < qBinom q n s`.
        suffices hlt : #𝒱' < qBinom q n s from ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
        have h0_mem : 0 ∈ L' := hl₀ ▸ min'_mem L' hL'
        have hs_pos : 1 ≤ s := hs_eq ▸ card_pos.mpr hL'
        have hs2 : 2 ≤ s := by
          by_contra hs_lt2
          have hs1 : s = 1 := by omega
          have hsub0 : {0} ⊆ L' := singleton_subset_iff.mpr h0_mem
          have hL1 : L' = {0} := (eq_of_subset_of_card_le hsub0 (by simp [hs_eq, hs1])).symm
          exact hL_range (by rw [hL1, hs1]; decide)
        let 𝒱₁ : Finset (Submodule F W) := 𝒱'.filter fun V ↦ Module.finrank F V ≤ s
        let 𝒱₂ : Finset (Submodule F W) := 𝒱'.filter fun V ↦ s + 1 ≤ Module.finrank F V
        have hpart_card : #𝒱' = #𝒱₁ + #𝒱₂ := by
          have hunion : 𝒱₁ ∪ 𝒱₂ = 𝒱' := by
            ext V
            simp only [𝒱₁, 𝒱₂, mem_union, mem_filter]
            exact ⟨fun h ↦ h.elim And.left And.left, fun hV ↦ by
              by_cases h : Module.finrank F V ≤ s
              · exact Or.inl ⟨hV, h⟩
              · exact Or.inr ⟨hV, by omega⟩⟩
          have hdisj : Disjoint 𝒱₁ 𝒱₂ := by
            refine disjoint_left.mpr fun V h₁ h₂ ↦ ?_
            have := (mem_filter.mp h₁).2
            have := (mem_filter.mp h₂).2
            omega
          rw [← card_union_of_disjoint hdisj, hunion]
        let L₁ : Finset ℕ := L' ∩ range s
        have h0_L₁ : 0 ∈ L₁ := mem_inter.mpr ⟨h0_mem, mem_range.mpr hs_pos⟩
        have hL₁_ne : L₁.Nonempty := ⟨0, h0_L₁⟩
        have hL₁_min : L₁.min' hL₁_ne = 0 := le_antisymm (min'_le L₁ 0 h0_L₁) (Nat.zero_le _)
        have hL₁_lt : #L₁ < s := by
          have hsub : L₁ ⊆ L' := inter_subset_left
          refine lt_of_le_of_ne (hs_eq ▸ card_le_card hsub) fun heq_c ↦ ?_
          have hLL₁ : L₁ = L' := eq_of_subset_of_card_le hsub (by omega)
          have hL_sub_r : L' ⊆ range s := hLL₁ ▸ inter_subset_right
          have hLr : L' = range s := eq_of_subset_of_card_le hL_sub_r (by simp [hs_eq])
          exact hL_range hLr
        have h𝒱₁_int : IsSubspaceIntersectingOf (L₁ : Set ℕ) (𝒱₁ : Set (Submodule F W)) := by
          rw [isSubspaceIntersectingOf_iff]
          intro U hU V hV hUV
          have hU_mem : U ∈ 𝒱' := (mem_filter.mp (mem_coe.mp hU)).1
          have hV_mem : V ∈ 𝒱' := (mem_filter.mp (mem_coe.mp hV)).1
          have hU_le : Module.finrank F U ≤ s := (mem_filter.mp (mem_coe.mp hU)).2
          have hnUV : ¬ U ≤ V := isSpernerSubspaceFamily_iff.mp hSp hU_mem hV_mem hUV
          have hinf_lt : Module.finrank F ↥(U ⊓ V) < Module.finrank F U := by
            refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_left) fun heq ↦ ?_
            exact hnUV (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left heq))
          have hmemL : Module.finrank F ↥(U ⊓ V) ∈ L' :=
            mem_coe.mp (isSubspaceIntersectingOf_iff.mp hInt hU_mem hV_mem hUV)
          exact mem_coe.mpr (mem_inter.mpr ⟨hmemL, mem_range.mpr (hinf_lt.trans_le hU_le)⟩)
        have hthresh₁ :
            subspaceSnevilyThreshold q #L₁ (maxSubspaceDim 𝒱₁) (L₁.min' hL₁_ne) ≤ (n : ℝ) := by
          rw [subspaceSnevilyThreshold_le_iff hq, hL₁_min, zero_add, Nat.sub_zero]
          refine ⟨by omega, Nat.zero_le n, ?_⟩
          have hk₁_le : (maxSubspaceDim 𝒱₁) ^ 2 ≤ (maxSubspaceDim 𝒱') ^ 2 :=
            Nat.pow_le_pow_left (maxSubspaceDim_mono (filter_subset _ 𝒱')) 2
          have hqb_le : qBinom q ((maxSubspaceDim 𝒱₁) ^ 2) 1 ≤
              qBinom q ((maxSubspaceDim 𝒱') ^ 2) 1 :=
            qBinom_mono_left (by omega) hk₁_le
          have hpow_le : q ^ #L₁ - 1 ≤ q ^ s - 1 :=
            Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hL₁_lt.le) 1
          exact (Nat.add_le_add_right (Nat.mul_le_mul hpow_le hqb_le) 1).trans hexp
        have h𝒱₁_le : #𝒱₁ ≤ qBinom q n (s - 1) := by
          have hih := (ih #L₁ hL₁_lt hL₁_ne rfl (hSp.anti (filter_subset _ 𝒱')) h𝒱₁_int hthresh₁).1
          exact hih.trans
            (qBinom_le_qBinom_of_le_of_le_half hq (by omega : #L₁ ≤ s - 1) (by omega))
        let lines : Finset (Submodule F W) :=
          univ.filter fun R : Submodule F W ↦ Module.finrank F R = 1
        have hlines_card : #lines = qBinom q n 1 := Submodule.card_finrank_eq 1
        have hslice_R : ∀ R ∈ lines,
            #(𝒱'.filter fun V ↦ R ≤ V) ≤ ∑ j ∈ range s, qBinom q (n - 1) j := by
          intro R hR
          have hR1 : Module.finrank F R = 1 := (mem_filter.mp hR).2
          let 𝒱R : Finset (Submodule F W) := 𝒱'.filter fun V ↦ R ≤ V
          have hRV : ∀ V ∈ 𝒱R, R ≤ V := fun V hV ↦ (mem_filter.mp hV).2
          have hinjR : Set.InjOn (fun V : Submodule F W ↦ V.map R.mkQ) (𝒱R : Set _) :=
            injOn_map_mkQ fun V hV ↦ hRV V (mem_coe.mp hV)
          let Lstar : Finset ℕ := (L'.erase 0).image (· - 1)
          have hintR : IsSubspaceIntersectingOf (Lstar : Set ℕ)
              ((𝒱R.image fun V ↦ V.map R.mkQ) : Set (Submodule F (W ⧸ R))) := by
            rw [isSubspaceIntersectingOf_iff]
            intro U' hU' V' hV' hne'
            rcases mem_image.mp (mem_coe.mp hU') with ⟨U, hU, rfl⟩
            rcases mem_image.mp (mem_coe.mp hV') with ⟨V, hV, rfl⟩
            have hUV : U ≠ V := fun h ↦ hne' (congrArg _ h)
            have hmemL : Module.finrank F ↥(U ⊓ V) ∈ L' :=
              mem_coe.mp (isSubspaceIntersectingOf_iff.mp hInt
                (mem_filter.mp hU).1 (mem_filter.mp hV).1 hUV)
            have hR_UV : R ≤ U ⊓ V := le_inf (hRV U hU) (hRV V hV)
            have hge1 : 1 ≤ Module.finrank F ↥(U ⊓ V) :=
              hR1.symm.trans_le (Submodule.finrank_mono hR_UV)
            rw [← map_mkQ_inf_eq (hRV U hU) (hRV V hV), finrank_map_mkQ_eq hR_UV, hR1]
            exact mem_coe.mpr (mem_image_of_mem _ (mem_erase.mpr ⟨by omega, hmemL⟩))
          have h13 := thm1_13 hintR
          rw [card_image_of_injOn hinjR, finrank_quotient_eq_sub R, hR1] at h13
          have hLstar_lt : #Lstar < s := by
            rw [← hs_eq]
            exact card_image_le.trans_lt (card_erase_lt_of_mem h0_mem)
          exact h13.trans (sum_le_sum_of_subset_of_nonneg
            (range_mono (Nat.succ_le_of_lt hLstar_lt)) fun _ _ _ ↦ Nat.zero_le _)
        let inc : Finset (Submodule F W × Submodule F W) :=
          (lines ×ˢ 𝒱₂).filter fun p ↦ p.1 ≤ p.2
        have hinc_low : #𝒱₂ * qBinom q (s + 1) 1 ≤ #inc := by
          have hfib : ∀ V ∈ 𝒱₂, qBinom q (s + 1) 1 ≤ #(lines.filter fun R ↦ R ≤ V) := by
            intro V hV
            have hV_ge_s1 : s + 1 ≤ Module.finrank F V := (mem_filter.mp hV).2
            have hcard := Submodule.card_le_and_finrank_eq V 1
            have hfilt_eq :
                (univ.filter fun R : Submodule F W ↦ R ≤ V ∧ Module.finrank F R = 1) =
                  lines.filter (fun R ↦ R ≤ V) := by
              ext R
              simp only [lines, mem_filter, mem_univ, true_and]
              tauto
            rw [hfilt_eq] at hcard
            change #(lines.filter fun R ↦ R ≤ V) = qBinom q (Module.finrank F V) 1 at hcard
            rw [hcard]
            exact qBinom_mono_left (by omega) hV_ge_s1
          have hinc_eq : #inc = ∑ V ∈ 𝒱₂, #(lines.filter fun R ↦ R ≤ V) := by
            have hbij : #inc = #(𝒱₂.biUnion
                (fun V ↦ (lines.filter fun R ↦ R ≤ V).image (fun R ↦ (R, V)))) := by
              congr 1; ext ⟨R, V⟩
              simp only [inc, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨hR, hV⟩, hRV⟩
                exact ⟨V, hV, R, ⟨hR, hRV⟩, rfl, rfl⟩
              · rintro ⟨V', hV', R', ⟨hR', hRV'⟩, rfl, rfl⟩
                exact ⟨⟨hR', hV'⟩, hRV'⟩
            have hdisj_V :
                (↑𝒱₂ : Set (Submodule F W)).PairwiseDisjoint
                  (fun V ↦ (lines.filter fun R ↦ R ≤ V).image (fun R ↦ (R, V))) := by
              intro V₁ _ V₂ _ hne
              refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
              rcases mem_image.mp hp₁ with ⟨R₁, _, rfl⟩
              rcases mem_image.mp hp₂ with ⟨R₂, _, h2⟩
              exact hne (Prod.ext_iff.mp h2).2.symm
            rw [hbij, card_biUnion hdisj_V]
            refine sum_congr rfl fun V _ ↦
              card_image_of_injective _ fun R₁ R₂ h ↦ (Prod.ext_iff.mp h).1
          rw [hinc_eq]
          calc #𝒱₂ * qBinom q (s + 1) 1
            _ = ∑ _ ∈ 𝒱₂, qBinom q (s + 1) 1 := by simp
            _ ≤ ∑ V ∈ 𝒱₂, #(lines.filter fun R ↦ R ≤ V) := sum_le_sum hfib
        have hinc_high : #inc ≤ qBinom q n 1 * ∑ j ∈ range s, qBinom q (n - 1) j := by
          have hfib : ∀ R ∈ lines,
              #(𝒱₂.filter fun V ↦ R ≤ V) ≤ ∑ j ∈ range s, qBinom q (n - 1) j := by
            intro R hR
            refine (card_le_card ?_).trans (hslice_R R hR)
            intro V hV
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hV).1).1, (mem_filter.mp hV).2⟩
          have hinc_eq : #inc = ∑ R ∈ lines, #(𝒱₂.filter fun V ↦ R ≤ V) := by
            have hbij : #inc = #(lines.biUnion
                (fun R ↦ (𝒱₂.filter fun V ↦ R ≤ V).image (fun V ↦ (R, V)))) := by
              congr 1; ext ⟨R, V⟩
              simp only [inc, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨hR, hV⟩, hRV⟩
                exact ⟨R, hR, V, ⟨hV, hRV⟩, rfl, rfl⟩
              · rintro ⟨R', hR', V', ⟨hV', hRV'⟩, rfl, rfl⟩
                exact ⟨⟨hR', hV'⟩, hRV'⟩
            have hdisj_R :
                (↑lines : Set (Submodule F W)).PairwiseDisjoint
                  (fun R ↦ (𝒱₂.filter fun V ↦ R ≤ V).image (fun V ↦ (R, V))) := by
              intro R₁ _ R₂ _ hne
              refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
              rcases mem_image.mp hp₁ with ⟨V₁, _, rfl⟩
              rcases mem_image.mp hp₂ with ⟨V₂, _, h2⟩
              exact hne (Prod.ext_iff.mp h2).1.symm
            rw [hbij, card_biUnion hdisj_R]
            refine sum_congr rfl fun R _ ↦
              card_image_of_injective _ fun V₁ V₂ h ↦ (Prod.ext_iff.mp h).2
          rw [hinc_eq]
          calc ∑ R ∈ lines, #(𝒱₂.filter fun V ↦ R ≤ V)
            _ ≤ ∑ _ ∈ lines, ∑ j ∈ range s, qBinom q (n - 1) j := sum_le_sum hfib
            _ = #lines * ∑ j ∈ range s, qBinom q (n - 1) j := by simp
            _ = qBinom q n 1 * ∑ j ∈ range s, qBinom q (n - 1) j := by rw [hlines_card]
        have hpos_s1 : 0 < qBinom q (s + 1) 1 := Nat.qBinom_pos q (by omega)
        have hprod_lt : #𝒱' * qBinom q (s + 1) 1 < qBinom q n s * qBinom q (s + 1) 1 := by
          calc #𝒱' * qBinom q (s + 1) 1
            _ = #𝒱₁ * qBinom q (s + 1) 1 + #𝒱₂ * qBinom q (s + 1) 1 := by
                rw [hpart_card, Nat.add_mul]
            _ ≤ qBinom q n (s - 1) * qBinom q (s + 1) 1 +
                  qBinom q n 1 * ∑ j ∈ range s, qBinom q (n - 1) j :=
              Nat.add_le_add (Nat.mul_le_mul_right _ h𝒱₁_le) (hinc_low.trans hinc_high)
            _ < qBinom q n s * qBinom q (s + 1) 1 :=
              thm1_16_case2_qBinom_lt hq hs2 h2s
        by_contra hnot_lt
        have hge_s : qBinom q n s ≤ #𝒱' := Nat.le_of_not_lt hnot_lt
        have := Nat.mul_le_mul_right (qBinom q (s + 1) 1) hge_s
        omega
    · -- `1 ≤ L'.min' hL'`: Theorem 1.15 gives strict inequality `#𝒱' < qBinom q n s`.
      have hlt : #𝒱' < qBinom q n s := by
        simpa [hs_eq] using thm1_15 hL' hl_pos hInt (by simpa [hs_eq] using hthresh)
      exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩

/-- **Corollary 1.17** (`\label{cor1.17}`, `main.tex:324-331`): over a finite field `F` of order
`q = Fintype.card F`, let `L : Finset ℕ` be a nonempty set of `s = #L` nonnegative integers and let
`𝒱` be an `L`-intersecting family of subspaces of `W` such that `Module.finrank F V ∉ L` for every
`V ∈ 𝒱`. If
`subspaceSnevilyThreshold (Fintype.card F) #L (maxSubspaceDim 𝒱) (L.min' hL) ≤
 (Module.finrank F W : ℝ)`, then `#𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) #L`, and
equality holds only if `L = range #L`. -/
theorem cor1_17 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {L : Finset ℕ} (hL : L.Nonempty)
    {𝒱 : Finset (Submodule F W)}
    (h𝒱 : IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule F W)))
    (hnotMem : ∀ V ∈ 𝒱, Module.finrank F V ∉ L)
    (hn : subspaceSnevilyThreshold (Fintype.card F) #L (maxSubspaceDim 𝒱) (L.min' hL) ≤
      (Module.finrank F W : ℝ)) :
    #𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) #L ∧
      (#𝒱 = qBinom (Fintype.card F) (Module.finrank F W) #L → L = range #L) :=
  thm1_16 hL (h𝒱.isSpernerSubspaceFamily_of_finrank_notMem fun V hV ↦ hnotMem V (mem_coe.mp hV))
    h𝒱 hn

/-- Concrete sharpness witness (`main.tex:320`) for Theorem 1.16 and Corollary 1.17 over `F = ZMod
2` and `W = Fin 5 → ZMod 2` (`q = 2, n = 5`): for `L = {0}` (`s = 1, l₁ = 0`), the family `𝒱` of all
`1`-dimensional subspaces of `W` (`k = 1`) satisfies `subspaceSnevilyThreshold 2 1 1 0 ≤ 5`
(`(2^1 - 1) * qBinom 2 1 1 + 1 = 2 ≤ 2^5` and `2 * 1 + 1 = 3 ≤ 5`) and attains
`#𝒱 = 31 = qBinom 2 5 1`. -/
theorem exists_thm1_16_attainment_zmod_two :
    ∃ (L : Finset ℕ) (hL : L.Nonempty)
      (𝒱 : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      #L = 1 ∧
      IsSpernerSubspaceFamily (𝒱 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) ∧
      IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) ∧
      (∀ V ∈ 𝒱, Module.finrank (ZMod 2) V ∉ L) ∧
      subspaceSnevilyThreshold (Fintype.card (ZMod 2)) #L (maxSubspaceDim 𝒱) (L.min' hL) ≤
        (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) : ℝ) ∧
      #𝒱 = qBinom (Fintype.card (ZMod 2))
        (Module.finrank (ZMod 2) (Fin 5 → ZMod 2)) #L := by
  classical
  let L : Finset ℕ := {0}
  let 𝒱 : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    univ.filter fun V : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦ Module.finrank (ZMod 2) V = 1
  have hLne : L.Nonempty := singleton_nonempty 0
  have hcard : #𝒱 = qBinom 2 5 1 := by
    have hc := Submodule.card_finrank_eq (F := ZMod 2) (V := Fin 5 → ZMod 2) 1
    rw [ZMod.card, Module.finrank_fin_fun] at hc
    exact hc
  refine ⟨L, hLne, 𝒱, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSpernerSubspaceFamily_iff]
    intro U hU V hV hUV hle
    have hU1 : Module.finrank (ZMod 2) U = 1 := (mem_filter.mp (mem_coe.mp hU)).2
    have hV1 : Module.finrank (ZMod 2) V = 1 := (mem_filter.mp (mem_coe.mp hV)).2
    exact hUV (Submodule.eq_of_le_of_finrank_eq hle (hU1.trans hV1.symm))
  · rw [isSubspaceIntersectingOf_iff]
    intro U hU V hV hUV
    have hU1 : Module.finrank (ZMod 2) U = 1 := (mem_filter.mp (mem_coe.mp hU)).2
    have hV1 : Module.finrank (ZMod 2) V = 1 := (mem_filter.mp (mem_coe.mp hV)).2
    have hnle : ¬ U ≤ V := fun hle ↦
      hUV (Submodule.eq_of_le_of_finrank_eq hle (hU1.trans hV1.symm))
    have hlt : Module.finrank (ZMod 2) (U ⊓ V : Submodule (ZMod 2) (Fin 5 → ZMod 2)) < 1 := by
      refine lt_of_le_of_ne ((Submodule.finrank_mono inf_le_left).trans_eq hU1) fun heq ↦ ?_
      exact hnle (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left
        (heq.trans hU1.symm)))
    change Module.finrank (ZMod 2) (U ⊓ V : Submodule (ZMod 2) (Fin 5 → ZMod 2)) ∈ ({0} : Finset ℕ)
    rw [mem_singleton]
    omega
  · intro V hV
    rw [(mem_filter.mp hV).2]
    decide
  · rw [ZMod.card, Module.finrank_fin_fun, subspaceSnevilyThreshold_le_iff (by decide : 2 ≤ 2)]
    have hk_le : maxSubspaceDim 𝒱 ≤ 1 := by
      rw [maxSubspaceDim_def]
      exact Finset.sup_le fun V hV ↦ ((mem_filter.mp hV).2).le
    have hmin0 : L.min' hLne = 0 := by simp [L]
    have hL1 : #L = 1 := by decide
    rw [hmin0, hL1, zero_add, Nat.sub_zero]
    refine ⟨by decide, Nat.zero_le 5, ?_⟩
    have hqb_le : qBinom 2 ((maxSubspaceDim 𝒱) ^ 2) 1 ≤ qBinom 2 1 1 :=
      qBinom_mono_left (by decide) (by have := Nat.pow_le_pow_left hk_le 2; omega)
    have h11 : qBinom 2 1 1 = 1 := by decide
    omega
  · rw [hcard, ZMod.card, Module.finrank_fin_fun, show #L = 1 by decide]

end MainSubspaceTheorems

end Papers.arxiv_2403_04139
end
