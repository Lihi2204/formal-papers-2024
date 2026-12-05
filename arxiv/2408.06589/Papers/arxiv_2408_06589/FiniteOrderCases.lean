module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Nasybullov, I. Novikov, "Classification
   of $\lambda$-homomorphic braces on $\mathbb{Z}^2$", arXiv:2408.06589,
   https://arxiv.org/abs/2408.06589v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_06589/README.md.
-/

public import Papers.arxiv_2408_06589.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Order Cases of Theorem 1 for $\lambda$-Homomorphic Braces on $\mathbb{Z}^2$

This module formalizes Cases 1–4 of Theorem 1 in T. Nasybullov and I. Novikov,
"Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$" (`arXiv:2408.06589v1`), covering
all matrices $\varphi \in \mathrm{GL}_2(\mathbb{Z})$ of finite multiplicative orders
$|\varphi| \in \{2, 3, 4, 6\}$ ($\varphi \neq -I_2$), as well as the converse sufficiency of all
finite-order families in Table 1 (`Table1Case1_1` and `Table1Case1_3` through `Table1Case4_2`).

## Main declarations

- `Papers.arxiv_2408_06589.theorem1_order2_necessary`: necessity of Table 1 (Cases 3.1, 3.2, 4.1,
  4.2) when $|\varphi| = 2$ and $\varphi \neq -1$.
- `Papers.arxiv_2408_06589.theorem1_order3_necessary`: necessity of Table 1 (Cases 1.4, 1.5, 1.6)
  when $|\varphi| = 3$.
- `Papers.arxiv_2408_06589.theorem1_order4_necessary`: impossibility of `SatisfiesBraceMatrixEqs`
  when $|\varphi| = 4$.
- `Papers.arxiv_2408_06589.theorem1_order6_necessary`: impossibility of `SatisfiesBraceMatrixEqs`
  when $|\varphi| = 6$.
- `Papers.arxiv_2408_06589.table1_finite_order_sufficient`: sufficiency of `Table1Case1_1` and
  `Table1Case1_3` through `Table1Case4_2` for `SatisfiesBraceMatrixEqs`.

## Source correspondence (`main.tex`, `arXiv:2408.06589v1`)

- Section 3 (`\label{ttthhhtt}`, Cases 1–4): `theorem1_order2_necessary`,
  `theorem1_order3_necessary`, `theorem1_order4_necessary`, `theorem1_order6_necessary`,
  `table1_finite_order_sufficient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_06589

open Matrix.GeneralLinearGroup

section FiniteOrderHelpers

private lemma neg_one_zpow_eq_one_iff (k : ℤ) :
    (-1 : GL (Fin 2) ℤ) ^ k = 1 ↔ (2 : ℤ) ∣ k := by
  have hord : orderOf (-1 : GL (Fin 2) ℤ) = 2 := by
    rw [orderOf_eq_two_iff]
    exact Or.inl rfl
  rw [← orderOf_dvd_iff_zpow_eq_one, hord]
  norm_num

private lemma neg_one_zpow_mul_zpow (g : GL (Fin 2) ℤ) (a b : ℤ) :
    g ^ a * (-g) ^ b = g ^ (a + b) * (-1 : GL (Fin 2) ℤ) ^ b := by
  have hneg : -g = g * (-1 : GL (Fin 2) ℤ) := by simp [mul_neg]
  have hcomm : Commute g (-1 : GL (Fin 2) ℤ) := Commute.neg_one_right g
  rw [hneg, hcomm.mul_zpow, ← mul_assoc, ← zpow_add]

private lemma order2_zpow_mul_neg_one_zpow_eq_one {φ : GL (Fin 2) ℤ}
    (hord : orderOf φ = 2) (hne : φ ≠ -1) (a b : ℤ)
    (heq : φ ^ a * (-1 : GL (Fin 2) ℤ) ^ b = 1) :
    (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  have hφ2 : φ ^ (2 : ℤ) = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hord]; norm_num
  have hsq : φ ^ (2 * a) = 1 := by
    calc φ ^ (2 * a) = (φ ^ a) ^ (2 : ℤ) := by rw [mul_comm, zpow_mul]
      _ = (φ ^ a * (-1 : GL (Fin 2) ℤ) ^ b) ^ (2 : ℤ) := by
          rw [(Commute.zpow_zpow (Commute.neg_one_right φ) a b).mul_zpow]
          have h1 : ((-1 : GL (Fin 2) ℤ) ^ b) ^ (2 : ℤ) = 1 := by
            rw [← zpow_mul, mul_comm, zpow_mul]
            have : (-1 : GL (Fin 2) ℤ) ^ (2 : ℤ) = 1 := by decide
            rw [this, one_zpow]
          rw [h1, mul_one]
      _ = 1 := by rw [heq, one_zpow]
  have hdvd_a : (2 : ℤ) ∣ a := by
    by_cases hb : (2 : ℤ) ∣ b
    · have hb1 : (-1 : GL (Fin 2) ℤ) ^ b = 1 := (neg_one_zpow_eq_one_iff b).mpr hb
      rw [hb1, mul_one] at heq
      rw [← orderOf_dvd_iff_zpow_eq_one, hord] at heq
      simpa using heq
    · exfalso
      have hb_odd : b % 2 = 1 := by omega
      have hb_eq : b = 2 * (b / 2) + 1 := by omega
      have hbm1 : (-1 : GL (Fin 2) ℤ) ^ b = -1 := by
        rw [hb_eq, zpow_add, zpow_one, (neg_one_zpow_eq_one_iff _).mpr ⟨b / 2, rfl⟩, one_mul]
      rw [hbm1, mul_neg, mul_one] at heq
      have hφa : φ ^ a = -1 := neg_eq_iff_eq_neg.mp heq
      have ha_cases : (2 : ℤ) ∣ a ∨ a % 2 = 1 := by omega
      rcases ha_cases with ha2 | ha1
      · have : φ ^ a = 1 := by
          rw [← orderOf_dvd_iff_zpow_eq_one, hord]; simpa using ha2
        rw [this] at hφa
        exact absurd hφa (by decide)
      · have ha_eq : a = 2 * (a / 2) + 1 := by omega
        have hφa' : φ ^ a = φ := by
          rw [ha_eq, zpow_add, zpow_one,
            (orderOf_dvd_iff_zpow_eq_one.mp (by rw [hord]; exact ⟨a / 2, by norm_num⟩)),
            one_mul]
        exact hne (hφa'.symm.trans hφa)
  refine ⟨hdvd_a, ?_⟩
  have ha1 : φ ^ a = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hord]; simpa using hdvd_a
  rw [ha1, one_mul] at heq
  exact (neg_one_zpow_eq_one_iff b).mp heq

private lemma odd_order_zpow_mul_neg_one_zpow_eq_one {φ : GL (Fin 2) ℤ} {n : ℕ}
    (hord : orderOf φ = n) (hodd : Odd n) (a b : ℤ)
    (heq : φ ^ a * (-1 : GL (Fin 2) ℤ) ^ b = 1) :
    (n : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  have hsq : φ ^ (2 * a) = 1 := by
    calc φ ^ (2 * a) = (φ ^ a) ^ (2 : ℤ) := by rw [mul_comm, zpow_mul]
      _ = (φ ^ a * (-1 : GL (Fin 2) ℤ) ^ b) ^ (2 : ℤ) := by
          rw [(Commute.zpow_zpow (Commute.neg_one_right φ) a b).mul_zpow]
          have h1 : ((-1 : GL (Fin 2) ℤ) ^ b) ^ (2 : ℤ) = 1 := by
            rw [← zpow_mul, mul_comm, zpow_mul]
            have : (-1 : GL (Fin 2) ℤ) ^ (2 : ℤ) = 1 := by decide
            rw [this, one_zpow]
          rw [h1, mul_one]
      _ = 1 := by rw [heq, one_zpow]
  rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hsq
  have hdvd_a : (n : ℤ) ∣ a := by
    rcases hodd with ⟨k, rfl⟩
    rcases hsq with ⟨c, hc⟩
    push_cast at hc ⊢
    have h1 : (2 : ℤ) ∣ (2 * (k : ℤ) + 1) * c := ⟨a, hc.symm⟩
    have h2 : (2 : ℤ) ∣ 2 * (k : ℤ) * c := ⟨(k : ℤ) * c, by ring⟩
    have hc_even : (2 : ℤ) ∣ c := by
      convert dvd_sub h1 h2 using 1
      ring
    rcases hc_even with ⟨d, rfl⟩
    refine ⟨d, ?_⟩
    linarith
  refine ⟨hdvd_a, ?_⟩
  have ha1 : φ ^ a = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hord]; exact hdvd_a
  rw [ha1, one_mul] at heq
  exact (neg_one_zpow_eq_one_iff b).mp heq

private lemma zpow_eq_one_of_dvd {φ : GL (Fin 2) ℤ} {n : ℕ}
    (hord : orderOf φ = n) {a : ℤ} (hdvd : (n : ℤ) ∣ a) : φ ^ a = 1 := by
  rw [← orderOf_dvd_iff_zpow_eq_one, hord]; exact hdvd

private lemma mem_centralizer_of_comm {φ ψ : GL (Fin 2) ℤ} (hcomm : φ * ψ = ψ * φ) :
    ψ ∈ (Subgroup.centralizer ({φ} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) :=
  Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; exact hcomm

private lemma absurd_of_psi_eq_neg_one {φ : GL (Fin 2) ℤ} {n : ℕ}
    (hord : orderOf φ = n) (hnot_dvd : ¬ (n : ℤ) ∣ (-2 : ℤ))
    (eq3 : φ ^ ((-1 : GL (Fin 2) ℤ) 0 0 - 1) *
      (-1 : GL (Fin 2) ℤ) ^ ((-1 : GL (Fin 2) ℤ) 1 0) = 1) :
    False := by
  have hm1 : (-1 : GL (Fin 2) ℤ) 0 0 = -1 := rfl
  have hm1' : (-1 : GL (Fin 2) ℤ) 1 0 = 0 := rfl
  rw [hm1, hm1', zpow_zero, mul_one, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq3
  exact hnot_dvd (by simpa using eq3)

private lemma absurd_of_psi_eq_neg_phi {φ : GL (Fin 2) ℤ} {n : ℕ}
    (hord : orderOf φ = n) (hnot_dvd : ¬ (n : ℤ) ∣ (-2 : ℤ))
    (eq1 : φ ^ (φ 0 0 - 1) * (-φ) ^ (φ 1 0) = 1)
    (eq3 : φ ^ ((-φ) 0 0 - 1) * (-φ) ^ ((-φ) 1 0) = 1) : False := by
  have h00 : (-φ) 0 0 = -φ 0 0 := rfl
  have h10 : (-φ) 1 0 = -φ 1 0 := rfl
  rw [neg_one_zpow_mul_zpow] at eq1 eq3
  rw [h00, h10] at eq3
  have hmul : φ ^ (-2 : ℤ) = 1 := by
    calc φ ^ (-2 : ℤ)
        = (φ ^ (φ 0 0 - 1 + φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0)) *
            (φ ^ (-φ 0 0 - 1 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (-φ 1 0)) := by
          have hc := Commute.zpow_zpow (Commute.neg_one_right φ) (-φ 0 0 - 1 + -φ 1 0) (φ 1 0)
          calc φ ^ (-2 : ℤ)
              = φ ^ (φ 0 0 - 1 + φ 1 0 + (-φ 0 0 - 1 + -φ 1 0)) *
                  (-1 : GL (Fin 2) ℤ) ^ (φ 1 0 + -φ 1 0) := by
                have ha : φ 0 0 - 1 + φ 1 0 + (-φ 0 0 - 1 + -φ 1 0) = -2 := by ring
                have hb : φ 1 0 + -φ 1 0 = 0 := by ring
                rw [ha, hb, zpow_zero, mul_one]
            _ = φ ^ (φ 0 0 - 1 + φ 1 0) * (φ ^ (-φ 0 0 - 1 + -φ 1 0) *
                  (-1 : GL (Fin 2) ℤ) ^ (φ 1 0)) * (-1 : GL (Fin 2) ℤ) ^ (-φ 1 0) := by
                rw [zpow_add, zpow_add]; group
            _ = _ := by rw [hc.eq]; group
      _ = 1 := by rw [eq1, eq3, mul_one]
  rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hmul
  exact hnot_dvd (by simpa using hmul)

end FiniteOrderHelpers

section Theorem1FiniteOrder

/-- **Theorem 1, Case 1 (`|\varphi| = 2`, `\varphi \neq -E`)**: if `(\varphi, \psi)` satisfies
`SatisfiesBraceMatrixEqs` and `orderOf \varphi = 2` with `\varphi \neq -1`, then `(\varphi, \psi)`
belongs to Case 3.1, 3.2, 4.1, or 4.2 of Table 1. -/
theorem theorem1_order2_necessary {φ ψ : GL (Fin 2) ℤ}
    (h : SatisfiesBraceMatrixEqs φ ψ) (hord : orderOf φ = 2) (hne : φ ≠ -1) :
    SatisfiesTable1 φ ψ := by
  rcases h with ⟨hcomm, eq1, eq2, eq3, eq4⟩
  have hprop := (orderOf_eq_two_iff φ).mp hord
  rcases hprop with rfl | ⟨hdet, htr⟩
  · exact absurd rfl hne
  have htr' : φ 0 0 + φ 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
  have hψ_mem := mem_centralizer_of_comm hcomm
  rw [centralizer_eq_of_orderOf_eq_two hord hne] at hψ_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ_mem
  rcases hψ_mem with rfl | rfl | hψ | rfl
  · -- Subcase ψ = 1 -> Table 1 Case 3.1
    rw [one_zpow, mul_one] at eq1 eq2
    rw [← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨hdet, by simp, ⟨φ 1 0, ?_⟩, htr, rfl⟩
    rw [isCongruentMod_iff_entries]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    refine ⟨eq1, eq2, ⟨0, by ring⟩, ?_⟩
    rcases eq1 with ⟨m, hm⟩
    exact ⟨-m - 1, by omega⟩
  · -- Subcase ψ = -1 -> Table 1 Case 3.2
    obtain ⟨h00, h10⟩ := order2_zpow_mul_neg_one_zpow_eq_one hord hne _ _ eq1
    obtain ⟨h01, h11⟩ := order2_zpow_mul_neg_one_zpow_eq_one hord hne _ _ eq2
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨hdet, by simp [Matrix.det_fin_two], ?_, htr, rfl⟩
    rw [isCongruentMod_iff_entries]
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
    exact ⟨h00, h01, h10, h11⟩
  · -- Subcase ψ = φ -> Table 1 Case 4.1
    rw [hψ] at eq1 eq2
    rw [← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl ⟨hdet, by rw [hψ]; exact hdet, ?_, htr, hψ⟩
    rcases eq1 with ⟨m, hm⟩
    rcases eq2 with ⟨n, hn⟩
    generalize hx : φ 0 0 = x at htr' hm hn
    by_cases heven : (2 : ℤ) ∣ x
    · right
      rcases heven with ⟨k, hk⟩
      rw [isCongruentMod_iff_entries]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, hx]
      exact ⟨⟨k, by omega⟩, ⟨n + k, by omega⟩, ⟨m - k, by omega⟩, ⟨-k, by omega⟩⟩
    · left
      obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
      rw [isCongruentMod_iff_entries]
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, hx]
      exact ⟨⟨q, by omega⟩, ⟨n + q + 1, by omega⟩, ⟨m - q, by omega⟩, ⟨-q - 1, by omega⟩⟩
  · -- Subcase ψ = -φ -> Table 1 Case 4.2
    rw [neg_one_zpow_mul_zpow] at eq1 eq2
    obtain ⟨ha1, hb1⟩ := order2_zpow_mul_neg_one_zpow_eq_one hord hne _ _ eq1
    obtain ⟨ha2, hb2⟩ := order2_zpow_mul_neg_one_zpow_eq_one hord hne _ _ eq2
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr ⟨hdet, by simp [Matrix.det_neg, hdet], ?_, htr, rfl⟩
    rw [isCongruentMod_iff_entries]
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
    refine ⟨?_, ?_, hb1, hb2⟩
    · rcases ha1 with ⟨c1, hc1⟩; rcases hb1 with ⟨c2, hc2⟩; exact ⟨c1 - c2, by omega⟩
    · rcases ha2 with ⟨c1, hc1⟩; rcases hb2 with ⟨c2, hc2⟩; exact ⟨c1 - c2, by omega⟩

/-- **Theorem 1, Case 2 (`|\varphi| = 3`)**: if `(\varphi, \psi)` satisfies
`SatisfiesBraceMatrixEqs` and `orderOf \varphi = 3`, then `(\varphi, \psi)` belongs to Case 1.4,
1.5, or 1.6 of Table 1. -/
theorem theorem1_order3_necessary {φ ψ : GL (Fin 2) ℤ}
    (h : SatisfiesBraceMatrixEqs φ ψ) (hord : orderOf φ = 3) :
    SatisfiesTable1 φ ψ := by
  rcases h with ⟨hcomm, eq1, eq2, eq3, eq4⟩
  obtain ⟨hdet, htr⟩ := (orderOf_eq_three_iff φ).mp hord
  have htr' : φ 0 0 + φ 1 1 = -1 := by simpa [Matrix.trace_fin_two] using htr
  have hψ_mem := mem_centralizer_of_comm hcomm
  rw [centralizer_eq_of_orderOf_eq_three hord] at hψ_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ_mem
  rcases hψ_mem with rfl | rfl | hψ | rfl | rfl | rfl
  · -- Subcase ψ = 1 -> Table 1 Case 1.4
    rw [one_zpow, mul_one] at eq1 eq2
    rw [← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hdet, by simp, ⟨φ 1 0, ?_⟩, htr, rfl⟩
    rw [isCongruentMod_iff_entries]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    rcases eq1 with ⟨m, hm⟩
    exact ⟨⟨m, hm⟩, eq2, ⟨0, by ring⟩, ⟨-m - 1, by omega⟩⟩
  · -- Subcase ψ = -1 -> impossible
    exact False.elim (absurd_of_psi_eq_neg_one hord (by norm_num) eq3)
  · -- Subcase ψ = φ -> Table 1 Case 1.5
    rw [hψ] at eq1 eq2
    rw [← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨hdet, by rw [hψ]; exact hdet, ?_, htr, hψ⟩
    rcases eq1 with ⟨m, hm⟩
    rcases eq2 with ⟨n, hn⟩
    generalize hx : φ 0 0 = x at htr' hm hn
    have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hmod with hr0 | hr1 | hr2
    · obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q := ⟨x / 3, by omega⟩
      left
      rw [isCongruentMod_iff_entries]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, hx]
      exact ⟨⟨q, by omega⟩, ⟨n + q, by omega⟩, ⟨m - q, by omega⟩, ⟨-q - 1, by omega⟩⟩
    · obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q + 1 := ⟨x / 3, by omega⟩
      right; right
      rw [isCongruentMod_iff_entries]
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, hx]
      exact ⟨⟨q, by omega⟩, ⟨n + q + 1, by omega⟩, ⟨m - q, by omega⟩, ⟨-q - 1, by omega⟩⟩
    · obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q + 2 := ⟨x / 3, by omega⟩
      right; left
      rw [isCongruentMod_iff_entries]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, hx]
      exact ⟨⟨q, by omega⟩, ⟨n + q + 1, by omega⟩, ⟨m - q - 1, by omega⟩, ⟨-q - 1, by omega⟩⟩
  · -- Subcase ψ = -φ -> impossible
    exact False.elim (absurd_of_psi_eq_neg_phi hord (by norm_num) eq1 eq3)
  · -- Subcase ψ = φ⁻¹ -> Table 1 Case 1.6
    have hinv_val := val_inv_of_det_eq_one hdet
    have h00 : (φ⁻¹) 0 0 = φ 1 1 := by
      have := congrFun (congrFun hinv_val 0) 0; simpa using this
    have h01 : (φ⁻¹) 0 1 = -φ 0 1 := by
      have := congrFun (congrFun hinv_val 0) 1; simpa using this
    have h10 : (φ⁻¹) 1 0 = -φ 1 0 := by
      have := congrFun (congrFun hinv_val 1) 0; simpa using this
    have h11 : (φ⁻¹) 1 1 = φ 0 0 := by
      have := congrFun (congrFun hinv_val 1) 1; simpa using this
    rw [inv_zpow, ← zpow_neg, ← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2 eq3 eq4
    rw [h00, h10] at eq3
    rw [h01, h11] at eq4
    norm_num at eq1 eq2 eq3 eq4
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨hdet, by simp [hdet], ?_, htr, rfl⟩
    rcases eq1 with ⟨m, hm⟩
    rcases eq2 with ⟨n, hn⟩
    generalize hx : φ 0 0 = x at htr' hm hn
    have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hmod with hr0 | hr1 | hr2
    · obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q := ⟨x / 3, by omega⟩
      left
      rw [isCongruentMod_iff_entries]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, hx]
      exact ⟨⟨q, by omega⟩, ⟨n - q - 1, by omega⟩, ⟨-m + q - 1, by omega⟩, ⟨-q - 1, by omega⟩⟩
    · obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q + 1 := ⟨x / 3, by omega⟩
      right; right
      rw [isCongruentMod_iff_entries]
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, hx]
      exact ⟨⟨q, by omega⟩, ⟨n - q - 1, by omega⟩, ⟨-m + q, by omega⟩, ⟨-q - 1, by omega⟩⟩
    · obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q + 2 := ⟨x / 3, by omega⟩
      right; left
      rw [isCongruentMod_iff_entries]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, hx]
      exact ⟨⟨q, by omega⟩, ⟨n - q - 2, by omega⟩, ⟨-m + q, by omega⟩, ⟨-q - 1, by omega⟩⟩
  · -- Subcase ψ = -φ⁻¹ -> impossible
    exfalso
    have hinv_val := val_inv_of_det_eq_one hdet
    have h00 : (-φ⁻¹) 0 0 = -φ 1 1 := by
      rw [Units.val_neg, Matrix.neg_apply]
      have := congrFun (congrFun hinv_val 0) 0; simpa using this
    have h10 : (-φ⁻¹) 1 0 = φ 1 0 := by
      rw [Units.val_neg, Matrix.neg_apply]
      have := congrFun (congrFun hinv_val 1) 0
      simpa using congrArg Neg.neg this
    rw [h00, h10] at eq3
    have hneg_inv : -φ⁻¹ = φ⁻¹ * (-1 : GL (Fin 2) ℤ) := by simp [mul_neg]
    have hcomm_inv : Commute (φ⁻¹) (-1 : GL (Fin 2) ℤ) := Commute.neg_one_right (φ⁻¹)
    rw [hneg_inv, hcomm_inv.mul_zpow, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add] at eq1 eq3
    have hφ1 : φ = 1 := by
      have h1' : φ ^ (φ 0 0 - 1 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0) = 1 := eq1
      have h3' : φ ^ (φ 0 0 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0) = 1 := by
        have hexp : -φ 1 1 - 1 + -φ 1 0 = φ 0 0 + -φ 1 0 := by linarith
        rwa [hexp] at eq3
      calc φ = (φ ^ (φ 0 0 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0)) *
              (φ ^ (φ 0 0 - 1 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0))⁻¹ := by
            rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
            have hc := Commute.zpow_zpow (Commute.neg_one_right φ)
              (φ 0 0 + -φ 1 0) (-(φ 1 0))
            calc φ = φ ^ (φ 0 0 + -φ 1 0 + -(φ 0 0 - 1 + -φ 1 0)) *
                    (-1 : GL (Fin 2) ℤ) ^ (φ 1 0 + -(φ 1 0)) := by
                  have ha : φ 0 0 + -φ 1 0 + -(φ 0 0 - 1 + -φ 1 0) = 1 := by ring
                  have hb : φ 1 0 + -(φ 1 0) = 0 := by ring
                  rw [ha, hb, zpow_one, zpow_zero, mul_one]
              _ = φ ^ (φ 0 0 + -φ 1 0) * ((-1 : GL (Fin 2) ℤ) ^ (φ 1 0) *
                    (-1 : GL (Fin 2) ℤ) ^ (-(φ 1 0))) *
                    φ ^ (-(φ 0 0 - 1 + -φ 1 0)) := by
                  rw [zpow_add, zpow_add]; group
              _ = _ := by simp only [mul_assoc]
        _ = 1 := by rw [h3', h1', inv_one, mul_one]
    rw [hφ1, orderOf_one] at hord
    omega

/-- **Theorem 1, Case 3 (`|\varphi| = 4`)**: no pair `(\varphi, \psi)` with `orderOf \varphi = 4`
satisfies `SatisfiesBraceMatrixEqs`. -/
theorem theorem1_order4_necessary {φ ψ : GL (Fin 2) ℤ}
    (h : SatisfiesBraceMatrixEqs φ ψ) (hord : orderOf φ = 4) :
    False := by
  rcases h with ⟨hcomm, eq1, eq2, eq3, _⟩
  obtain ⟨hdet, htr⟩ := (orderOf_eq_four_iff φ).mp hord
  have htr' : φ 0 0 + φ 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : φ 0 0 * φ 1 1 - φ 0 1 * φ 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hψ_mem := mem_centralizer_of_comm hcomm
  rw [centralizer_eq_of_orderOf_eq_four hord] at hψ_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ_mem
  rcases hψ_mem with rfl | rfl | hψ | rfl
  · -- ψ = 1
    rw [one_zpow, mul_one, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    rcases eq1 with ⟨m, hm⟩
    rcases eq2 with ⟨p, hp⟩
    have hq : -(1 + 4 * m) ^ 2 - 4 * p * φ 1 0 = 1 := by
      have : φ 1 1 = -(1 + 4 * m) := by linarith
      rw [show φ 0 0 = 1 + 4 * m by linarith, show φ 0 1 = 4 * p by linarith, this] at hdet'
      linarith
    have hlin : 4 * (-2 * m - 4 * m ^ 2 - p * φ 1 0) = 2 := by linarith
    omega
  · -- ψ = -1
    exact absurd_of_psi_eq_neg_one hord (by norm_num) eq3
  · -- ψ = φ
    rw [hψ] at eq1 eq2
    rw [← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    rcases eq1 with ⟨m, hm⟩
    rcases eq2 with ⟨n, hn⟩
    have h10 : φ 1 0 = 1 + 4 * m - φ 0 0 := by linarith
    have h11 : φ 1 1 = -φ 0 0 := by linarith
    have h01 : φ 0 1 = 1 + 4 * n + φ 0 0 := by linarith
    rw [h10, h11, h01] at hdet'
    have hq : 4 * φ 0 0 * (n - m) - 16 * m * n - 4 * (m + n) - 2 = 0 := by linarith
    have hlin : 4 * (φ 0 0 * (n - m) - 4 * m * n - (m + n)) = 2 := by linarith
    omega
  · -- ψ = -φ
    exact absurd_of_psi_eq_neg_phi hord (by norm_num) eq1 eq3

/-- **Theorem 1, Case 4 (`|\varphi| = 6`)**: no pair `(\varphi, \psi)` with `orderOf \varphi = 6`
satisfies `SatisfiesBraceMatrixEqs`. -/
theorem theorem1_order6_necessary {φ ψ : GL (Fin 2) ℤ}
    (h : SatisfiesBraceMatrixEqs φ ψ) (hord : orderOf φ = 6) :
    False := by
  rcases h with ⟨hcomm, eq1, eq2, eq3, _⟩
  obtain ⟨hdet, htr⟩ := (orderOf_eq_six_iff φ).mp hord
  have htr' : φ 0 0 + φ 1 1 = 1 := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : φ 0 0 * φ 1 1 - φ 0 1 * φ 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hψ_mem := mem_centralizer_of_comm hcomm
  rw [centralizer_eq_of_orderOf_eq_six hord] at hψ_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ_mem
  rcases hψ_mem with rfl | rfl | hψ | rfl | rfl | rfl
  · -- ψ = 1
    rw [one_zpow, mul_one, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    rcases eq1 with ⟨m, hm⟩
    rcases eq2 with ⟨p, hp⟩
    have h00 : φ 0 0 = 1 + 6 * m := by linarith
    have h01 : φ 0 1 = 6 * p := by linarith
    have h11 : φ 1 1 = -6 * m := by linarith
    rw [h00, h01, h11] at hdet'
    have hq : -36 * m ^ 2 - 6 * m - 6 * p * φ 1 0 = 1 := by linarith
    have hlin : 6 * (-6 * m ^ 2 - m - p * φ 1 0) = 1 := by linarith
    omega
  · -- ψ = -1
    exact absurd_of_psi_eq_neg_one hord (by norm_num) eq3
  · -- ψ = φ
    rw [hψ] at eq1 eq2
    rw [← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq2
    norm_num at eq1 eq2
    rcases eq1 with ⟨m, hm⟩
    rcases eq2 with ⟨n, hn⟩
    have h10 : φ 1 0 = 1 + 6 * m - φ 0 0 := by linarith
    have h11 : φ 1 1 = 1 - φ 0 0 := by linarith
    have h01 : φ 0 1 = 6 * n + φ 0 0 := by linarith
    rw [h10, h11, h01] at hdet'
    have hq : 6 * (n - m) * φ 0 0 - 6 * n - 36 * m * n = 1 := by linarith
    have hlin : 6 * ((n - m) * φ 0 0 - n - 6 * m * n) = 1 := by linarith
    omega
  · -- ψ = -φ
    exact absurd_of_psi_eq_neg_phi hord (by norm_num) eq1 eq3
  · -- ψ = φ⁻¹
    have hinv_val := val_inv_of_det_eq_one hdet
    have h00 : (φ⁻¹) 0 0 = φ 1 1 := by
      have := congrFun (congrFun hinv_val 0) 0; simpa using this
    have h10 : (φ⁻¹) 1 0 = -φ 1 0 := by
      have := congrFun (congrFun hinv_val 1) 0; simpa using this
    rw [inv_zpow, ← zpow_neg, ← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hord] at eq1 eq3
    rw [h00, h10] at eq3
    norm_num at eq1 eq3
    rcases eq1 with ⟨m, hm⟩
    rcases eq3 with ⟨k, hk⟩
    omega
  · -- ψ = -φ⁻¹
    have hinv_val := val_inv_of_det_eq_one hdet
    have h00 : (-φ⁻¹) 0 0 = -φ 1 1 := by
      rw [Units.val_neg, Matrix.neg_apply]
      have := congrFun (congrFun hinv_val 0) 0; simpa using this
    have h10 : (-φ⁻¹) 1 0 = φ 1 0 := by
      rw [Units.val_neg, Matrix.neg_apply]
      have := congrFun (congrFun hinv_val 1) 0
      simpa using congrArg Neg.neg this
    rw [h00, h10] at eq3
    have hneg_inv : -φ⁻¹ = φ⁻¹ * (-1 : GL (Fin 2) ℤ) := by simp [mul_neg]
    have hcomm_inv : Commute (φ⁻¹) (-1 : GL (Fin 2) ℤ) := Commute.neg_one_right (φ⁻¹)
    rw [hneg_inv, hcomm_inv.mul_zpow, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add] at eq1 eq3
    have hφ1 : φ = 1 := by
      have h1' : φ ^ (φ 0 0 - 1 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0) = 1 := eq1
      have h3' : φ ^ (φ 0 0 - 2 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0) = 1 := by
        have hexp : -φ 1 1 - 1 + -φ 1 0 = φ 0 0 - 2 + -φ 1 0 := by linarith
        rwa [hexp] at eq3
      calc φ = (φ ^ (φ 0 0 - 1 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0)) *
              (φ ^ (φ 0 0 - 2 + -φ 1 0) * (-1 : GL (Fin 2) ℤ) ^ (φ 1 0))⁻¹ := by
            rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
            calc φ = φ ^ (φ 0 0 - 1 + -φ 1 0 + -(φ 0 0 - 2 + -φ 1 0)) *
                    (-1 : GL (Fin 2) ℤ) ^ (φ 1 0 + -(φ 1 0)) := by
                  have ha : φ 0 0 - 1 + -φ 1 0 + -(φ 0 0 - 2 + -φ 1 0) = 1 := by ring
                  have hb : φ 1 0 + -(φ 1 0) = 0 := by ring
                  rw [ha, hb, zpow_one, zpow_zero, mul_one]
              _ = φ ^ (φ 0 0 - 1 + -φ 1 0) * ((-1 : GL (Fin 2) ℤ) ^ (φ 1 0) *
                    (-1 : GL (Fin 2) ℤ) ^ (-(φ 1 0))) *
                    φ ^ (-(φ 0 0 - 2 + -φ 1 0)) := by
                  rw [zpow_add, zpow_add]; group
              _ = _ := by simp only [mul_assoc]
        _ = 1 := by rw [h1', h3', inv_one, mul_one]
    rw [hφ1, orderOf_one] at hord
    omega

end Theorem1FiniteOrder

section SufficiencyFiniteOrder

private lemma conj_swapMatGL_involutive (g : GL (Fin 2) ℤ) :
    swapMatGL * (swapMatGL * g * swapMatGL) * swapMatGL = g := by
  calc swapMatGL * (swapMatGL * g * swapMatGL) * swapMatGL
      = (swapMatGL * swapMatGL) * g * (swapMatGL * swapMatGL) := by simp only [mul_assoc]
    _ = g := by rw [swapMatGL_mul_self, one_mul, mul_one]

private lemma satisf_of_swap_conj {φ ψ : GL (Fin 2) ℤ}
    (h : SatisfiesBraceMatrixEqs (swapMatGL * ψ * swapMatGL) (swapMatGL * φ * swapMatGL)) :
    SatisfiesBraceMatrixEqs φ ψ := by
  have h' := h.swap_conj
  rwa [conj_swapMatGL_involutive, conj_swapMatGL_involutive] at h'

private lemma table1_case1_4_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case1_4 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨hdet, _, ⟨u, hu⟩, htr, rfl⟩
  have hord : orderOf φ = 3 := (orderOf_eq_three_iff φ).mpr ⟨hdet, htr⟩
  rw [isCongruentMod_iff_entries] at hu
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hu
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [one_zpow, mul_one]; exact zpow_eq_one_of_dvd hord hu.1
  · rw [one_zpow, mul_one]; exact zpow_eq_one_of_dvd hord hu.2.1
  · simp
  · simp

private lemma table1_case1_5_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case1_5 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨hdet, _, hmod, htr, hψ⟩
  have hord : orderOf φ = 3 := (orderOf_eq_three_iff φ).mpr ⟨hdet, htr⟩
  have htr' : φ 0 0 + φ 1 1 = -1 := by simpa [Matrix.trace_fin_two] using htr
  have hdvd : (3 : ℤ) ∣ φ 0 0 + φ 1 0 - 1 ∧ (3 : ℤ) ∣ φ 0 1 + φ 1 1 - 1 := by
    rcases hmod with hm | hm | hm
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a + c, by omega⟩, ⟨b + d + 1, by omega⟩⟩
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a + c + 1, by omega⟩, ⟨b + d, by omega⟩⟩
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a + c, by omega⟩, ⟨b + d, by omega⟩⟩
  rw [hψ]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.1 using 1; ring)
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.2 using 1; ring)
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.1 using 1; ring)
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.2 using 1; ring)

private lemma table1_case1_6_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case1_6 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨hdet, _, hmod, htr, rfl⟩
  have hord : orderOf φ = 3 := (orderOf_eq_three_iff φ).mpr ⟨hdet, htr⟩
  have htr' : φ 0 0 + φ 1 1 = -1 := by simpa [Matrix.trace_fin_two] using htr
  have hinv_val := val_inv_of_det_eq_one hdet
  have h00 : (φ⁻¹) 0 0 = φ 1 1 := by
    have := congrFun (congrFun hinv_val 0) 0; simpa using this
  have h01 : (φ⁻¹) 0 1 = -φ 0 1 := by
    have := congrFun (congrFun hinv_val 0) 1; simpa using this
  have h10 : (φ⁻¹) 1 0 = -φ 1 0 := by
    have := congrFun (congrFun hinv_val 1) 0; simpa using this
  have h11 : (φ⁻¹) 1 1 = φ 0 0 := by
    have := congrFun (congrFun hinv_val 1) 1; simpa using this
  have hdvd : (3 : ℤ) ∣ φ 0 0 - φ 1 0 - 1 ∧ (3 : ℤ) ∣ φ 0 1 - φ 1 1 + 1 := by
    rcases hmod with hm | hm | hm
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a - c - 1, by omega⟩, ⟨b - d, by omega⟩⟩
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a - c, by omega⟩, ⟨b - d + 1, by omega⟩⟩
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a - c, by omega⟩, ⟨b - d, by omega⟩⟩
  refine ⟨by group, ?_, ?_, ?_, ?_⟩
  · rw [inv_zpow, ← zpow_neg, ← zpow_add]
    exact zpow_eq_one_of_dvd hord (by convert hdvd.1 using 1; ring)
  · rw [inv_zpow, ← zpow_neg, ← zpow_add]
    exact zpow_eq_one_of_dvd hord (by convert hdvd.2 using 1; ring)
  · rw [h00, h10, inv_zpow, ← zpow_neg, ← zpow_add]
    exact zpow_eq_one_of_dvd hord (by
      rcases hdvd.1 with ⟨c, hc⟩; refine ⟨-c - 1, ?_⟩; push_cast; linarith)
  · rw [h01, h11, inv_zpow, ← zpow_neg, ← zpow_add]
    exact zpow_eq_one_of_dvd hord (by
      rcases hdvd.2 with ⟨c, hc⟩; refine ⟨-c + 1, ?_⟩; push_cast; linarith)

private lemma table1_case3_1_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case3_1 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨hdet, _, ⟨u, hu⟩, htr, rfl⟩
  have hord : orderOf φ = 2 := (orderOf_eq_two_iff φ).mpr (Or.inr ⟨hdet, htr⟩)
  rw [isCongruentMod_iff_entries] at hu
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hu
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [one_zpow, mul_one]; exact zpow_eq_one_of_dvd hord hu.1
  · rw [one_zpow, mul_one]; exact zpow_eq_one_of_dvd hord hu.2.1
  · simp
  · simp

private lemma table1_case3_2_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case3_2 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨hdet, _, hu, htr, rfl⟩
  have hord : orderOf φ = 2 := (orderOf_eq_two_iff φ).mpr (Or.inr ⟨hdet, htr⟩)
  rw [isCongruentMod_iff_entries] at hu
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hu
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [zpow_eq_one_of_dvd hord hu.1, (neg_one_zpow_eq_one_iff _).mpr hu.2.2.1, mul_one]
  · rw [zpow_eq_one_of_dvd hord hu.2.1, (neg_one_zpow_eq_one_iff _).mpr hu.2.2.2, mul_one]
  · have hm1 : (-1 : GL (Fin 2) ℤ) 0 0 = -1 := rfl
    have hm1' : (-1 : GL (Fin 2) ℤ) 1 0 = 0 := rfl
    rw [hm1, hm1', zpow_zero, mul_one]
    exact zpow_eq_one_of_dvd hord ⟨-1, by norm_num⟩
  · have hm1 : (-1 : GL (Fin 2) ℤ) 0 1 = 0 := rfl
    have hm1' : (-1 : GL (Fin 2) ℤ) 1 1 = -1 := rfl
    rw [hm1, hm1', zpow_zero, one_mul]
    exact (neg_one_zpow_eq_one_iff _).mpr ⟨-1, by norm_num⟩

private lemma table1_case4_1_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case4_1 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨hdet, _, hmod, htr, hψ⟩
  have hord : orderOf φ = 2 := (orderOf_eq_two_iff φ).mpr (Or.inr ⟨hdet, htr⟩)
  have hdvd : (2 : ℤ) ∣ φ 0 0 + φ 1 0 - 1 ∧ (2 : ℤ) ∣ φ 0 1 + φ 1 1 - 1 := by
    rcases hmod with hm | hm
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a + c, by omega⟩, ⟨b + d, by omega⟩⟩
    · rw [isCongruentMod_iff_entries] at hm
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hm
      rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a + c, by omega⟩, ⟨b + d, by omega⟩⟩
  rw [hψ]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.1 using 1; ring)
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.2 using 1; ring)
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.1 using 1; ring)
  · rw [← zpow_add]; exact zpow_eq_one_of_dvd hord (by convert hdvd.2 using 1; ring)

private lemma table1_case4_2_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case4_2 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨hdet, _, hu, htr, rfl⟩
  have hord : orderOf φ = 2 := (orderOf_eq_two_iff φ).mpr (Or.inr ⟨hdet, htr⟩)
  rw [isCongruentMod_iff_entries] at hu
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hu
  have h00 : (-φ) 0 0 = -φ 0 0 := rfl
  have h01 : (-φ) 0 1 = -φ 0 1 := rfl
  have h10 : (-φ) 1 0 = -φ 1 0 := rfl
  have h11 : (-φ) 1 1 = -φ 1 1 := rfl
  refine ⟨by simp [mul_neg, neg_mul], ?_, ?_, ?_, ?_⟩
  · rw [neg_one_zpow_mul_zpow, zpow_eq_one_of_dvd hord (dvd_add hu.1 hu.2.2.1),
      (neg_one_zpow_eq_one_iff _).mpr hu.2.2.1, mul_one]
  · rw [neg_one_zpow_mul_zpow, zpow_eq_one_of_dvd hord (dvd_add hu.2.1 hu.2.2.2),
      (neg_one_zpow_eq_one_iff _).mpr hu.2.2.2, mul_one]
  · rw [neg_one_zpow_mul_zpow, h00, h10]
    have hd1 : (2 : ℤ) ∣ -φ 0 0 - 1 + -φ 1 0 := by
      rcases hu.1 with ⟨a, ha⟩; rcases hu.2.2.1 with ⟨c, hc⟩; exact ⟨-a - c - 1, by omega⟩
    have hd2 : (2 : ℤ) ∣ -φ 1 0 := dvd_neg.mpr hu.2.2.1
    rw [zpow_eq_one_of_dvd hord hd1, (neg_one_zpow_eq_one_iff _).mpr hd2, mul_one]
  · rw [neg_one_zpow_mul_zpow, h01, h11]
    have hd1 : (2 : ℤ) ∣ -φ 0 1 + (-φ 1 1 - 1) := by
      rcases hu.2.1 with ⟨b, hb⟩; rcases hu.2.2.2 with ⟨d, hd⟩; exact ⟨-b - d - 1, by omega⟩
    have hd2 : (2 : ℤ) ∣ -φ 1 1 - 1 := by
      rcases hu.2.2.2 with ⟨d, hd⟩; exact ⟨-d - 1, by omega⟩
    rw [zpow_eq_one_of_dvd hord hd1, (neg_one_zpow_eq_one_iff _).mpr hd2, mul_one]

private lemma isCongruentMod_swap_conj {k : ℤ} {ψ : GL (Fin 2) ℤ} {a b c d : ℤ}
    (hu : IsCongruentMod k ψ.val !![a, b; c, d]) :
    IsCongruentMod k (swapMatGL * ψ * swapMatGL).val !![d, c; b, a] := by
  rw [isCongruentMod_iff_entries] at hu ⊢
  rw [conj_swapMatGL_val]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hu ⊢
  exact ⟨hu.2.2.2, hu.2.2.1, hu.2.1, hu.1⟩

private lemma table1_case1_3_swap_conj {φ ψ : GL (Fin 2) ℤ} (h : Table1Case1_3 φ ψ) :
    Table1Case1_4 (swapMatGL * ψ * swapMatGL) (swapMatGL * φ * swapMatGL) := by
  rcases h with ⟨_, hd2, rfl, ⟨u, hu⟩, htr⟩
  refine ⟨by rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, val_swapMatGL,
      show (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 by decide, hd2]; ring,
    by simp, ⟨u, isCongruentMod_swap_conj hu⟩,
    by rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc,
      ← Units.val_mul, swapMatGL_mul_self, Units.val_one, one_mul, htr],
    by simp⟩

private lemma table1_case2_1_swap_conj {φ ψ : GL (Fin 2) ℤ} (h : Table1Case2_1 φ ψ) :
    Table1Case3_1 (swapMatGL * ψ * swapMatGL) (swapMatGL * φ * swapMatGL) := by
  rcases h with ⟨_, hd2, rfl, ⟨u, hu⟩, htr⟩
  refine ⟨by rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, val_swapMatGL,
      show (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 by decide, hd2]; ring,
    by simp, ⟨u, isCongruentMod_swap_conj hu⟩,
    by rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc,
      ← Units.val_mul, swapMatGL_mul_self, Units.val_one, one_mul, htr],
    by simp⟩

private lemma table1_case2_2_swap_conj {φ ψ : GL (Fin 2) ℤ} (h : Table1Case2_2 φ ψ) :
    Table1Case3_2 (swapMatGL * ψ * swapMatGL) (swapMatGL * φ * swapMatGL) := by
  rcases h with ⟨_, hd2, rfl, hu, htr⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨by rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, val_swapMatGL,
      show (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 by decide, hd2]; ring,
    by simp [Matrix.det_fin_two], h1 ▸ isCongruentMod_swap_conj (h1 ▸ hu),
    by rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc,
      ← Units.val_mul, swapMatGL_mul_self, Units.val_one, one_mul, htr],
    by simp [mul_neg, neg_mul]⟩

/-- Every finite-order family in Table 1 (`Table1Case1_1` and `Table1Case1_3` through
`Table1Case4_2`) satisfies `SatisfiesBraceMatrixEqs`. -/
theorem table1_finite_order_sufficient {φ ψ : GL (Fin 2) ℤ}
    (h : Table1Case1_1 φ ψ ∨ Table1Case1_3 φ ψ ∨ Table1Case1_4 φ ψ ∨
         Table1Case1_5 φ ψ ∨ Table1Case1_6 φ ψ ∨ Table1Case2_1 φ ψ ∨
         Table1Case2_2 φ ψ ∨ Table1Case3_1 φ ψ ∨ Table1Case3_2 φ ψ ∨
         Table1Case4_1 φ ψ ∨ Table1Case4_2 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with h11 | h13 | h14 | h15 | h16 | h21 | h22 | h31 | h32 | h41 | h42
  · rcases h11 with ⟨_, _, hφ, hψ⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl <;> simp
    · rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl <;> decide
    · rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl <;> decide
    · rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl <;> decide
    · rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl <;> decide
  · exact satisf_of_swap_conj (table1_case1_4_sufficient (table1_case1_3_swap_conj h13))
  · exact table1_case1_4_sufficient h14
  · exact table1_case1_5_sufficient h15
  · exact table1_case1_6_sufficient h16
  · exact satisf_of_swap_conj (table1_case3_1_sufficient (table1_case2_1_swap_conj h21))
  · exact satisf_of_swap_conj (table1_case3_2_sufficient (table1_case2_2_swap_conj h22))
  · exact table1_case3_1_sufficient h31
  · exact table1_case3_2_sufficient h32
  · exact table1_case4_1_sufficient h41
  · exact table1_case4_2_sufficient h42

end SufficiencyFiniteOrder

end Papers.arxiv_2408_06589
