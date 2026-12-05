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

public import Papers.arxiv_2408_06589.FiniteOrderCases

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of $\lambda$-Homomorphic Braces on $\mathbb{Z}^2$ (Theorem 1 and Theorem A)

This module completes the formalization of T. Nasybullov and I. Novikov,
"Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$" (`arXiv:2408.06589v1`):

- **Theorem 1**: Case 5 ($|\varphi| = \infty$, yielding Table 1 Case 1.2),
  sufficiency of Table 1 Case 1.2, and the full characterization `theorem1_iff` stating that
  $(\varphi, \psi) \in \mathrm{GL}_2(\mathbb{Z})^2$ satisfies `SatisfiesBraceMatrixEqs φ ψ` if and
  only if `SatisfiesTable1 φ ψ`.
- **Theorem A**: Construction `z2LambdaLeftBrace` of the $\lambda$-homomorphic left brace on
  $\mathbb{Z} \times \mathbb{Z}$ for any $(\varphi, \psi)$ in Table 1, and full classification
  `theoremA_classification` / `theoremA_iff` of all $\lambda$-homomorphic left braces with additive
  group $\mathbb{Z} \times \mathbb{Z}$.
- **Specialization & Non-Vacuity**: Derivation of both Bardakov--Neshchadim--Yadav (2022)
  families and explicit witnesses for all twelve Table 1 cases.

## Main declarations

- `Papers.arxiv_2408_06589.theorem1_infinite_order_necessary`: necessity of Table 1 Case 1.2 when
  `orderOf φ = 0`.
- `Papers.arxiv_2408_06589.table1_case1_2_sufficient`: sufficiency of Table 1 Case 1.2.
- `Papers.arxiv_2408_06589.theorem1_necessary`, `Papers.arxiv_2408_06589.theorem1_sufficient`,
  `Papers.arxiv_2408_06589.theorem1_iff`: full Theorem 1.
- `Papers.arxiv_2408_06589.z2LambdaLeftBrace`: $\lambda$-homomorphic left brace on `ℤ × ℤ`
  associated to any Table 1 pair `(φ, ψ)`.
- `Papers.arxiv_2408_06589.theoremA_classification`, `Papers.arxiv_2408_06589.theoremA_iff`:
  Theorem A.
- `Papers.arxiv_2408_06589.bardakov_neshchadim_yadav_family1`,
  `Papers.arxiv_2408_06589.bardakov_neshchadim_yadav_family2`: specialization to the two
  Bardakov--Neshchadim--Yadav families.
- `Papers.arxiv_2408_06589.witness_case1_1` .. `Papers.arxiv_2408_06589.witness_case4_2`:
  non-vacuity witnesses for all twelve Table 1 families.

## Source correspondence (`main.tex`, `arXiv:2408.06589v1`)

- Section 1 (`Theorem A`, `Table 1`): `z2LambdaLeftBrace`,
  `theoremA_classification`, `theoremA_iff`, `bardakov_neshchadim_yadav_family1`,
  `bardakov_neshchadim_yadav_family2`, `witness_case1_1` .. `witness_case4_2`.
- Section 3 (`\label{ttthhhtt}` Case 5, `Theorem A`): `theorem1_infinite_order_necessary`,
  `table1_case1_2_sufficient`, `theorem1_necessary`, `theorem1_sufficient`, `theorem1_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_06589

open Matrix.GeneralLinearGroup

section InfiniteOrderAndUnipotent

private lemma gcd_div_self_eq_one {a b : ℤ} (ha : a ≠ 0) :
    Int.gcd (a / (Int.gcd a b : ℤ)) (b / (Int.gcd a b : ℤ)) = 1 := by
  set d : ℕ := Int.gcd a b
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ ha (Int.gcd_eq_zero_iff.mp h).1
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have ha_eq : (d : ℤ) * (a / (d : ℤ)) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb_eq : (d : ℤ) * (b / (d : ℤ)) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hbez := Int.gcd_eq_gcd_ab a b
  set g : ℕ := Int.gcd (a / (d : ℤ)) (b / (d : ℤ))
  have hg_dvd_one : (g : ℤ) ∣ 1 := by
    rcases Int.gcd_dvd_left (a / (d : ℤ)) (b / (d : ℤ)) with ⟨ka, hka⟩
    rcases Int.gcd_dvd_right (a / (d : ℤ)) (b / (d : ℤ)) with ⟨kb, hkb⟩
    refine ⟨ka * Int.gcdA a b + kb * Int.gcdB a b, ?_⟩
    apply mul_left_cancel₀ hd_ne
    calc (d : ℤ) * 1 = (d : ℤ) := mul_one _
      _ = a * Int.gcdA a b + b * Int.gcdB a b := hbez
      _ = ((d : ℤ) * ((g : ℤ) * ka)) * Int.gcdA a b +
            ((d : ℤ) * ((g : ℤ) * kb)) * Int.gcdB a b := by rw [← hka, ha_eq, ← hkb, hb_eq]
      _ = (d : ℤ) * ((g : ℤ) * (ka * Int.gcdA a b + kb * Int.gcdB a b)) := by ring
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg_dvd_one)

private lemma coprime_dvd_of_dvd_mul {p q x : ℤ} (hgcd : Int.gcd p q = 1) (hdvd : p ∣ q * x) :
    p ∣ x := by
  have hbez := Int.gcd_eq_gcd_ab p q
  rw [hgcd, Nat.cast_one] at hbez
  rcases hdvd with ⟨k, hk⟩
  refine ⟨x * Int.gcdA p q + k * Int.gcdB p q, ?_⟩
  calc x = x * (1 : ℤ) := (mul_one x).symm
    _ = x * (p * Int.gcdA p q + q * Int.gcdB p q) := by rw [← hbez]
    _ = p * (x * Int.gcdA p q) + (q * x) * Int.gcdB p q := by ring
    _ = p * (x * Int.gcdA p q) + (p * k) * Int.gcdB p q := by rw [hk]
    _ = p * (x * Int.gcdA p q + k * Int.gcdB p q) := by ring

private lemma unipotentParamMat_det (p q : ℤ) :
    (!![1 + p * q, q ^ 2; -p ^ 2, 1 - p * q] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  simp [Matrix.det_fin_two]; ring

private lemma unipotentParamMat_sub_one_sq (p q : ℤ) :
    ((!![1 + p * q, q ^ 2; -p ^ 2, 1 - p * q] : Matrix (Fin 2) (Fin 2) ℤ) - 1) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private def unipotentParamGL (p q : ℤ) : GL (Fin 2) ℤ :=
  mkOfDetEqOne !![1 + p * q, q ^ 2; -p ^ 2, 1 - p * q] (unipotentParamMat_det p q)

private lemma unipotentParamGL_zpow_val (p q k : ℤ) :
    ((unipotentParamGL p q) ^ k).val =
      !![1 + k * p * q, k * q ^ 2; -k * p ^ 2, 1 - k * p * q] := by
  have hsq : ((unipotentParamGL p q).val - 1) ^ 2 = 0 := unipotentParamMat_sub_one_sq p q
  rw [zpow_eq_one_add_zsmul_of_sub_one_sq_eq_zero hsq k]
  apply mat2_ext <;>
    simp [unipotentParamGL, val_mkOfDetEqOne, -zsmul_eq_mul] <;> ring

private lemma unipotent_entries_factor {M : GL (Fin 2) ℤ} {p q : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hgcd : Int.gcd p q = 1)
    (heq1 : p * (M 0 0 - 1) + q * M 1 0 = 0)
    (heq2 : p * M 0 1 + q * (M 1 1 - 1) = 0)
    (hnot_ord2 : orderOf M ≠ 2) :
    ∃ s : ℤ, M = (unipotentParamGL p q) ^ s := by
  have hdet_cases := det_val_eq_one_or_neg_one M
  have hdet_expr : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.val.det := by
    simp [Matrix.det_fin_two]
  have hdet_rel : (p * q) * M.val.det = (p * q) * (M 0 0 + M 1 1 - 1) := by
    calc (p * q) * M.val.det
        = (p * q) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by rw [hdet_expr]
      _ = p * q * M 0 0 * M 1 1 - (p * M 0 1) * (q * M 1 0) := by ring
      _ = p * q * M 0 0 * M 1 1 - (-q * (M 1 1 - 1)) * (-p * (M 0 0 - 1)) := by
          rw [show p * M 0 1 = -q * (M 1 1 - 1) by linarith,
              show q * M 1 0 = -p * (M 0 0 - 1) by linarith]
      _ = (p * q) * (M 0 0 + M 1 1 - 1) := by ring
  have hpq_ne : p * q ≠ 0 := mul_ne_zero hp hq
  have hdet_eq : M.val.det = M 0 0 + M 1 1 - 1 := mul_left_cancel₀ hpq_ne hdet_rel
  have hdet1 : M.val.det = 1 := by
    rcases hdet_cases with h1 | hm1
    · exact h1
    · exfalso
      have htr0 : M.val.trace = 0 := by
        simp only [Matrix.trace_fin_two]; linarith
      exact hnot_ord2 ((orderOf_eq_two_iff M).mpr (Or.inr ⟨hm1, htr0⟩))
  have htr2 : M 0 0 + M 1 1 = 2 := by linarith
  have hp_dvd_10 : p ∣ M 1 0 :=
    coprime_dvd_of_dvd_mul hgcd ⟨-(M 0 0 - 1), by linarith⟩
  rcases hp_dvd_10 with ⟨r₁, hr₁⟩
  have h00_eq : M 0 0 - 1 = -q * r₁ := by
    apply mul_left_cancel₀ hp
    calc p * (M 0 0 - 1) = -q * M 1 0 := by linarith
      _ = -q * (p * r₁) := by rw [hr₁]
      _ = p * (-q * r₁) := by ring
  have hp_dvd_r1 : p ∣ r₁ := by
    have hdvd1 : p ∣ q * (-q * r₁) := ⟨M 0 1, by
      calc q * (-q * r₁) = q * (M 0 0 - 1) := by rw [h00_eq]
        _ = -q * (M 1 1 - 1) := by linear_combination q * htr2
        _ = p * M 0 1 := by linear_combination -heq2⟩
    have hdvd2 : p ∣ -q * r₁ := coprime_dvd_of_dvd_mul hgcd hdvd1
    have hdvd3 : p ∣ q * r₁ := by
      rcases hdvd2 with ⟨k, hk⟩; exact ⟨-k, by linarith⟩
    exact coprime_dvd_of_dvd_mul hgcd hdvd3
  rcases hp_dvd_r1 with ⟨t, ht⟩
  refine ⟨-t, ?_⟩
  ext i j
  rw [unipotentParamGL_zpow_val]
  have hM10 : M 1 0 = -(-t) * p ^ 2 := by rw [hr₁, ht]; ring
  have hM00 : M 0 0 = 1 + (-t) * p * q := by
    have : M 0 0 = 1 + (-q * r₁) := by linarith
    rw [this, ht]; ring
  have hM11 : M 1 1 = 1 - (-t) * p * q := by linarith
  have hM01 : M 0 1 = (-t) * q ^ 2 := by
    apply mul_left_cancel₀ hp
    calc p * M 0 1 = -q * (M 1 1 - 1) := by linarith
      _ = -q * ((1 - (-t) * p * q) - 1) := by rw [hM11]
      _ = p * ((-t) * q ^ 2) := by ring
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    assumption

/-- **Theorem 1, Case 5 (`|\varphi| = \infty`)**: if `(\varphi, \psi)` satisfies
`SatisfiesBraceMatrixEqs` and `orderOf \varphi = 0`, then `(\varphi, \psi)` satisfies Case 1.2
of Table 1. -/
theorem theorem1_infinite_order_necessary {φ ψ : GL (Fin 2) ℤ}
    (h : SatisfiesBraceMatrixEqs φ ψ) (hord : orderOf φ = 0) :
    SatisfiesTable1 φ ψ := by
  rcases h with ⟨hcomm, eq1, eq2, eq3, eq4⟩
  obtain ⟨θ, hθ_ord, hcent⟩ := exists_orderOf_eq_zero_centralizer_eq hord
  have hφ_mem : φ ∈ (Subgroup.centralizer ({φ} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) :=
    Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]
  have hψ_mem : ψ ∈ (Subgroup.centralizer ({φ} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) :=
    Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]; exact hcomm
  rw [hcent] at hφ_mem hψ_mem
  rcases hφ_mem with ⟨p₀, hp₀⟩
  rcases hψ_mem with ⟨q₀, hq₀⟩
  have hsign_form : ∀ (g : GL (Fin 2) ℤ) (k : ℤ),
      g = θ ^ k ∨ g = -(θ ^ k) →
      ∃ ε : GL (Fin 2) ℤ, (ε = 1 ∨ ε = -1) ∧ g = ε * θ ^ k := by
    intro g k hgk
    rcases hgk with rfl | rfl
    · exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨ε₁, hε₁, hφ_eq⟩ := hsign_form φ p₀ hp₀
  obtain ⟨ε₂, hε₂, hψ_eq⟩ := hsign_form ψ q₀ hq₀
  have hp₀_ne : p₀ ≠ 0 := by
    intro hp0
    rw [hp0, zpow_zero, mul_one] at hφ_eq
    rcases hε₁ with rfl | rfl
    · rw [hφ_eq, orderOf_one] at hord; omega
    · have h2 : orderOf φ = 2 := (orderOf_eq_two_iff φ).mpr (Or.inl hφ_eq)
      omega
  have hφ_inf := orderOf_eq_zero_iff'.mp hord
  by_cases hq₀_zero : q₀ = 0
  · -- Subcase q₀ = 0: ψ = 1 and φ = !![1, 0; m, 1], Case 1.2 with p = -1, q = 0
    rw [hq₀_zero, zpow_zero, mul_one] at hψ_eq
    have hψ01 : ψ 0 1 = 0 := by
      rcases hε₂ with rfl | rfl <;> rw [hψ_eq] <;> rfl
    have hψ10 : ψ 1 0 = 0 := by
      rcases hε₂ with rfl | rfl <;> rw [hψ_eq] <;> rfl
    rw [hψ10, zpow_zero, mul_one] at eq3
    have hψ00 : ψ 0 0 = 1 := by
      by_contra hne1
      rcases hε₂ with rfl | rfl
      · rw [hψ_eq] at hne1; exact hne1 rfl
      · rw [hψ_eq] at eq3
        have hm1 : (-1 : GL (Fin 2) ℤ) 0 0 = -1 := rfl
        rw [hm1] at eq3
        exact hφ_inf 2 (by omega) (by
          have : φ ^ (-2 : ℤ) = (φ ^ (2 : ℕ))⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg]; norm_num
          rw [show (-1 - 1 : ℤ) = -2 by norm_num, this, inv_eq_one] at eq3
          exact eq3)
    have hψ1 : ψ = 1 := by
      rcases hε₂ with rfl | rfl
      · exact hψ_eq
      · rw [hψ_eq] at hψ00; exact absurd hψ00 (by decide)
    rw [hψ1, one_zpow, mul_one] at eq1 eq2
    have hφ_zpow_zero : ∀ k : ℤ, φ ^ k = 1 → k = 0 := by
      intro k hk
      by_contra hk0
      have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      apply hφ_inf k.natAbs hk_pos
      rcases Int.natAbs_eq k with hpos | hneg
      · have : φ ^ (k.natAbs : ℤ) = φ ^ k := by rw [← hpos]
        rwa [zpow_natCast, hk] at this
      · have : φ ^ (k.natAbs : ℤ) = (φ ^ k)⁻¹ := by
          rw [← zpow_neg]; congr 1; omega
        rw [zpow_natCast, hk, inv_one] at this
        exact this
    have hφ00 : φ 0 0 = 1 := by have := hφ_zpow_zero _ eq1; omega
    have hφ01 : φ 0 1 = 0 := hφ_zpow_zero _ eq2
    have hφ11 : φ 1 1 = 1 := by
      have hdet_expr : φ 0 0 * φ 1 1 - φ 0 1 * φ 1 0 = φ.val.det := by
        simp [Matrix.det_fin_two]
      rw [hφ00, hφ01] at hdet_expr
      rcases det_val_eq_one_or_neg_one φ with hd1 | hdm1
      · linarith
      · exfalso
        have htr0 : φ.val.trace = 0 := by
          simp only [Matrix.trace_fin_two]; linarith
        have h2 := (orderOf_eq_two_iff φ).mpr (Or.inr ⟨hdm1, htr0⟩)
        omega
    refine Or.inr <| Or.inl ⟨?_, by simp [hψ1], -1, 0, φ 1 0, by simp, ?_, ?_⟩
    · simp only [Matrix.det_fin_two, hφ00, hφ01, hφ11]; ring
    · apply mat2_ext <;> dsimp <;> simp [hφ00, hφ01, hφ11]
    · rw [hψ1]
      apply mat2_ext <;> simp
  · -- Subcase q₀ ≠ 0: factor out d = gcd(p₀, q₀)
    set d : ℕ := Int.gcd p₀ q₀
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hp₀_ne (Int.gcd_eq_zero_iff.mp hd0).1
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    set θ₁ : GL (Fin 2) ℤ := θ ^ (d : ℤ)
    set p : ℤ := p₀ / (d : ℤ)
    set q : ℤ := q₀ / (d : ℤ)
    have hp₀_eq : p₀ = (d : ℤ) * p := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p₀ q₀)).symm
    have hq₀_eq : q₀ = (d : ℤ) * q := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p₀ q₀)).symm
    have hp_ne : p ≠ 0 := fun hp0 ↦ hp₀_ne (by rw [hp₀_eq, hp0, mul_zero])
    have hq_ne : q ≠ 0 := fun hq0 ↦ hq₀_zero (by rw [hq₀_eq, hq0, mul_zero])
    have hgcd_pq : Int.gcd p q = 1 := gcd_div_self_eq_one hp₀_ne
    have hθ₁_ord : orderOf θ₁ = 0 := by
      rw [orderOf_eq_zero_iff']
      intro n hn hpow
      apply (orderOf_eq_zero_iff'.mp hθ_ord) (d * n) (Nat.mul_pos hd_pos hn)
      calc θ ^ (d * n) = (θ ^ (d : ℤ)) ^ (n : ℤ) := by
              rw [← zpow_natCast, ← zpow_mul]; push_cast; rfl
        _ = 1 := by rw [zpow_natCast, hpow]
    have hφ_eq' : φ = ε₁ * θ₁ ^ p := by
      rw [hφ_eq, hp₀_eq, zpow_mul]
    have hψ_eq' : ψ = ε₂ * θ₁ ^ q := by
      rw [hψ_eq, hq₀_eq, zpow_mul]
    have hlin_rel : ∀ a b : ℤ, φ ^ a * ψ ^ b = 1 → p * a + q * b = 0 := by
      intro a b hab
      have hcomm1 : Commute ε₁ (θ₁ ^ p) := by
        rcases hε₁ with rfl | rfl <;> [exact Commute.one_left _; exact Commute.neg_one_left _]
      have hcomm2 : Commute ε₂ (θ₁ ^ q) := by
        rcases hε₂ with rfl | rfl <;> [exact Commute.one_left _; exact Commute.neg_one_left _]
      rw [hφ_eq', hψ_eq', hcomm1.mul_zpow, hcomm2.mul_zpow, ← zpow_mul, ← zpow_mul] at hab
      have hsq : θ₁ ^ (2 * (p * a + q * b)) = 1 := by
        have hε₁_sq : (ε₁ ^ a) ^ (2 : ℤ) = 1 := by
          rcases hε₁ with rfl | rfl
          · simp
          · rw [← zpow_mul, mul_comm, zpow_mul]
            have : (-1 : GL (Fin 2) ℤ) ^ (2 : ℤ) = 1 := by decide
            rw [this, one_zpow]
        have hε₂_sq : (ε₂ ^ b) ^ (2 : ℤ) = 1 := by
          rcases hε₂ with rfl | rfl
          · simp
          · rw [← zpow_mul, mul_comm, zpow_mul]
            have : (-1 : GL (Fin 2) ℤ) ^ (2 : ℤ) = 1 := by decide
            rw [this, one_zpow]
        have hcomm_ε : Commute (ε₁ ^ a) (ε₂ ^ b) := by
          rcases hε₁ with rfl | rfl
          · simp
          · exact (Commute.neg_one_left (ε₂ ^ b)).zpow_left a
        have hcomm_θε : Commute (θ₁ ^ (p * a)) (ε₂ ^ b) := by
          rcases hε₂ with rfl | rfl
          · simp
          · exact (Commute.neg_one_right (θ₁ ^ (p * a))).zpow_right b
        have hrearr : (ε₁ ^ a * θ₁ ^ (p * a)) * (ε₂ ^ b * θ₁ ^ (q * b)) =
            (ε₁ ^ a * ε₂ ^ b) * θ₁ ^ (p * a + q * b) := by
          calc (ε₁ ^ a * θ₁ ^ (p * a)) * (ε₂ ^ b * θ₁ ^ (q * b))
              = ε₁ ^ a * (θ₁ ^ (p * a) * ε₂ ^ b) * θ₁ ^ (q * b) := by group
            _ = ε₁ ^ a * (ε₂ ^ b * θ₁ ^ (p * a)) * θ₁ ^ (q * b) := by rw [hcomm_θε.eq]
            _ = (ε₁ ^ a * ε₂ ^ b) * (θ₁ ^ (p * a) * θ₁ ^ (q * b)) := by group
            _ = (ε₁ ^ a * ε₂ ^ b) * θ₁ ^ (p * a + q * b) := by rw [← zpow_add]
        have hθ_pa : θ ^ ((d : ℤ) * (p * a)) = θ₁ ^ (p * a) := zpow_mul θ (d : ℤ) (p * a)
        have hθ_qb : (θ₁ ^ q) ^ b = θ₁ ^ (q * b) := (zpow_mul θ₁ q b).symm
        rw [hθ_pa, hθ_qb, hrearr] at hab
        have hcomm_all : Commute (ε₁ ^ a * ε₂ ^ b) (θ₁ ^ (p * a + q * b)) := by
          rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
        calc θ₁ ^ (2 * (p * a + q * b))
            = (θ₁ ^ (p * a + q * b)) ^ (2 : ℤ) := by rw [mul_comm, zpow_mul]
          _ = ((ε₁ ^ a * ε₂ ^ b) ^ (2 : ℤ)) * (θ₁ ^ (p * a + q * b)) ^ (2 : ℤ) := by
              rw [hcomm_ε.mul_zpow, hε₁_sq, hε₂_sq, mul_one, one_mul]
          _ = ((ε₁ ^ a * ε₂ ^ b) * θ₁ ^ (p * a + q * b)) ^ (2 : ℤ) :=
              (hcomm_all.mul_zpow (2 : ℤ)).symm
          _ = 1 := by rw [hab, one_zpow]
      have pow_natAbs_eq_one : ∀ {g : GL (Fin 2) ℤ} {k : ℤ}, g ^ k = 1 → g ^ k.natAbs = 1 := by
        intro g k hk
        rcases Int.natAbs_eq k with hpos | hneg
        · have : g ^ (k.natAbs : ℤ) = g ^ k := by rw [← hpos]
          rwa [zpow_natCast, hk] at this
        · have : g ^ (k.natAbs : ℤ) = (g ^ k)⁻¹ := by
            rw [← zpow_neg]; congr 1; omega
          rwa [zpow_natCast, hk, inv_one] at this
      by_contra hne0
      have hk_pos : 0 < (2 * (p * a + q * b)).natAbs := Int.natAbs_pos.mpr (by omega)
      exact (orderOf_eq_zero_iff'.mp hθ₁_ord) (2 * (p * a + q * b)).natAbs hk_pos
        (pow_natAbs_eq_one hsq)
    have hl1 := hlin_rel _ _ eq1
    have hl2 := hlin_rel _ _ eq2
    have hl3 := hlin_rel _ _ eq3
    have hl4 := hlin_rel _ _ eq4
    have hψ_not_ord2 : orderOf ψ ≠ 2 := by
      intro hψ2
      have hψ_sq : ψ ^ (2 : ℤ) = 1 := by
        rw [← orderOf_dvd_iff_zpow_eq_one, hψ2]; norm_num
      have hcomm2 : Commute ε₂ (θ₁ ^ q) := by
        rcases hε₂ with rfl | rfl <;> [exact Commute.one_left _; exact Commute.neg_one_left _]
      rw [hψ_eq', hcomm2.mul_zpow, ← zpow_mul] at hψ_sq
      have hε₂_sq : ε₂ ^ (2 : ℤ) = 1 := by
        rcases hε₂ with rfl | rfl <;> decide
      rw [hε₂_sq, one_mul, mul_comm] at hψ_sq
      apply (orderOf_eq_zero_iff'.mp hθ₁_ord) (2 * q).natAbs (Int.natAbs_pos.mpr (by omega))
      rcases Int.natAbs_eq (2 * q) with hpos | hneg
      · have : θ₁ ^ ((2 * q).natAbs : ℤ) = θ₁ ^ (2 * q) := by rw [← hpos]
        rwa [zpow_natCast, hψ_sq] at this
      · have : θ₁ ^ ((2 * q).natAbs : ℤ) = (θ₁ ^ (2 * q))⁻¹ := by
          rw [← zpow_neg]; congr 1; omega
        rwa [zpow_natCast, hψ_sq, inv_one] at this
    obtain ⟨s, hs⟩ := unipotent_entries_factor hp_ne hq_ne hgcd_pq hl1 hl2 (by omega)
    obtain ⟨t, ht⟩ := unipotent_entries_factor hp_ne hq_ne hgcd_pq hl3 hl4 hψ_not_ord2
    have hsq_rel : (unipotentParamGL p q) ^ (2 * s * q) = (unipotentParamGL p q) ^ (2 * t * p) := by
      have hφ2 : (unipotentParamGL p q) ^ (2 * s) = θ₁ ^ (2 * p) := by
        have hcomm1 : Commute ε₁ (θ₁ ^ p) := by
          rcases hε₁ with rfl | rfl <;> [exact Commute.one_left _; exact Commute.neg_one_left _]
        have hε₁_sq : ε₁ ^ (2 : ℤ) = 1 := by rcases hε₁ with rfl | rfl <;> decide
        calc (unipotentParamGL p q) ^ (2 * s)
            = ((unipotentParamGL p q) ^ s) ^ (2 : ℤ) := by rw [mul_comm, zpow_mul]
          _ = φ ^ (2 : ℤ) := by rw [hs]
          _ = ε₁ ^ (2 : ℤ) * (θ₁ ^ p) ^ (2 : ℤ) := by rw [hφ_eq', hcomm1.mul_zpow]
          _ = θ₁ ^ (2 * p) := by rw [hε₁_sq, one_mul, ← zpow_mul, mul_comm]
      have hψ2 : (unipotentParamGL p q) ^ (2 * t) = θ₁ ^ (2 * q) := by
        have hcomm2 : Commute ε₂ (θ₁ ^ q) := by
          rcases hε₂ with rfl | rfl <;> [exact Commute.one_left _; exact Commute.neg_one_left _]
        have hε₂_sq : ε₂ ^ (2 : ℤ) = 1 := by rcases hε₂ with rfl | rfl <;> decide
        calc (unipotentParamGL p q) ^ (2 * t)
            = ((unipotentParamGL p q) ^ t) ^ (2 : ℤ) := by rw [mul_comm, zpow_mul]
          _ = ψ ^ (2 : ℤ) := by rw [ht]
          _ = ε₂ ^ (2 : ℤ) * (θ₁ ^ q) ^ (2 : ℤ) := by rw [hψ_eq', hcomm2.mul_zpow]
          _ = θ₁ ^ (2 * q) := by rw [hε₂_sq, one_mul, ← zpow_mul, mul_comm]
      calc (unipotentParamGL p q) ^ (2 * s * q)
          = ((unipotentParamGL p q) ^ (2 * s)) ^ q := zpow_mul _ (2 * s) q
        _ = (θ₁ ^ (2 * p)) ^ q := by rw [hφ2]
        _ = θ₁ ^ (2 * p * q) := (zpow_mul _ (2 * p) q).symm
        _ = θ₁ ^ (2 * q * p) := by ring_nf
        _ = (θ₁ ^ (2 * q)) ^ p := zpow_mul _ (2 * q) p
        _ = ((unipotentParamGL p q) ^ (2 * t)) ^ p := by rw [hψ2]
        _ = (unipotentParamGL p q) ^ (2 * t * p) := (zpow_mul _ (2 * t) p).symm
    have hst_eq : s * q = t * p := by
      have hval := congrArg Units.val hsq_rel
      rw [unipotentParamGL_zpow_val, unipotentParamGL_zpow_val] at hval
      have e10 : -(2 * s * q) * p ^ 2 = -(2 * t * p) * p ^ 2 := congrFun (congrFun hval 1) 0
      have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
      have h2st : (2 * s * q - 2 * t * p) * p ^ 2 = 0 := by linear_combination -e10
      have h2st0 : 2 * s * q - 2 * t * p = 0 := (mul_eq_zero.mp h2st).resolve_right hp2_ne
      linarith
    have hp_dvd_s : p ∣ s := coprime_dvd_of_dvd_mul hgcd_pq ⟨t, by linarith⟩
    rcases hp_dvd_s with ⟨m, hm⟩
    have ht_eq : t = m * q := by
      apply mul_left_cancel₀ hp_ne
      calc p * t = t * p := by ring
        _ = s * q := hst_eq.symm
        _ = (p * m) * q := by rw [hm]
        _ = p * (m * q) := by ring
    refine Or.inr <| Or.inl ⟨?_, ?_, p, q, m, hgcd_pq, ?_, ?_⟩
    · rw [hs, unipotentParamGL_zpow_val]; simp [Matrix.det_fin_two]; ring
    · rw [ht, unipotentParamGL_zpow_val]; simp [Matrix.det_fin_two]; ring
    · rw [hs, unipotentParamGL_zpow_val, hm]
      apply mat2_ext <;> dsimp <;> ring
    · rw [ht, unipotentParamGL_zpow_val, ht_eq]
      apply mat2_ext <;> dsimp <;> ring

/-- Sufficiency of Table 1 Case 1.2: every unipotent pair `(φ, ψ)` in `Table1Case1_2` satisfies
`SatisfiesBraceMatrixEqs φ ψ`. -/
theorem table1_case1_2_sufficient {φ ψ : GL (Fin 2) ℤ} (h : Table1Case1_2 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with ⟨_, _, p, q, m, _, hφ, hψ⟩
  have hφ_eq : φ = (unipotentParamGL p q) ^ (m * p) := by
    apply Units.ext; rw [hφ, unipotentParamGL_zpow_val]
    apply mat2_ext <;> dsimp <;> ring
  have hψ_eq : ψ = (unipotentParamGL p q) ^ (m * q) := by
    apply Units.ext; rw [hψ, unipotentParamGL_zpow_val]
    apply mat2_ext <;> dsimp <;> ring
  have hφ00 : φ 0 0 = 1 + m * p ^ 2 * q := by
    have := congrFun (congrFun hφ 0) 0; simpa using this
  have hφ01 : φ 0 1 = m * p * q ^ 2 := by
    have := congrFun (congrFun hφ 0) 1; simpa using this
  have hφ10 : φ 1 0 = -m * p ^ 3 := by
    have := congrFun (congrFun hφ 1) 0; simpa using this
  have hφ11 : φ 1 1 = 1 - m * p ^ 2 * q := by
    have := congrFun (congrFun hφ 1) 1; simpa using this
  have hψ00 : ψ 0 0 = 1 + m * p * q ^ 2 := by
    have := congrFun (congrFun hψ 0) 0; simpa using this
  have hψ01 : ψ 0 1 = m * q ^ 3 := by
    have := congrFun (congrFun hψ 0) 1; simpa using this
  have hψ10 : ψ 1 0 = -m * p ^ 2 * q := by
    have := congrFun (congrFun hψ 1) 0; simpa using this
  have hψ11 : ψ 1 1 = 1 - m * p * q ^ 2 := by
    have := congrFun (congrFun hψ 1) 1; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ_eq, hψ_eq, ← zpow_add, ← zpow_add, add_comm]
  · rw [hφ00, hφ10, hφ_eq, hψ_eq, ← zpow_mul, ← zpow_mul, ← zpow_add]
    have : m * p * (1 + m * p ^ 2 * q - 1) + m * q * (-m * p ^ 3) = 0 := by ring
    rw [this, zpow_zero]
  · rw [hφ01, hφ11, hφ_eq, hψ_eq, ← zpow_mul, ← zpow_mul, ← zpow_add]
    have : m * p * (m * p * q ^ 2) + m * q * (1 - m * p ^ 2 * q - 1) = 0 := by ring
    rw [this, zpow_zero]
  · rw [hψ00, hψ10, hφ_eq, hψ_eq, ← zpow_mul, ← zpow_mul, ← zpow_add]
    have : m * p * (1 + m * p * q ^ 2 - 1) + m * q * (-m * p ^ 2 * q) = 0 := by ring
    rw [this, zpow_zero]
  · rw [hψ01, hψ11, hφ_eq, hψ_eq, ← zpow_mul, ← zpow_mul, ← zpow_add]
    have : m * p * (m * q ^ 3) + m * q * (1 - m * p * q ^ 2 - 1) = 0 := by ring
    rw [this, zpow_zero]

end InfiniteOrderAndUnipotent

section Theorem1AndTheoremA

private lemma theorem1_necessary_of_left_ne_pm_one {φ ψ : GL (Fin 2) ℤ}
    (h : SatisfiesBraceMatrixEqs φ ψ) (hne1 : φ ≠ 1) (hnem1 : φ ≠ -1) :
    SatisfiesTable1 φ ψ := by
  have hmem := orderOf_mem_of_int φ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h0 | h1 | h2 | h3 | h4 | h6
  · exact theorem1_infinite_order_necessary h h0
  · exact absurd (orderOf_eq_one_iff.mp h1) hne1
  · exact theorem1_order2_necessary h h2 hnem1
  · exact theorem1_order3_necessary h h3
  · exact False.elim (theorem1_order4_necessary h h4)
  · exact False.elim (theorem1_order6_necessary h h6)

private lemma conj_swapMatGL_involutive (g : GL (Fin 2) ℤ) :
    swapMatGL * (swapMatGL * g * swapMatGL) * swapMatGL = g := by
  calc swapMatGL * (swapMatGL * g * swapMatGL) * swapMatGL
      = (swapMatGL * swapMatGL) * g * (swapMatGL * swapMatGL) := by simp only [mul_assoc]
    _ = g := by rw [swapMatGL_mul_self, one_mul, mul_one]

/-- **Theorem 1 (Necessity)**: if `φ, ψ : GL (Fin 2) ℤ` satisfy
`SatisfiesBraceMatrixEqs φ ψ`, then `(φ, ψ)` satisfies one of the twelve conditions in Table 1. -/
theorem theorem1_necessary {φ ψ : GL (Fin 2) ℤ} (h : SatisfiesBraceMatrixEqs φ ψ) :
    SatisfiesTable1 φ ψ := by
  by_cases hφ_pm : φ = 1 ∨ φ = -1
  · by_cases hψ_pm : ψ = 1 ∨ ψ = -1
    · rcases hφ_pm with rfl | rfl <;> rcases hψ_pm with rfl | rfl <;>
        exact Or.inl ⟨by simp [Matrix.det_fin_two], by simp [Matrix.det_fin_two],
          by tauto, by tauto⟩
    · push Not at hψ_pm
      have hψ_conj_ne1 : swapMatGL * ψ * swapMatGL ≠ 1 := fun h1 ↦
        hψ_pm.1 (by
          have h2 := congrArg (fun x ↦ swapMatGL * x * swapMatGL) h1
          rw [conj_swapMatGL_involutive, mul_one, swapMatGL_mul_self] at h2
          exact h2)
      have hψ_conj_nem1 : swapMatGL * ψ * swapMatGL ≠ -1 := fun hm1 ↦
        hψ_pm.2 (by
          have h2 := congrArg (fun x ↦ swapMatGL * x * swapMatGL) hm1
          rw [conj_swapMatGL_involutive, mul_neg, neg_mul, mul_one, swapMatGL_mul_self] at h2
          exact h2)
      have ht :=
        (theorem1_necessary_of_left_ne_pm_one h.swap_conj hψ_conj_ne1 hψ_conj_nem1).swap_conj
      rwa [conj_swapMatGL_involutive, conj_swapMatGL_involutive] at ht
  · push Not at hφ_pm
    exact theorem1_necessary_of_left_ne_pm_one h hφ_pm.1 hφ_pm.2

/-- **Theorem 1 (Sufficiency)**: if `(φ, ψ)` satisfies any of the twelve conditions in Table 1,
then `SatisfiesBraceMatrixEqs φ ψ`. -/
theorem theorem1_sufficient {φ ψ : GL (Fin 2) ℤ} (h : SatisfiesTable1 φ ψ) :
    SatisfiesBraceMatrixEqs φ ψ := by
  rcases h with h11 | h12 | h13 | h14 | h15 | h16 | h21 | h22 | h31 | h32 | h41 | h42
  · exact table1_finite_order_sufficient (Or.inl h11)
  · exact table1_case1_2_sufficient h12
  · exact table1_finite_order_sufficient (Or.inr <| Or.inl h13)
  · exact table1_finite_order_sufficient (Or.inr <| Or.inr <| Or.inl h14)
  · exact table1_finite_order_sufficient (Or.inr <| Or.inr <| Or.inr <| Or.inl h15)
  · exact table1_finite_order_sufficient (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h16)
  · exact table1_finite_order_sufficient
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h21)
  · exact table1_finite_order_sufficient
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h22)
  · exact table1_finite_order_sufficient
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h31)
  · exact table1_finite_order_sufficient
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h32)
  · exact table1_finite_order_sufficient
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl h41)
  · exact table1_finite_order_sufficient
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr h42)

/-- **Theorem 1**: `(φ, ψ)` satisfies `SatisfiesBraceMatrixEqs φ ψ` if and
only if `SatisfiesTable1 φ ψ`. -/
theorem theorem1_iff (φ ψ : GL (Fin 2) ℤ) :
    SatisfiesBraceMatrixEqs φ ψ ↔ SatisfiesTable1 φ ψ :=
  ⟨theorem1_necessary, theorem1_sufficient⟩

/-- The $\lambda$-homomorphic left brace on `ℤ × ℤ` associated to any pair `(φ, ψ)` in Table 1,
with componentwise addition and circle multiplication
`(a₁, a₂) ⊙ (b₁, b₂) = (a₁, a₂) + φ ^ a₁ * ψ ^ a₂ * (b₁, b₂)`. -/
@[instance_reducible]
def z2LambdaLeftBrace (φ ψ : GL (Fin 2) ℤ) (h : SatisfiesTable1 φ ψ) : LeftBrace (ℤ × ℤ) :=
  LeftBrace.ofLambdaHomOnGenerators addSubgroupClosure_basis_eq_top
    (fun x ↦ if x.1 = basisX then (addAutZ2MulEquivGL2.symm φ).toAdd
      else (addAutZ2MulEquivGL2.symm ψ).toAdd)
    (z2ActionHom φ ψ (theorem1_sufficient h).1)
    (fun x ↦ by
      rcases x with ⟨v, hv⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · change (z2ActionHom φ ψ (theorem1_sufficient h).1
          (Multiplicative.ofAdd basisX)).toAdd = (addAutZ2MulEquivGL2.symm φ).toAdd
        rw [z2ActionHom_apply]; simp
      · change (z2ActionHom φ ψ (theorem1_sufficient h).1
          (Multiplicative.ofAdd basisY)).toAdd = (addAutZ2MulEquivGL2.symm ψ).toAdd
        rw [z2ActionHom_apply]; simp)
    (fun x y ↦ by
      obtain ⟨lam, hlam_x, hlam_y, hgen⟩ :=
        (lemma6_generator_conditions_iff φ ψ).mpr (theorem1_sufficient h)
      have hlam_eq : lam = z2ActionHom φ ψ (theorem1_sufficient h).1 := by
        apply MonoidHom.ext; intro g
        obtain ⟨⟨a1, a2⟩, rfl⟩ : ∃ v : ℤ × ℤ, g = Multiplicative.ofAdd v :=
          ⟨g.toAdd, (ofAdd_toAdd g).symm⟩
        have ha' : (a1, a2) = a1 • basisX + a2 • basisY := by ext <;> simp
        conv_lhs => rw [ha']
        rw [ofAdd_add, map_mul, ofAdd_zsmul, map_zpow, ofAdd_zsmul, map_zpow,
          hlam_x, hlam_y, ← map_zpow, ← map_zpow, ← map_mul, z2ActionHom_apply]
      rcases x with ⟨u, hu⟩
      rcases y with ⟨v, hv⟩
      have hmem : Multiplicative.ofAdd (-u + (z2ActionHom φ ψ (theorem1_sufficient h).1
          (Multiplicative.ofAdd v)).toAdd u) ∈
          (z2ActionHom φ ψ (theorem1_sufficient h).1).ker := by
        rw [← hlam_eq]; exact hgen u hu v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · change Multiplicative.ofAdd (-u + (addAutZ2MulEquivGL2.symm φ).toAdd u) ∈
          (z2ActionHom φ ψ (theorem1_sufficient h).1).ker
        have hbx : (z2ActionHom φ ψ (theorem1_sufficient h).1
            (Multiplicative.ofAdd basisX)).toAdd = (addAutZ2MulEquivGL2.symm φ).toAdd := by
          rw [z2ActionHom_apply]; simp
        rwa [hbx] at hmem
      · change Multiplicative.ofAdd (-u + (addAutZ2MulEquivGL2.symm ψ).toAdd u) ∈
          (z2ActionHom φ ψ (theorem1_sufficient h).1).ker
        have hby : (z2ActionHom φ ψ (theorem1_sufficient h).1
            (Multiplicative.ofAdd basisY)).toAdd = (addAutZ2MulEquivGL2.symm ψ).toAdd := by
          rw [z2ActionHom_apply]; simp
        rwa [hby] at hmem)

/-- The additive group of `z2LambdaLeftBrace φ ψ h` is componentwise addition on `ℤ × ℤ`. -/
@[simp] theorem z2LambdaLeftBrace_toAddCommGroup (φ ψ : GL (Fin 2) ℤ) (h : SatisfiesTable1 φ ψ) :
    (z2LambdaLeftBrace φ ψ h).toAddCommGroup = Prod.instAddCommGroup := rfl

/-- Every `z2LambdaLeftBrace φ ψ h` is a $\lambda$-homomorphic brace. -/
theorem z2LambdaLeftBrace_isLambdaHomomorphic (φ ψ : GL (Fin 2) ℤ) (h : SatisfiesTable1 φ ψ) :
    @SkewLeftBrace.IsLambdaHomomorphic (ℤ × ℤ) (z2LambdaLeftBrace φ ψ h).toSkewLeftBrace := by
  rw [z2LambdaLeftBrace, LeftBrace.toSkewLeftBrace_ofLambdaHomOnGenerators]
  exact SkewLeftBrace.isLambdaHomomorphic_ofLambdaHomOnGenerators _ _ _ _ _

/-- Explicit circle multiplication formula on `z2LambdaLeftBrace φ ψ h`. -/
theorem z2LambdaLeftBrace_mul (φ ψ : GL (Fin 2) ℤ) (h : SatisfiesTable1 φ ψ) (a b : ℤ × ℤ) :
    @HMul.hMul (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ) (@instHMul (ℤ × ℤ) (z2LambdaLeftBrace φ ψ h).toMul) a b =
      a + actZ2 (φ ^ a.1 * ψ ^ a.2) b := rfl

private lemma leftBrace_ext {α : Type*} {B₁ B₂ : LeftBrace α}
    (hAdd : B₁.toAddCommGroup = B₂.toAddCommGroup)
    (hmul : ∀ a b : α,
      @HMul.hMul α α α (@instHMul α B₁.toMul) a b =
        @HMul.hMul α α α (@instHMul α B₂.toMul) a b) :
    B₁ = B₂ := by
  cases B₁ with
  | @mk add₁ grp₁ law₁ =>
    cases B₂ with
    | @mk add₂ grp₂ law₂ =>
      simp only at hAdd hmul
      subst hAdd
      have hgrp : grp₁ = grp₂ := Group.ext (funext₂ hmul)
      subst hgrp
      rfl

/-- **Theorem A (Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$)**:
if `B : LeftBrace (ℤ × ℤ)` is a $\lambda$-homomorphic brace whose additive group is componentwise
addition on `ℤ × ℤ`, then there exist `φ, ψ : GL (Fin 2) ℤ` satisfying `SatisfiesTable1 φ ψ`
such that circle multiplication in `B` is given by
`(a₁, a₂) ⊙ (b₁, b₂) = (a₁, a₂) + φ ^ a₁ * ψ ^ a₂ * (b₁, b₂)`. -/
theorem theoremA_classification (B : LeftBrace (ℤ × ℤ))
    (hLam : @SkewLeftBrace.IsLambdaHomomorphic (ℤ × ℤ) B.toSkewLeftBrace)
    (hAdd : B.toAddCommGroup = Prod.instAddCommGroup) :
    ∃ φ ψ : GL (Fin 2) ℤ,
      SatisfiesTable1 φ ψ ∧
      ∀ a b : ℤ × ℤ,
        @HMul.hMul (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ) (@instHMul (ℤ × ℤ) B.toMul) a b =
          a + actZ2 (φ ^ a.1 * ψ ^ a.2) b := by
  cases B with
  | @mk addB grpB lawB =>
    simp only at hAdd
    subst hAdd
    let B' : LeftBrace (ℤ × ℤ) :=
      @LeftBrace.mk (ℤ × ℤ) Prod.instAddCommGroup grpB lawB
    let S : SkewLeftBrace (ℤ × ℤ) := B'.toSkewLeftBrace
    have hLamS : @SkewLeftBrace.IsLambdaHomomorphic (ℤ × ℤ) S := hLam
    obtain ⟨⟨lamS, hlamS_gen, _⟩, hlamS_props⟩ :=
      @SkewLeftBrace.existsUnique_lambdaHom_of_isLambdaHomomorphic (ℤ × ℤ) S hLamS
        ({basisX, basisY} : Set (ℤ × ℤ)) addSubgroupClosure_basis_eq_top
    obtain ⟨hlamS_eq, hlamS_ker⟩ := hlamS_props lamS hlamS_gen
    let φ : GL (Fin 2) ℤ :=
      addAutZ2MulEquivGL2 (Multiplicative.ofAdd (@SkewLeftBrace.lambdaAddAut (ℤ × ℤ) S basisX))
    let ψ : GL (Fin 2) ℤ :=
      addAutZ2MulEquivGL2 (Multiplicative.ofAdd (@SkewLeftBrace.lambdaAddAut (ℤ × ℤ) S basisY))
    have hlam_x : lamS (Multiplicative.ofAdd basisX) = addAutZ2MulEquivGL2.symm φ := by
      have h1 : (lamS (Multiplicative.ofAdd basisX)).toAdd =
          @SkewLeftBrace.lambdaAddAut (ℤ × ℤ) S basisX :=
        hlamS_gen ⟨basisX, by simp⟩
      have h1' : lamS (Multiplicative.ofAdd basisX) =
          Multiplicative.ofAdd (@SkewLeftBrace.lambdaAddAut (ℤ × ℤ) S basisX) :=
        Multiplicative.toAdd.injective h1
      rw [h1']
      exact (addAutZ2MulEquivGL2.symm_apply_apply _).symm
    have hlam_y : lamS (Multiplicative.ofAdd basisY) = addAutZ2MulEquivGL2.symm ψ := by
      have h1 : (lamS (Multiplicative.ofAdd basisY)).toAdd =
          @SkewLeftBrace.lambdaAddAut (ℤ × ℤ) S basisY :=
        hlamS_gen ⟨basisY, by simp⟩
      have h1' : lamS (Multiplicative.ofAdd basisY) =
          Multiplicative.ofAdd (@SkewLeftBrace.lambdaAddAut (ℤ × ℤ) S basisY) :=
        Multiplicative.toAdd.injective h1
      rw [h1']
      exact (addAutZ2MulEquivGL2.symm_apply_apply _).symm
    have hmat_eqs : SatisfiesBraceMatrixEqs φ ψ := by
      rw [← lemma6_generator_conditions_iff]
      exact ⟨lamS, hlam_x, hlam_y, fun u hu v hv ↦ hlamS_ker ⟨u, hu⟩ ⟨v, hv⟩⟩
    refine ⟨φ, ψ, theorem1_necessary hmat_eqs, fun a b ↦ ?_⟩
    have hlam_eq_z2 : lamS = z2ActionHom φ ψ hmat_eqs.1 := by
      apply MonoidHom.ext
      intro g
      obtain ⟨⟨a1, a2⟩, rfl⟩ : ∃ v : ℤ × ℤ, g = Multiplicative.ofAdd v :=
        ⟨g.toAdd, (ofAdd_toAdd g).symm⟩
      have ha' : (a1, a2) = a1 • basisX + a2 • basisY := by
        ext <;> simp
      calc lamS (Multiplicative.ofAdd (a1, a2))
          = lamS (Multiplicative.ofAdd (a1 • basisX + a2 • basisY)) := by rw [ha']
        _ = (lamS (Multiplicative.ofAdd basisX)) ^ a1 *
              (lamS (Multiplicative.ofAdd basisY)) ^ a2 := by
            rw [ofAdd_add, map_mul, ofAdd_zsmul, map_zpow, ofAdd_zsmul, map_zpow]
        _ = (addAutZ2MulEquivGL2.symm φ) ^ a1 * (addAutZ2MulEquivGL2.symm ψ) ^ a2 := by
            rw [hlam_x, hlam_y]
        _ = addAutZ2MulEquivGL2.symm (φ ^ a1 * ψ ^ a2) := by
            rw [map_mul, map_zpow, map_zpow]
        _ = z2ActionHom φ ψ hmat_eqs.1 (Multiplicative.ofAdd (a1, a2)) := rfl
    have hmul_S : @HMul.hMul (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ) (@instHMul (ℤ × ℤ) grpB.toMul) a b =
        a + (@SkewLeftBrace.lambdaFun (ℤ × ℤ) S a b) := by
      change @HMul.hMul (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ) (@instHMul (ℤ × ℤ) S.toMul) a b = _
      rw [@SkewLeftBrace.lambdaFun_apply (ℤ × ℤ) S a b]
      exact (add_neg_cancel_left a _).symm
    rw [hmul_S]
    have hlam_a : @SkewLeftBrace.lambdaFun (ℤ × ℤ) S a b =
        (lamS (Multiplicative.ofAdd a)).toAdd b := by
      have h1 : (lamS (Multiplicative.ofAdd a)).toAdd =
          @SkewLeftBrace.lambdaAddAut (ℤ × ℤ) S a := by
        rw [hlamS_eq]; rfl
      exact DFunLike.congr_fun h1.symm b
    rw [hlam_a, hlam_eq_z2]
    rfl

/-- **Theorem A (Full biconditional)**: a group structure on `ℤ × ℤ` extends componentwise
addition to a $\lambda$-homomorphic left brace iff it arises from `z2LambdaLeftBrace φ ψ h` for
some `(φ, ψ)` satisfying `SatisfiesTable1 φ ψ`. -/
theorem theoremA_iff (B : LeftBrace (ℤ × ℤ)) (hAdd : B.toAddCommGroup = Prod.instAddCommGroup) :
    @SkewLeftBrace.IsLambdaHomomorphic (ℤ × ℤ) B.toSkewLeftBrace ↔
      ∃ (φ ψ : GL (Fin 2) ℤ) (h : SatisfiesTable1 φ ψ),
        ∀ a b : ℤ × ℤ,
          @HMul.hMul (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ) (@instHMul (ℤ × ℤ) B.toMul) a b =
            @HMul.hMul (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ)
              (@instHMul (ℤ × ℤ) (z2LambdaLeftBrace φ ψ h).toMul) a b := by
  constructor
  · intro hLam
    obtain ⟨φ, ψ, h, hmul⟩ := theoremA_classification B hLam hAdd
    exact ⟨φ, ψ, h, hmul⟩
  · rintro ⟨φ, ψ, h, hmul⟩
    have hB_eq : B = z2LambdaLeftBrace φ ψ h :=
      leftBrace_ext hAdd hmul
    rw [hB_eq]
    exact z2LambdaLeftBrace_isLambdaHomomorphic φ ψ h

end Theorem1AndTheoremA

section SpecializationsAndWitnesses

/-- **Bardakov--Neshchadim--Yadav (2022) Family 1**: for every `m : ℤ`,
`φ = ψ = !![1 + m, m; -m, 1 - m]` belongs to Table 1 Case 1.2 (`p = 1, q = 1`) and defines a
$\lambda$-homomorphic left brace on `ℤ × ℤ`. -/
theorem bardakov_neshchadim_yadav_family1 (m : ℤ) :
    let M : GL (Fin 2) ℤ := mkOfDetEqOne !![1 + m, m; -m, 1 - m]
      (by simp [Matrix.det_fin_two]; ring)
    Table1Case1_2 M M ∧
      @SkewLeftBrace.IsLambdaHomomorphic (ℤ × ℤ)
        (z2LambdaLeftBrace M M (Or.inr <| Or.inl ⟨
          by dsimp [M, val_mkOfDetEqOne]; simp [Matrix.det_fin_two]; ring,
          by dsimp [M, val_mkOfDetEqOne]; simp [Matrix.det_fin_two]; ring,
          1, 1, m, by decide,
          by apply mat2_ext <;> dsimp [M, val_mkOfDetEqOne] <;> ring,
          by apply mat2_ext <;> dsimp [M, val_mkOfDetEqOne] <;> ring⟩)).toSkewLeftBrace := by
  dsimp only
  refine ⟨⟨by simp [Matrix.det_fin_two]; ring, by simp [Matrix.det_fin_two]; ring,
    1, 1, m, by decide,
    by apply mat2_ext <;> dsimp [val_mkOfDetEqOne] <;> ring,
    by apply mat2_ext <;> dsimp [val_mkOfDetEqOne] <;> ring⟩,
    z2LambdaLeftBrace_isLambdaHomomorphic _ _ _⟩

/-- **Bardakov--Neshchadim--Yadav (2022) Family 2**: for every `m : ℤ`,
`φ = ψ = !![1 + m, 2 + m; -m, -1 - m]` belongs to Table 1 Case 4.1 and defines a
$\lambda$-homomorphic left brace on `ℤ × ℤ`. -/
theorem bardakov_neshchadim_yadav_family2 (m : ℤ) :
    let M : GL (Fin 2) ℤ := mkOfDetEqNegOne !![1 + m, 2 + m; -m, -1 - m]
      (by simp [Matrix.det_fin_two]; ring)
    ∃ h41 : Table1Case4_1 M M,
      @SkewLeftBrace.IsLambdaHomomorphic (ℤ × ℤ)
        (z2LambdaLeftBrace M M
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h41)).toSkewLeftBrace := by
  dsimp only
  refine ⟨⟨by simp [Matrix.det_fin_two]; ring, by simp [Matrix.det_fin_two]; ring, ?_,
    by simp [Matrix.trace_fin_two], rfl⟩, z2LambdaLeftBrace_isLambdaHomomorphic _ _ _⟩
  by_cases hm : (2 : ℤ) ∣ m
  · left
    rcases hm with ⟨k, rfl⟩
    rw [isCongruentMod_iff_entries]
    simp only [val_mkOfDetEqNegOne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
    exact ⟨⟨k, by ring⟩, ⟨k + 1, by ring⟩, ⟨-k, by ring⟩, ⟨-k - 1, by ring⟩⟩
  · right
    have hm_odd : m = 2 * (m / 2) + 1 := by omega
    rw [isCongruentMod_iff_entries]
    simp only [val_mkOfDetEqNegOne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    exact ⟨⟨m / 2 + 1, by omega⟩, ⟨m / 2 + 1, by omega⟩,
      ⟨-(m / 2) - 1, by omega⟩, ⟨-(m / 2) - 1, by omega⟩⟩

/-- Non-vacuity witness for Table 1, Case 1.1: `(-1, 1)`. -/
theorem witness_case1_1 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case1_1 φ ψ :=
  ⟨-1, 1, by decide, by decide, Or.inr rfl, Or.inl rfl⟩

/-- Non-vacuity witness for Table 1, Case 1.2: `p = 1, q = 1, m = 1`. -/
theorem witness_case1_2 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case1_2 φ ψ :=
  ⟨mkOfDetEqOne !![2, 1; -1, 0] (by decide), mkOfDetEqOne !![2, 1; -1, 0] (by decide),
    (bardakov_neshchadim_yadav_family1 1).1⟩

/-- Non-vacuity witness for Table 1, Case 1.3: `φ = 1`, `ψ = !![1, -1; 3, -2]`. -/
theorem witness_case1_3 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case1_3 φ ψ := by
  refine ⟨1, mkOfDetEqOne !![1, -1; 3, -2] (by decide),
    by decide, by decide, rfl, ⟨-1, ?_⟩, by decide⟩
  rw [isCongruentMod_iff_entries]
  simp only [val_mkOfDetEqOne]
  decide

/-- Non-vacuity witness for Table 1, Case 1.4: `φ = !![1, 3; -1, -2]`, `ψ = 1`. -/
theorem witness_case1_4 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case1_4 φ ψ := by
  refine ⟨mkOfDetEqOne !![1, 3; -1, -2] (by decide), 1,
    by decide, by decide, ⟨-1, ?_⟩, by decide, rfl⟩
  rw [isCongruentMod_iff_entries]
  simp only [val_mkOfDetEqOne]
  decide

/-- Non-vacuity witness for Table 1, Case 1.5: `φ = ψ = !![0, -1; 1, -1]`. -/
theorem witness_case1_5 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case1_5 φ ψ := by
  let M := mkOfDetEqOne !![0, -1; 1, -1] (by decide)
  refine ⟨M, M, by decide, by decide, Or.inl ?_, by decide, rfl⟩
  rw [isCongruentMod_iff_entries]
  simp only [M, val_mkOfDetEqOne]
  decide

/-- Non-vacuity witness for Table 1, Case 1.6: `φ = !![0, 1; -1, -1]`, `ψ = φ⁻¹`. -/
theorem witness_case1_6 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case1_6 φ ψ := by
  let M := mkOfDetEqOne !![0, 1; -1, -1] (by decide)
  refine ⟨M, M⁻¹, by decide, ?_, Or.inl ?_, by decide, rfl⟩
  · have h1 : M.val * (M⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 := congrArg Matrix.det h1
    simp only [Matrix.det_mul, Matrix.det_one] at h2
    have hM : M.val.det = 1 := by decide
    rw [hM, one_mul] at h2
    exact h2
  · rw [isCongruentMod_iff_entries]
    simp only [M, val_mkOfDetEqOne]
    decide

/-- Non-vacuity witness for Table 1, Case 2.1: `φ = 1`, `ψ = !![1, 1; 0, -1]`. -/
theorem witness_case2_1 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case2_1 φ ψ := by
  refine ⟨1, mkOfDetEqNegOne !![1, 1; 0, -1] (by decide),
    by decide, by decide, rfl, ⟨1, ?_⟩, by decide⟩
  rw [isCongruentMod_iff_entries]
  simp only [val_mkOfDetEqNegOne]
  decide

/-- Non-vacuity witness for Table 1, Case 2.2: `φ = -1`, `ψ = !![1, 0; 0, -1]`. -/
theorem witness_case2_2 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case2_2 φ ψ := by
  refine ⟨-1, mkOfDetEqNegOne !![1, 0; 0, -1] (by decide),
    by decide, by decide, rfl, ?_, by decide⟩
  rw [isCongruentMod_iff_entries]
  simp only [val_mkOfDetEqNegOne]
  decide

/-- Non-vacuity witness for Table 1, Case 3.1: `φ = !![1, 0; 1, -1]`, `ψ = 1`. -/
theorem witness_case3_1 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case3_1 φ ψ := by
  refine ⟨mkOfDetEqNegOne !![1, 0; 1, -1] (by decide), 1,
    by decide, by decide, ⟨1, ?_⟩, by decide, rfl⟩
  rw [isCongruentMod_iff_entries]
  simp only [val_mkOfDetEqNegOne]
  decide

/-- Non-vacuity witness for Table 1, Case 3.2: `φ = !![1, 0; 0, -1]`, `ψ = -1`. -/
theorem witness_case3_2 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case3_2 φ ψ := by
  refine ⟨mkOfDetEqNegOne !![1, 0; 0, -1] (by decide), -1,
    by decide, by decide, ?_, by decide, rfl⟩
  rw [isCongruentMod_iff_entries]
  simp only [val_mkOfDetEqNegOne]
  decide

/-- Non-vacuity witness for Table 1, Case 4.1: `φ = ψ = !![0, 1; 1, 0]`. -/
theorem witness_case4_1 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case4_1 φ ψ := by
  let M := mkOfDetEqNegOne !![0, 1; 1, 0] (by decide)
  refine ⟨M, M, by decide, by decide, Or.inr ?_, by decide, rfl⟩
  rw [isCongruentMod_iff_entries]
  simp only [M, val_mkOfDetEqNegOne]
  decide

/-- Non-vacuity witness for Table 1, Case 4.2: `φ = !![1, 0; 0, -1]`, `ψ = -φ`. -/
theorem witness_case4_2 : ∃ φ ψ : GL (Fin 2) ℤ, Table1Case4_2 φ ψ := by
  let M := mkOfDetEqNegOne !![1, 0; 0, -1] (by decide)
  refine ⟨M, -M, by decide, by decide, ?_, by decide, rfl⟩
  rw [isCongruentMod_iff_entries]
  simp only [M, val_mkOfDetEqNegOne]
  decide

end SpecializationsAndWitnesses

end Papers.arxiv_2408_06589
