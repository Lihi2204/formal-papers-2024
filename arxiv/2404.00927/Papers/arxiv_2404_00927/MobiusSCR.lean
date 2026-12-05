module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma, Dhiren Kumar Basnet,
   "Construction of Permutation Polynomials over Finite Fields with the help of SCR
   polynomials", arXiv:2404.00927, https://arxiv.org/abs/2404.00927. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00927.LowDegreeSCR

/-!
# Möbius-Transformed SCR Polynomials

This module formalizes Section 3 results `\label{3.16}` and `\label{3.17}` of
`arXiv:2404.00927v1`, including:
- non-permutation for Möbius power-difference SCR factors (`\label{3.16}`);
- permutation polynomials from Möbius transforms of irreducible base-field polynomials
  (`\label{3.17}`).

## Main declarations

- `Papers.«arxiv-2404.00927».not_permutes_mul_mobius_diff`: non-permutation (`\label{3.16}`).
- `Papers.«arxiv-2404.00927».mobiusIrredSCR`: Möbius-transformed irreducible polynomial.
- `Papers.«arxiv-2404.00927».permutes_mul_mobius_irred_iff`: irreducible-factor SCR
  (`\label{3.17}`).

## Source correspondence

- `main.tex` (`arXiv:2404.00927v1`), Section 3:
  `\label{3.16}`–`\label{3.17}`.
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial

section MobiusConstructions

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Reversal-Frobenius operator of degree bound `d`:
`∑ i ∈ range (d + 1), frobq F E (P.coeff i) • X ^ (d - i)`. -/
private noncomputable def scrRev (d : ℕ) (P : E[X]) : E[X] :=
  ∑ i ∈ Finset.range (d + 1), frobq F E (P.coeff i) • X ^ (d - i)

private theorem scrRev_add (d : ℕ) (P Q : E[X]) :
    scrRev F E d (P + Q) = scrRev F E d P + scrRev F E d Q := by
  dsimp only [scrRev]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_add, map_add, add_smul]

private theorem scrRev_C_mul (d : ℕ) (c : E) (P : E[X]) :
    scrRev F E d (Polynomial.C c * P) = Polynomial.C (frobq F E c) * scrRev F E d P := by
  dsimp only [scrRev]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_C_mul, map_mul, smul_eq_C_mul, smul_eq_C_mul, map_mul, mul_assoc]

private theorem scrRev_monomial_mul {d₁ d₂ i : ℕ} (hi : i ≤ d₁) (a : E) {Q : E[X]}
    (hQ : Q.natDegree ≤ d₂) :
    scrRev F E (d₁ + d₂) (Polynomial.monomial i a * Q) =
      scrRev F E d₁ (Polynomial.monomial i a) * scrRev F E d₂ Q := by
  have hleft_mon : scrRev F E d₁ (Polynomial.monomial i a) =
      Polynomial.C (frobq F E a) * X ^ (d₁ - i) := by
    dsimp only [scrRev]
    rw [Finset.sum_eq_single i]
    · simp [smul_eq_C_mul]
    · intro j _ hji
      simp [coeff_monomial, hji.symm]
    · intro hi_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi_not
  rw [hleft_mon, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, scrRev_C_mul]
  dsimp only [scrRev]
  rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  have hsub : (Finset.range (d₂ + 1)).image (fun j ↦ i + j) ⊆ Finset.range (d₁ + d₂ + 1) := by
    rw [Finset.image_subset_iff]
    intro j hj
    have hj_le : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Finset.mem_range.mpr (by omega)
  have hsum_split :
      (∑ k ∈ Finset.range (d₁ + d₂ + 1),
        Polynomial.C (frobq F E ((Polynomial.C a * X ^ i * Q).coeff k)) *
          X ^ (d₁ + d₂ - k)) =
        ∑ j ∈ Finset.range (d₂ + 1),
          Polynomial.C (frobq F E (a * Q.coeff j)) * X ^ (d₁ + d₂ - (i + j)) := by
    rw [← Finset.sum_subset hsub ?_,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, Polynomial.coeff_C_mul, add_comm i j, Polynomial.coeff_X_pow_mul]
    · intro k hk hnot
      have hk_le : k ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, Polynomial.coeff_C_mul]
      by_cases hik : i ≤ k
      · have hgt : d₂ < k - i := by
          by_contra hle
          apply hnot
          exact Finset.mem_image.mpr ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
        have hQ0 : Q.coeff (k - i) = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hgt)
        have hk_eq : k = (k - i) + i := by omega
        rw [hk_eq, Polynomial.coeff_X_pow_mul, hQ0, mul_zero, map_zero, map_zero, zero_mul]
      · have hX0 : (X ^ i * Q).coeff k = 0 := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_zero]
          intro x hx
          rcases Finset.mem_antidiagonal.mp hx with hsum
          simp [Polynomial.coeff_X_pow, show x.1 ≠ i by omega]
        rw [hX0, mul_zero, map_zero, map_zero, zero_mul]
  simp only [mul_assoc, Polynomial.coeff_C_mul, map_mul, smul_eq_C_mul] at hsum_split ⊢
  rw [hsum_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow_eq : X ^ (d₁ - i) * X ^ (d₂ - j) = (X : E[X]) ^ (d₁ + d₂ - (i + j)) := by
    rw [← pow_add]
    congr 1
    omega
  calc Polynomial.C (frobq F E a) * (Polynomial.C (frobq F E (Q.coeff j)) * X ^ (d₁ + d₂ - (i + j)))
      = Polynomial.C (frobq F E a) * (X ^ (d₁ - i) *
          (Polynomial.C (frobq F E (Q.coeff j)) * X ^ (d₂ - j))) := by
        rw [← hpow_eq]
        ring

private theorem scrRev_zero (d : ℕ) : scrRev F E d 0 = 0 := by
  simp [scrRev]

private theorem scrRev_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → E[X]) :
    scrRev F E d (∑ i ∈ s, f i) = ∑ i ∈ s, scrRev F E d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scrRev_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, scrRev_add, ih]

private theorem scrRev_mul {d₁ d₂ : ℕ} {P Q : E[X]}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    scrRev F E (d₁ + d₂) (P * Q) = scrRev F E d₁ P * scrRev F E d₂ Q := by
  have hP_eq : P = ∑ i ∈ Finset.range (d₁ + 1), Polynomial.monomial i (P.coeff i) :=
    P.as_sum_range' (d₁ + 1) (Nat.lt_succ_of_le hP)
  conv_lhs => rw [hP_eq, Finset.sum_mul, scrRev_sum]
  conv_rhs => rw [hP_eq, scrRev_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact scrRev_monomial_mul F E hi_le (P.coeff i) hQ

private theorem scrRev_mobius_lin1 [Finite E] (hdeg : Module.finrank F E = 2)
    {β : E} (hβ : β ∈ mu F E) (δ : E) :
    scrRev F E 1 (Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)) =
      Polynomial.C (-β⁻¹) * (Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)) := by
  have hβ0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ
  let L₁ : E[X] := Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)
  dsimp only [scrRev]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : L₁.coeff 0 = -(β * frobq F E δ) := by
    simp only [L₁, coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hc1 : L₁.coeff 1 = δ := by
    simp only [L₁, coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  rw [hc0, hc1]
  simp only [tsub_zero, tsub_self, pow_zero, pow_one, smul_eq_C_mul, map_neg, map_mul,
    frobq_frobq F E hdeg δ, ← inv_eq_frobq_of_mem_mu F E hβ]
  have hcancel : Polynomial.C β⁻¹ * Polynomial.C β = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hβ0, map_one]
  conv_lhs => rw [mul_one, ← one_mul (Polynomial.C (frobq F E δ)), ← hcancel]
  ring

private theorem scrRev_mobius_lin2 {β : E} (hβ : β ∈ mu F E) :
    scrRev F E 1 (X - Polynomial.C β) =
      Polynomial.C (-β⁻¹) * (X - Polynomial.C β) := by
  have hβ0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ
  let L₂ : E[X] := X - Polynomial.C β
  dsimp only [scrRev]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : L₂.coeff 0 = -β := by
    simp only [L₂, coeff_sub, coeff_X, coeff_C]
    norm_num
  have hc1 : L₂.coeff 1 = 1 := by
    simp only [L₂, coeff_sub, coeff_X, coeff_C]
    norm_num
  rw [hc0, hc1]
  simp only [tsub_zero, tsub_self, pow_zero, pow_one, smul_eq_C_mul, map_neg, map_one,
    ← inv_eq_frobq_of_mem_mu F E hβ]
  have hcancel : Polynomial.C β⁻¹ * Polynomial.C β = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hβ0, map_one]
  conv_lhs => rw [mul_one, ← hcancel]
  ring

private theorem scrRev_mobius_pow_prod [Finite E] (hdeg : Module.finrank F E = 2)
    {β : E} (hβ : β ∈ mu F E) (δ : E) (m i : ℕ) (hi : i ≤ m) :
    scrRev F E m
        ((Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)) ^ i *
          (X - Polynomial.C β) ^ (m - i)) =
      Polynomial.C ((-β⁻¹) ^ m) *
        ((Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)) ^ i *
          (X - Polynomial.C β) ^ (m - i)) := by
  let L₁ : E[X] := Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)
  let L₂ : E[X] := X - Polynomial.C β
  have hL₁_1 : L₁.natDegree ≤ 1 := by
    dsimp only [L₁]
    compute_degree!
  have hL₂_1 : L₂.natDegree ≤ 1 := by
    dsimp only [L₂]
    compute_degree!
  have hL₁_deg : ∀ k : ℕ, (L₁ ^ k).natDegree ≤ k := by
    intro k
    exact (natDegree_pow_le).trans (by nlinarith)
  have hL₂_deg : ∀ k : ℕ, (L₂ ^ k).natDegree ≤ k := by
    intro k
    exact (natDegree_pow_le).trans (by nlinarith)
  have hpow1 : ∀ k : ℕ, scrRev F E k (L₁ ^ k) = Polynomial.C ((-β⁻¹) ^ k) * L₁ ^ k := by
    intro k
    induction k with
    | zero =>
      simp [scrRev]
    | succ k ih =>
      rw [pow_succ', Nat.add_comm k 1, scrRev_mul F E hL₁_1 (hL₁_deg k),
        scrRev_mobius_lin1 F E hdeg hβ δ, ih]
      simp only [map_pow]
      ring
  have hpow2 : ∀ k : ℕ, scrRev F E k (L₂ ^ k) = Polynomial.C ((-β⁻¹) ^ k) * L₂ ^ k := by
    intro k
    induction k with
    | zero =>
      simp [scrRev]
    | succ k ih =>
      rw [pow_succ', Nat.add_comm k 1, scrRev_mul F E hL₂_1 (hL₂_deg k),
        scrRev_mobius_lin2 F E hβ, ih]
      simp only [map_pow]
      ring
  have hm_split : m = i + (m - i) := (Nat.add_sub_of_le hi).symm
  have hlhs :
      scrRev F E m (L₁ ^ i * L₂ ^ (m - i)) =
        scrRev F E (i + (m - i)) (L₁ ^ i * L₂ ^ (m - i)) := by
    rw [← hm_split]
  change scrRev F E m (L₁ ^ i * L₂ ^ (m - i)) =
    Polynomial.C ((-β⁻¹) ^ m) * (L₁ ^ i * L₂ ^ (m - i))
  rw [hlhs, scrRev_mul F E (hL₁_deg i) (hL₂_deg (m - i)), hpow1 i, hpow2 (m - i),
    ← mul_assoc, mul_right_comm (Polynomial.C _), ← map_mul, ← pow_add, ← hm_split, mul_assoc]

/-- Helper: top coefficient of a product bounded by degrees `p` and `q`. -/
private theorem coeff_mul_top_of_natDegree_le {P Q : E[X]} {p q : ℕ}
    (hP : P.natDegree ≤ p) (hQ : Q.natDegree ≤ q) :
    (P * Q).coeff (p + q) = P.coeff p * Q.coeff q := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (p, q)]
  · intro x hx hne
    rcases Finset.mem_antidiagonal.mp hx with hsum
    by_cases hxp : p < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hxp), zero_mul]
    · have hxq : q < x.2 := by
        by_contra hle
        apply hne
        ext <;> omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hxq), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : p + q = p + q)) hnot

/-- Theorem 3.16 (`\label{3.16}`): for admissible `B` of index `r`, `Nat.Coprime n (q - 1)`,
`s ≡ r + n [MOD q + 1]`, `β ∈ mu F E`, and `δ ∉ F`,
`x ^ s * B(x ^ (q - 1)) * ((δ * x ^ (q - 1) - β * δ ^ q) ^ n - (x ^ (q - 1) - β) ^ n)` never
permutes `E`. -/
theorem not_permutes_mul_mobius_diff [Finite E] (hdeg : Module.finrank F E = 2)
    {r s n : ℕ} (hs0 : 0 < s) (B : E[X]) (_hB : IsAdmissibleB F E r B)
    (_hcop : Nat.Coprime n (qCard F - 1)) (_hs : s ≡ r + n [MOD qCard F + 1])
    {β δ : E} (hβ : β ∈ mu F E) (hδ : δ ∉ Set.range (algebraMap F E)) :
    ¬ Function.Bijective
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        ((δ * x ^ (qCard F - 1) - β * frobq F E δ) ^ n -
          (x ^ (qCard F - 1) - β) ^ n)) := by
  intro hbij
  have hδ1 : δ - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hδ ⟨1, by simpa using h.symm⟩
  have hfq_δ1 : frobq F E δ - 1 ≠ 0 := by
    have heq : frobq F E (δ - 1) = frobq F E δ - 1 := by rw [map_sub, map_one]
    rw [← heq]
    exact (map_ne_zero_iff (frobq F E) (frobq F E).injective).mpr hδ1
  let α : E := β * (frobq F E δ - 1) / (δ - 1)
  have hα_mu : α ∈ mu F E := by
    rw [mem_mu_iff, pow_succ', ← frobq_apply]
    dsimp only [α]
    simp only [map_div₀, map_mul, map_sub, map_one, frobq_frobq F E hdeg δ,
      ← inv_eq_frobq_of_mem_mu F E hβ]
    have hβ0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ
    field_simp [hβ0, hδ1, hfq_δ1]
  have hlin_eq : δ * α - β * frobq F E δ = α - β := by
    dsimp only [α]
    field_simp [hδ1]
    ring
  obtain ⟨x, hx0, hxq⟩ := surjOn_pow_sub_one_mu F E hdeg hα_mu
  have hfx0 :
      x ^ s * B.eval (x ^ (qCard F - 1)) *
        ((δ * x ^ (qCard F - 1) - β * frobq F E δ) ^ n -
          (x ^ (qCard F - 1) - β) ^ n) = 0 := by
    dsimp only at hxq
    rw [hxq, hlin_eq, sub_self, mul_zero]
  have hf00 :
      (0 : E) ^ s * B.eval ((0 : E) ^ (qCard F - 1)) *
        ((δ * (0 : E) ^ (qCard F - 1) - β * frobq F E δ) ^ n -
          ((0 : E) ^ (qCard F - 1) - β) ^ n) = 0 := by
    simp [zero_pow hs0.ne']
  exact hx0 (hbij.injective (hfx0.trans hf00.symm))

/-- Möbius-transformed SCR polynomial from Theorem 3.17 (`\label{3.17}`):
`∑ i ∈ range (f.natDegree + 1), C (algebraMap F E (f.coeff i)) *`
`(C δ * X - C (β * frobq F E δ)) ^ i * (X - C β) ^ (f.natDegree - i)`. -/
noncomputable def mobiusIrredSCR (f : F[X]) (β δ : E) : E[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (algebraMap F E (f.coeff i)) *
      (Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)) ^ i *
      (X - Polynomial.C β) ^ (f.natDegree - i)

/-- Unfolding lemma for `mobiusIrredSCR`. -/
theorem mobiusIrredSCR_def (f : F[X]) (β δ : E) :
    mobiusIrredSCR F E f β δ =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        Polynomial.C (algebraMap F E (f.coeff i)) *
          (Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)) ^ i *
          (X - Polynomial.C β) ^ (f.natDegree - i) := rfl

/-- Theorem 3.17 (`\label{3.17}`): for admissible `B` of index `r`, an irreducible polynomial
`f : F[X]` of degree `m ≥ 2` with `f(δ) ≠ 0`, `β ∈ mu F E`, `δ ∉ F`, and
`s ≡ r + f.natDegree [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (mobiusIrredSCR F E f β δ).eval (x ^ (q - 1))`
permutes `E` if and only if `Nat.Coprime s (q - 1)`. -/
theorem permutes_mul_mobius_irred_iff [Finite E] (hdeg : Module.finrank F E = 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    {f : F[X]} (hf : Irreducible f) (hdeg_f : 2 ≤ f.natDegree)
    (hs : s ≡ r + f.natDegree [MOD qCard F + 1])
    {β δ : E} (hβ : β ∈ mu F E) (hδ : δ ∉ Set.range (algebraMap F E))
    (hδ_root : f.eval₂ (algebraMap F E) δ ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (mobiusIrredSCR F E f β δ).eval (x ^ (qCard F - 1))) ↔
      Nat.Coprime s (qCard F - 1) := by
  let m := f.natDegree
  let C : E[X] := mobiusIrredSCR F E f β δ
  let L₁ : E[X] := Polynomial.C δ * X - Polynomial.C (β * frobq F E δ)
  let L₂ : E[X] := X - Polynomial.C β
  have hm_pos : 0 < m := by omega
  have hL₁_1 : L₁.natDegree ≤ 1 := by
    dsimp only [L₁]
    compute_degree!
  have hL₂_1 : L₂.natDegree ≤ 1 := by
    dsimp only [L₂]
    compute_degree!
  have hL₁_deg : ∀ k : ℕ, (L₁ ^ k).natDegree ≤ k := by
    intro k
    exact (natDegree_pow_le).trans (by nlinarith)
  have hL₂_deg : ∀ k : ℕ, (L₂ ^ k).natDegree ≤ k := by
    intro k
    exact (natDegree_pow_le).trans (by nlinarith)
  have hterm_deg : ∀ i ≤ m,
      (Polynomial.C (algebraMap F E (f.coeff i)) * L₁ ^ i * L₂ ^ (m - i)).natDegree ≤ m := by
    intro i hi
    have h1 : (Polynomial.C (algebraMap F E (f.coeff i)) * L₁ ^ i).natDegree ≤ i := by
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_C, zero_add]
      exact hL₁_deg i
    have h2 : (L₂ ^ (m - i)).natDegree ≤ m - i := hL₂_deg (m - i)
    refine (natDegree_mul_le).trans ?_
    omega
  have hC_deg_le : C.natDegree ≤ m := by
    dsimp only [C, mobiusIrredSCR]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun i hi ↦ hterm_deg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
  have hC_coeff_m : C.coeff m = f.eval₂ (algebraMap F E) δ := by
    dsimp only [C, mobiusIrredSCR]
    rw [← Polynomial.lcoeff_apply, map_sum, eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hL₁_coeff : (L₁ ^ i).coeff i = δ ^ i := by
      have hmon : L₁.coeff 1 = δ := by
        simp only [L₁, coeff_sub, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      revert hi hi_le
      induction i with
      | zero => intro _ _; simp
      | succ k ih =>
        intro _ hi_le
        rw [pow_succ, coeff_mul_top_of_natDegree_le (E := E) (hL₁_deg k) hL₁_1,
          ih (Finset.mem_range.mpr (by omega)) (by omega), hmon, pow_succ]
    have hL₂_coeff : (L₂ ^ (m - i)).coeff (m - i) = 1 := by
      have hmon : (L₂ ^ (m - i)).Monic := (monic_X_sub_C β).pow (m - i)
      have hdeg2 : (L₂ ^ (m - i)).natDegree = m - i := by
        dsimp only [L₂]
        rw [Monic.natDegree_pow (monic_X_sub_C β), natDegree_X_sub_C, mul_one]
      calc (L₂ ^ (m - i)).coeff (m - i)
          = (L₂ ^ (m - i)).coeff (L₂ ^ (m - i)).natDegree := by rw [hdeg2]
        _ = (L₂ ^ (m - i)).leadingCoeff := Polynomial.coeff_natDegree
        _ = 1 := hmon.leadingCoeff
    rw [Polynomial.lcoeff_apply, mul_assoc (Polynomial.C _), coeff_C_mul]
    have hprod_coeff : (L₁ ^ i * L₂ ^ (m - i)).coeff m = δ ^ i := by
      have hm_eq : i + (m - i) = m := Nat.add_sub_of_le hi_le
      have hsum_coeff : (L₁ ^ i * L₂ ^ (m - i)).coeff (i + (m - i)) = δ ^ i := by
        rw [coeff_mul_top_of_natDegree_le (E := E) (hL₁_deg i) (hL₂_deg (m - i)),
          hL₁_coeff, hL₂_coeff, mul_one]
      rwa [hm_eq] at hsum_coeff
    exact congr_arg _ hprod_coeff
  have hdegC : C.natDegree = m := by
    refine le_antisymm hC_deg_le (le_natDegree_of_ne_zero ?_)
    rw [hC_coeff_m]
    exact hδ_root
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdegC
    omega
  have hscr : IsSCR F E C := by
    refine ⟨hC0, (-β⁻¹) ^ m, ?_⟩
    rw [hdegC]
    have hrev_eq :
        (∑ i ∈ Finset.range (m + 1), (C.coeff i) ^ qCard F • X ^ (m - i)) = scrRev F E m C := by
      dsimp only [scrRev]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [frobq_apply]
    rw [hrev_eq]
    dsimp only [C, mobiusIrredSCR]
    rw [scrRev_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc (Polynomial.C _), scrRev_C_mul, frobq_algebraMap,
      scrRev_mobius_pow_prod F E hdeg hβ δ m i hi_le]
    ring
  rw [permutes_mul_scr_iff F E hdeg hs0 hB hscr (by rwa [hdegC])]
  refine ⟨fun h ↦ h.1, fun hcop ↦ ⟨hcop, fun ζ hζ hCζ ↦ ?_⟩⟩
  have hβ0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ
  have hδ_sub : δ - frobq F E δ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hδ ((frobq_eq_self_iff F E δ).mp h.symm)
  by_cases hζβ : ζ = β
  · have hevβ : C.eval β = algebraMap F E (f.coeff m) * (β * (δ - frobq F E δ)) ^ m := by
      dsimp only [C, mobiusIrredSCR]
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single m]
      · simp only [Polynomial.coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
        have hm0 : f.natDegree - m = 0 := Nat.sub_self m
        rw [hm0, pow_zero, mul_one]
        congr 1
        ring
      · intro i hi him
        have hi_lt : i < m := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          omega
        have hsub_ne : f.natDegree - i ≠ 0 := by omega
        simp only [Polynomial.coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_C, eval_X,
          sub_self, zero_pow hsub_ne, mul_zero]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
    rw [hζβ, hevβ] at hCζ
    have hlc_ne : algebraMap F E (f.coeff m) ≠ 0 := by
      have hfm : f.coeff m = f.leadingCoeff := rfl
      rw [hfm]
      exact fun h0 ↦ hf.ne_zero
        (leadingCoeff_eq_zero.mp ((algebraMap F E).injective (by simpa using h0)))
    exact mul_ne_zero hlc_ne (pow_ne_zero m (mul_ne_zero hβ0 hδ_sub)) hCζ
  · have hsub : ζ - β ≠ 0 := sub_ne_zero.mpr hζβ
    obtain ⟨y, hy⟩ := mobiusMuToBase_mem_range F E hdeg hβ hζ hζβ
    have hevζ : C.eval ζ = (ζ - β) ^ m * algebraMap F E (f.eval y) := by
      dsimp only [C, mobiusIrredSCR]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      conv_rhs => rw [eval_eq_sum_range, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_sub, eval_C, eval_X,
        map_mul, map_pow]
      rw [mobiusMuToBase_apply] at hy
      have hy_eq : algebraMap F E y = (δ * ζ - β * frobq F E δ) / (ζ - β) := hy
      rw [hy_eq, div_pow]
      have hpow_split : (ζ - β) ^ m = (ζ - β) ^ i * (ζ - β) ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hpow_split]
      have hsub_i : (ζ - β) ^ i ≠ 0 := pow_ne_zero i hsub
      field_simp [hsub_i]
      ring
    rw [hevζ] at hCζ
    have hfy0 : f.eval y = 0 :=
      (algebraMap F E).injective
        (by simpa using (mul_eq_zero.mp hCζ).resolve_left (pow_ne_zero m hsub))
    have hdvd : X - Polynomial.C y ∣ f := dvd_iff_isRoot.mpr hfy0
    rcases hdvd with ⟨g, hg⟩
    rcases hf.isUnit_or_isUnit hg with hu | hu
    · have hdeg1 : (X - Polynomial.C y).natDegree = 1 := natDegree_X_sub_C y
      have hdeg0 : (X - Polynomial.C y).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      omega
    · have hdeg_g0 : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hdeg_prod : ((X - Polynomial.C y) * g).natDegree = 1 := by
        rw [natDegree_mul (X_sub_C_ne_zero y) hu.ne_zero, natDegree_X_sub_C, hdeg_g0]
      rw [← hg] at hdeg_prod
      omega

end MobiusConstructions

end Papers.arxiv_2404_00927
