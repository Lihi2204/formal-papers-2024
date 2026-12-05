module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, Roberto Tauraso,
   "Arithmetic properties of MacMahon-type sums of divisors", arXiv:2411.11404,
   https://arxiv.org/abs/2411.11404, DOI: https://doi.org/10.1007/s11139-025-01097-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2411_11404.CoefficientTable

import PaperLib.Combinatorics.Enumerative.FelPolynomial.EisensteinAvatar
import PaperLib.NumberTheory.ModularForms.LevelOneCongruence

/-!
# Eisenstein Differential Equations, Divisor-Sum Formulas, and MacMahon Congruences

Formalization of the explicit divisor-sum formulas for MacMahon's generalized sum-of-divisors
coefficients $MO(-2, 2; n)$ and $MO(-2, 3; n)$ via Ramanujan's Eisenstein differential equations
and the $\sinh^2$ product expansion of $\Omega(X)$, together with the pairwise
divisor-cancellation congruences modulo $5$ and $7$.

## Main declarations

* `Papers.arxiv_2411_11404.ramanujanUSeries_one_eq`,
  `Papers.arxiv_2411_11404.ramanujanUSeries_two_eq`,
  `Papers.arxiv_2411_11404.ramanujanUSeries_three_eq`: derivative expressions for $U_2(q)$,
  $U_4(q)$, and $U_6(q)$.
* `Papers.arxiv_2411_11404.coeff_tprod_macMahon_sinh`,
  `Papers.arxiv_2411_11404.macMahonSeries_neg_two_one_eq`,
  `Papers.arxiv_2411_11404.macMahonSeries_neg_two_two_eq`,
  `Papers.arxiv_2411_11404.macMahonSeries_neg_two_three_eq`:
  coefficient extraction connecting the $\sinh^2$ infinite product to `macMahonSeries` and the
  resulting $[Z^2]$, $[Z^4]$, $[Z^6]$ series identities.
* `Papers.arxiv_2411_11404.eight_mul_macMahonCoeff_neg_two_two`,
  `Papers.arxiv_2411_11404.one_nine_two_zero_mul_macMahonCoeff_neg_two_three`: exact divisor-sum
  formulas for $8\,MO(-2, 2; n)$ and $1920\,MO(-2, 3; n)$.
* `Papers.arxiv_2411_11404.macMahonCoeff_neg_two_two_five_mul_add_two`,
  `Papers.arxiv_2411_11404.macMahonCoeff_neg_two_three_seven_mul_add_three`,
  `Papers.arxiv_2411_11404.macMahonCoeff_neg_two_three_seven_mul_add_five`: pairwise
  divisor-cancellation congruences $MO(-2, 2; 5N + 2) \equiv 0 \pmod 5$ and
  $MO(-2, 3; 7N + 3) \equiv MO(-2, 3; 7N + 5) \equiv 0 \pmod 7$.

## Source correspondence

Corresponds to the cited $a = -2$ congruences in Section 2 (`\label{sec:known_properties}`,
lines 204–207 of `main.tex`, `arXiv:2411.11404`), proved here via
Ramanujan's differential equations, the $\sinh^2$ product expansion of $\Omega(X)$, and pairwise
involution cancellation $d \mapsto n / d$ on the divisors of $n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11404

open PowerSeries PaperLib.PowerSeries
open scoped ArithmeticFunction.sigma Nat PowerSeries

section EisensteinEquations

private lemma bernoulli_four_val : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
  exact bernoulli'_four

private lemma bernoulli_six_val : bernoulli 6 = 1 / 42 := by
  have hsum := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_four_val, bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide)] at hsum
  norm_num [Nat.choose] at hsum
  linarith

/-- Ramanujan's series $U_2(q)$ coincides with $E_2(q)$ over $\mathbb{Q}$. -/
theorem ramanujanUSeries_one_eq :
    ramanujanUSeries ℚ 1 = eisensteinSeriesQ ℚ 1 :=
  ramanujanUSeries_one_eq_eisensteinSeriesQ ℚ

/-- Derivative expression $U_4(q) = E_4(q) + 20\,q \frac{d}{dq} E_2(q)$ over $\mathbb{Q}$. -/
theorem ramanujanUSeries_two_eq :
    ramanujanUSeries ℚ 2 =
      eisensteinSeriesQ ℚ 2 + C (20 : ℚ) * (X * derivative (eisensteinSeriesQ ℚ 1)) := by
  rw [ramanujanUSeries_two_eq_eisensteinSeriesQ, X_mul_derivative_eisensteinSeriesQ_one ℚ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have h1 : C (5 / 3 : ℚ) * eisensteinSeriesQ ℚ 1 ^ 2 - C (2 / 3 : ℚ) * eisensteinSeriesQ ℚ 2 =
      eisensteinSeriesQ ℚ 2 +
        C (20 : ℚ) * (C (12⁻¹ : ℚ) * (eisensteinSeriesQ ℚ 1 ^ 2 - eisensteinSeriesQ ℚ 2)) := by
    have ha : (C (5 / 3 : ℚ) : ℚ⟦X⟧) = C (20 : ℚ) * C (12⁻¹ : ℚ) := by
      rw [← map_mul]; norm_num
    have hb : -(C (2 / 3 : ℚ) : ℚ⟦X⟧) = 1 - C (20 : ℚ) * C (12⁻¹ : ℚ) := by
      rw [← map_mul, ← map_one C, ← map_sub]; norm_num
    linear_combination eisensteinSeriesQ ℚ 1 ^ 2 * ha + eisensteinSeriesQ ℚ 2 * hb
  exact h1

private lemma X_mul_derivative_mul (f g : ℚ⟦X⟧) :
    X * derivative (f * g) = (X * derivative f) * g + f * (X * derivative g) := by
  have h := (derivative : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧).leibniz f g
  simp only [smul_eq_mul] at h
  rw [h]
  ring

private lemma X_mul_derivative_C_mul (c : ℚ) (f : ℚ⟦X⟧) :
    X * derivative (C c * f) = C c * (X * derivative f) := by
  rw [X_mul_derivative_mul, derivative_C, mul_zero, zero_mul, zero_add]

/-- Derivative expression
$U_6(q) = E_6(q) + 21\,q \frac{d}{dq} E_4(q) + 280 \bigl(q \frac{d}{dq}\bigr)^2 E_2(q)$ over
$\mathbb{Q}$. -/
theorem ramanujanUSeries_three_eq :
    ramanujanUSeries ℚ 3 =
      eisensteinSeriesQ ℚ 3 +
        C (21 : ℚ) * (X * derivative (eisensteinSeriesQ ℚ 2)) +
        C (280 : ℚ) * (X * derivative (X * derivative (eisensteinSeriesQ ℚ 1))) := by
  have hDD :
      (X : ℚ⟦X⟧) * derivative (X * derivative (eisensteinSeriesQ ℚ 1)) =
        C (72⁻¹ : ℚ) * eisensteinSeriesQ ℚ 1 ^ 3 -
          C (24⁻¹ : ℚ) * (eisensteinSeriesQ ℚ 1 * eisensteinSeriesQ ℚ 2) +
          C (36⁻¹ : ℚ) * eisensteinSeriesQ ℚ 3 := by
    have hE1sq : (X : ℚ⟦X⟧) * derivative (eisensteinSeriesQ ℚ 1 ^ 2) =
        2 * eisensteinSeriesQ ℚ 1 * (X * derivative (eisensteinSeriesQ ℚ 1)) := by
      rw [pow_two, X_mul_derivative_mul]
      ring
    rw [X_mul_derivative_eisensteinSeriesQ_one ℚ, X_mul_derivative_C_mul, map_sub, mul_sub, hE1sq,
      X_mul_derivative_eisensteinSeriesQ_one ℚ, X_mul_derivative_eisensteinSeriesQ_two ℚ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hc1 : (C (12⁻¹ : ℚ) : ℚ⟦X⟧) * (2 * C (12⁻¹ : ℚ)) = C (72⁻¹ : ℚ) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_mul]; norm_num
    have hc2 : (C (12⁻¹ : ℚ) : ℚ⟦X⟧) * (2 * C (12⁻¹ : ℚ)) + C (12⁻¹ : ℚ) * C (3⁻¹ : ℚ) =
        C (24⁻¹ : ℚ) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_mul, ← map_mul, ← map_add]; norm_num
    have hc3 : (C (12⁻¹ : ℚ) : ℚ⟦X⟧) * C (3⁻¹ : ℚ) = C (36⁻¹ : ℚ) := by
      rw [← map_mul]; norm_num
    linear_combination eisensteinSeriesQ ℚ 1 ^ 3 * hc1 -
      (eisensteinSeriesQ ℚ 1 * eisensteinSeriesQ ℚ 2) * hc2 + eisensteinSeriesQ ℚ 3 * hc3
  rw [ramanujanUSeries_three_eq_eisensteinSeriesQ, hDD, X_mul_derivative_eisensteinSeriesQ_two ℚ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have ha : (C (35 / 9 : ℚ) : ℚ⟦X⟧) = C (280 : ℚ) * C (72⁻¹ : ℚ) := by rw [← map_mul]; norm_num
  have hb : -(C (42 / 9 : ℚ) : ℚ⟦X⟧) = C (21 : ℚ) * C (3⁻¹ : ℚ) - C (280 : ℚ) * C (24⁻¹ : ℚ) := by
    rw [← map_mul, ← map_mul, ← map_sub]; norm_num
  have hc : (C (16 / 9 : ℚ) : ℚ⟦X⟧) =
      1 - C (21 : ℚ) * C (3⁻¹ : ℚ) + C (280 : ℚ) * C (36⁻¹ : ℚ) := by
    rw [← map_mul, ← map_mul, ← map_one C, ← map_sub, ← map_add]; norm_num
  linear_combination eisensteinSeriesQ ℚ 1 ^ 3 * ha +
    (eisensteinSeriesQ ℚ 1 * eisensteinSeriesQ ℚ 2) * hb + eisensteinSeriesQ ℚ 3 * hc

end EisensteinEquations

section OmegaMacMahonBridge

open scoped PowerSeries.WithPiTopology

private noncomputable def sinhSqNegFour (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  -(4 : R⟦X⟧) * sinh R ^ 2

private lemma sinhSqNegFour_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    sinhSqNegFour R = -(4 : R⟦X⟧) * sinh R ^ 2 := rfl

private lemma map_sinhSqNegFour :
    PowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (sinhSqNegFour ℚ) = sinhSqNegFour (ℚ⟦X⟧) := by
  rw [sinhSqNegFour_def, sinhSqNegFour_def, map_mul, map_neg, map_ofNat, map_pow, map_sinh]

private lemma X_sq_dvd_sinhSqNegFour :
    (X : ℚ⟦X⟧) ^ 2 ∣ sinhSqNegFour ℚ := by
  have hX : (X : ℚ⟦X⟧) ∣ sinh ℚ := X_dvd_iff.mpr (constantCoeff_sinh ℚ)
  rw [sinhSqNegFour_def]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX 2) _

private lemma omega_factor_eq (j : ℕ) :
    (1 - C (4 * (X : ℚ⟦X⟧) ^ (j + 1) * Ring.inverse ((1 - (X : ℚ⟦X⟧) ^ (j + 1)) ^ 2)) *
        sinh ℚ⟦X⟧ ^ 2) =
      1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧) := by
  set q : ℚ⟦X⟧ := (X : ℚ⟦X⟧) ^ (j + 1)
  have hu_cc : constantCoeff ((1 - q) ^ 2) = 1 := by simp [q]
  have hu : IsUnit ((1 - q) ^ 2) := isUnit_iff_constantCoeff.mpr (by rw [hu_cc]; exact isUnit_one)
  have hinv : Ring.inverse ((1 - q) ^ 2) = invOfUnit ((1 - q) ^ 2) 1 :=
    hu.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ hu, mul_invOfUnit _ 1 (by simp [hu_cc])])
  have hpoly : 1 + C (-2 : ℚ) * q + (X : ℚ⟦X⟧) ^ (2 * (j + 1)) = (1 - q) ^ 2 := by
    rw [show (X : ℚ⟦X⟧) ^ (2 * (j + 1)) = q ^ 2 by dsimp only [q]; rw [← pow_mul, mul_comm],
      map_neg, map_ofNat]; ring
  rw [mul_assoc, show q * Ring.inverse ((1 - q) ^ 2) = macMahonTerm (-2 : ℚ) (j + 1) by
    rw [macMahonTerm_def, hpoly, hinv], sinhSqNegFour_def]
  simp only [map_mul, map_ofNat]; ring

private lemma coeff_prod_macMahon_eventually_const (n m : ℕ) (s : Finset ℕ)
    (hs : Finset.range m ⊆ s) :
    let g : ℕ → (ℚ⟦X⟧)⟦X⟧ := fun j ↦
      1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧)
    coeff m (coeff n (∏ j ∈ s, g j)) = coeff m (coeff n (∏ j ∈ Finset.range m, g j)) := by
  intro g
  have hdvd_elem : ∀ j ∈ s \ Finset.range m, ∀ k : ℕ,
      (X : ℚ⟦X⟧) ^ (m + 1) ∣ coeff k (g j - 1) := fun j hj k ↦ by
    have hjm : m ≤ j := by have := (Finset.mem_sdiff.mp hj).2; rw [Finset.mem_range] at this; omega
    have hXdvd : (X : ℚ⟦X⟧) ^ (m + 1) ∣ macMahonTerm (-2 : ℚ) (j + 1) :=
      (pow_dvd_pow (X : ℚ⟦X⟧) (by omega : m + 1 ≤ j + 1)).trans (by
        rw [macMahonTerm_def]; exact dvd_mul_right _ _)
    rw [show g j - 1 = C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧) by
      dsimp only [g]; ring, coeff_C_mul]
    exact dvd_mul_of_dvd_left hXdvd _
  have hdvd_prod : ∀ t ⊆ s \ Finset.range m, ∀ k : ℕ,
      (X : ℚ⟦X⟧) ^ (m + 1) ∣ coeff k ((∏ j ∈ t, g j) - 1) := by
    intro t ht; induction t using Finset.induction_on with
    | empty => intro k; simp
    | @insert a t ha ih =>
      intro k
      rw [Finset.prod_insert ha,
        show g a * (∏ j ∈ t, g j) - 1 = (g a - 1) * (∏ j ∈ t, g j) + ((∏ j ∈ t, g j) - 1) by
          ring, map_add, coeff_mul]
      exact dvd_add
        (Finset.dvd_sum fun p _ ↦
          dvd_mul_of_dvd_left (hdvd_elem a (ht (Finset.mem_insert_self a t)) p.1) _)
        (ih (fun _ hx ↦ ht (Finset.mem_insert_of_mem hx)) k)
  rw [show (∏ j ∈ s, g j) =
      ((∏ j ∈ s \ Finset.range m, g j) - 1) * (∏ j ∈ Finset.range m, g j) +
        ∏ j ∈ Finset.range m, g j by rw [← Finset.prod_sdiff hs]; ring,
    map_add, coeff_mul, map_add, map_sum, Finset.sum_eq_zero fun p _ ↦ by
      obtain ⟨q, hq⟩ := hdvd_prod (s \ Finset.range m) Finset.Subset.rfl p.1
      rw [hq, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)], zero_add]

private lemma tprod_macMahon_sinh_coeff (n m : ℕ) :
    coeff m (coeff n (∏' j : ℕ,
        (1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧)))) =
      coeff m (coeff n (∏ j ∈ Finset.range m,
        (1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧)))) := by
  let g : ℕ → (ℚ⟦X⟧)⟦X⟧ := fun j ↦
    1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧)
  let P : (ℚ⟦X⟧)⟦X⟧ := mk fun n ↦ mk fun m ↦ coeff m (coeff n (∏ j ∈ Finset.range m, g j))
  have hhas : HasProd g P := by
    rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]; intro a
    rw [WithPiTopology.tendsto_iff_coeff_tendsto]; intro b
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range b) fun s hs ↦ ?_
    rw [coeff_mk, coeff_mk]; exact coeff_prod_macMahon_eventually_const a b s hs
  rw [hhas.tprod_eq, coeff_mk, coeff_mk]

private lemma coeff_tprod_sinhSqNegFour (n : ℕ) :
    coeff n (∏' j : ℕ, (1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧))) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        C (coeff n (sinhSqNegFour ℚ ^ r)) * macMahonSeries ℚ (-2) r := by
  ext m
  rw [tprod_macMahon_sinh_coeff n m, Finset.prod_one_add]
  have hterm : ∀ t ∈ (Finset.range m).powerset,
      coeff n (∏ j ∈ t, (C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧))) =
        (∏ j ∈ t, macMahonTerm (-2 : ℚ) (j + 1)) * C (coeff n (sinhSqNegFour ℚ ^ t.card)) := by
    intro t _
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_const, coeff_C_mul, ← map_sinhSqNegFour,
      ← map_pow, coeff_map]
  rw [map_sum, Finset.sum_congr rfl hterm, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _,
    map_sum, Finset.card_range]
  have hr_lhs : ∀ r ∈ Finset.range (m + 1),
      coeff m (∑ t ∈ (Finset.range m).powersetCard r,
        (∏ j ∈ t, macMahonTerm (-2 : ℚ) (j + 1)) * C (coeff n (sinhSqNegFour ℚ ^ t.card))) =
      (macMahonSeries ℚ (-2) r).coeff m * coeff n (sinhSqNegFour ℚ ^ r) := by
    intro r _
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2],
      ← Finset.sum_mul, mul_comm, coeff_C_mul, mul_comm, map_sum]
    congr 1; rw [coeff_macMahonSeries]
    refine Finset.sum_nbij (fun t ↦ t.map ⟨(· + 1), Nat.succ_injective⟩) ?_ ?_ ?_ ?_
    · intro t ht; obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
      refine Finset.mem_powersetCard.mpr ⟨fun k hk ↦ ?_, by rw [Finset.card_map, htc]⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk; have hjm := Finset.mem_range.mp (hts hj)
      rw [Finset.mem_Icc]; change 1 ≤ j + 1 ∧ j + 1 ≤ m; exact ⟨by omega, by omega⟩
    · intro _ _ _ _ h; exact Finset.map_injective ⟨(· + 1), Nat.succ_injective⟩ h
    · intro u hu; have hu' := Finset.mem_powersetCard.mp hu
      let t : Finset ℕ := u.preimage (· + 1) Nat.succ_injective.injOn
      have hmap : t.map ⟨(· + 1), Nat.succ_injective⟩ = u := by
        ext k; simp only [Finset.mem_map, t, Finset.mem_preimage, Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hk ↦ ?_⟩
        have hk1 := (Finset.mem_Icc.mp (hu'.1 hk)).1
        exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk1], Nat.sub_add_cancel hk1⟩
      refine ⟨t, Finset.mem_powersetCard.mpr ⟨fun j hj ↦ ?_,
        by rw [← Finset.card_map ⟨(· + 1), Nat.succ_injective⟩, hmap, hu'.2]⟩, hmap⟩
      have hj1 := Finset.mem_Icc.mp (hu'.1 (Finset.mem_preimage.mp hj))
      exact Finset.mem_range.mpr (by omega)
    · intro t _; rw [Finset.prod_map]; rfl
  rw [Finset.sum_congr rfl hr_lhs, map_sum]
  have hr_rhs : ∀ r ∈ Finset.range (n / 2 + 1),
      coeff m (C (coeff n (sinhSqNegFour ℚ ^ r)) * macMahonSeries ℚ (-2) r) =
        (macMahonSeries ℚ (-2) r).coeff m * coeff n (sinhSqNegFour ℚ ^ r) := fun r _ ↦ by
    rw [coeff_C_mul, mul_comm]
  rw [Finset.sum_congr rfl hr_rhs]
  let N := max (m + 1) (n / 2 + 1)
  have h1 : (∑ r ∈ Finset.range (m + 1),
      (macMahonSeries ℚ (-2) r).coeff m * coeff n (sinhSqNegFour ℚ ^ r)) =
      ∑ r ∈ Finset.range N, (macMahonSeries ℚ (-2) r).coeff m * coeff n (sinhSqNegFour ℚ ^ r) :=
    Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun r hr hnot ↦ by
      rw [Finset.mem_range] at hr hnot
      have hlt : (Finset.Icc 1 m).card < r := by rw [Nat.card_Icc]; omega
      rw [coeff_macMahonSeries, Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty, zero_mul]
  have h2 : (∑ r ∈ Finset.range (n / 2 + 1),
      (macMahonSeries ℚ (-2) r).coeff m * coeff n (sinhSqNegFour ℚ ^ r)) =
      ∑ r ∈ Finset.range N, (macMahonSeries ℚ (-2) r).coeff m * coeff n (sinhSqNegFour ℚ ^ r) :=
    Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun r hr hnot ↦ by
      rw [Finset.mem_range] at hr hnot
      have hdvd : (X : ℚ⟦X⟧) ^ (2 * r) ∣ sinhSqNegFour ℚ ^ r := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd X_sq_dvd_sinhSqNegFour r
      rw [X_pow_dvd_iff.mp hdvd n (by omega), mul_zero]
  exact h1.trans h2.symm

private lemma coeff_sinhSqNegFour_vals (k : ℕ) (hk : k ≤ 6) :
    coeff k (sinhSqNegFour ℚ) =
      if k = 2 then -4 else if k = 4 then -4 / 3 else if k = 6 then -8 / 45 else 0 := by
  rw [sinhSqNegFour_def, pow_two]
  have hmul : -(4 : ℚ⟦X⟧) * (sinh ℚ * sinh ℚ) = C (-4 : ℚ) * (sinh ℚ * sinh ℚ) := by
    rw [map_neg, map_ofNat]
  rw [hmul, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  (interval_cases k <;> simp [Finset.sum_range_succ, Nat.factorial]) <;> norm_num

private lemma coeff_sinhSqNegFour_sq_vals (k : ℕ) (hk : k ≤ 6) :
    coeff k (sinhSqNegFour ℚ ^ 2) =
      if k = 4 then 16 else if k = 6 then 32 / 3 else 0 := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  (interval_cases k <;> simp [Finset.sum_range_succ, coeff_sinhSqNegFour_vals]) <;> norm_num

private lemma coeff_sinhSqNegFour_cube_vals (k : ℕ) (hk : k ≤ 6) :
    coeff k (sinhSqNegFour ℚ ^ 3) = if k = 6 then -64 else 0 := by
  rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  (interval_cases k <;>
    simp [Finset.sum_range_succ, coeff_sinhSqNegFour_vals, coeff_sinhSqNegFour_sq_vals]); norm_num

private lemma coeff_dividedSinh_rat (k : ℕ) :
    coeff k (dividedSinh (ℚ⟦X⟧)) = C (if Even k then 1 / ((k + 1)! : ℚ) else 0) := by
  rw [← map_dividedSinh (C : ℚ →+* ℚ⟦X⟧), coeff_map, coeff_dividedSinh]; simp [apply_ite C]

private lemma coeff_omega_prod_small (k : ℕ) (hk : k ≤ 6) :
    coeff k (∏' j : ℕ, (1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧))) =
      if k = 0 then 1
      else if k = 2 then C (-4 : ℚ) * macMahonSeries ℚ (-2) 1
      else if k = 4 then
        C (-4 / 3 : ℚ) * macMahonSeries ℚ (-2) 1 + C (16 : ℚ) * macMahonSeries ℚ (-2) 2
      else if k = 6 then
        C (-8 / 45 : ℚ) * macMahonSeries ℚ (-2) 1 +
          C (32 / 3 : ℚ) * macMahonSeries ℚ (-2) 2 +
          C (-64 : ℚ) * macMahonSeries ℚ (-2) 3
      else 0 := by
  rw [coeff_tprod_sinhSqNegFour]
  interval_cases k <;>
    simp [Finset.sum_range_succ, coeff_sinhSqNegFour_vals, coeff_sinhSqNegFour_sq_vals,
      coeff_sinhSqNegFour_cube_vals, macMahonSeries_zero]

/-- Coefficient extraction connecting the $\sinh^2$ infinite product to `macMahonSeries`:
for every $n$, the $[Z^n]$-coefficient of
$\prod_{j \ge 1} \bigl(1 - 4 \frac{q^j}{(1 - q^j)^2} \sinh^2 Z\bigr)$ equals
$\sum_{r \le n/2} \bigl([Z^n](-4\sinh^2 Z)^r\bigr) U_r(-2, q)$. -/
theorem coeff_tprod_macMahon_sinh (n : ℕ) :
    coeff n (∏' j : ℕ, (1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * (-(4 : (ℚ⟦X⟧)⟦X⟧) *
        sinh (ℚ⟦X⟧) ^ 2))) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        C (coeff n ((-(4 : ℚ⟦X⟧) * sinh ℚ ^ 2) ^ r)) * macMahonSeries ℚ (-2) r :=
  coeff_tprod_sinhSqNegFour n

private lemma ramanujanOmegaSeries_eq_dividedSinh_mul_tprod_macMahon :
    ramanujanOmegaSeries ℚ =
      dividedSinh (ℚ⟦X⟧) *
        ∏' j : ℕ, (1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧)) := by
  rw [ramanujanOmegaSeries_eq_dividedSinh_mul_tprod_sinh]
  congr 1
  exact tprod_congr omega_factor_eq

private lemma coeff_omega_even_eq (k : ℕ) :
    C (1 / ((2 * k + 1)! : ℚ)) * ramanujanUSeries ℚ k =
      ∑ i ∈ Finset.range (2 * k + 1),
        C (if Even i then 1 / ((i + 1)! : ℚ) else 0) *
          coeff (2 * k - i) (∏' j : ℕ,
            (1 + C (macMahonTerm (-2 : ℚ) (j + 1)) * sinhSqNegFour (ℚ⟦X⟧))) := by
  have h := congrArg (coeff (2 * k)) ramanujanOmegaSeries_eq_dividedSinh_mul_tprod_macMahon
  rw [coeff_ramanujanOmegaSeries_two_mul, Algebra.algebraMap_self, RingHom.id_apply, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [coeff_dividedSinh_rat] using h

/-- Series relation for $U_1(-2, q)$ at $[Z^2]$ of $\Omega(Z)$:
$1 - 24\,U_1(-2, q) = U_2(q)$. -/
theorem macMahonSeries_neg_two_one_eq :
    1 - C (24 : ℚ) * macMahonSeries ℚ (-2) 1 = ramanujanUSeries ℚ 1 := by
  have h2 := coeff_omega_even_eq 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
  norm_num [Nat.factorial] at h2
  rw [← coeff_zero_eq_constantCoeff, coeff_omega_prod_small 0 (by decide),
    coeff_omega_prod_small 2 (by decide)] at h2
  norm_num at h2
  have hmul := congrArg (C (6 : ℚ) * ·) h2
  simp only [mul_add, mul_neg, ← mul_assoc, ← map_mul] at hmul
  norm_num at hmul
  linear_combination -hmul

/-- Series relation for $U_2(-2, q)$ at $[Z^4]$ of $\Omega(Z)$:
$1920\,U_2(-2, q) - 240\,U_1(-2, q) + 1 = U_4(q)$. -/
theorem macMahonSeries_neg_two_two_eq :
    C (1920 : ℚ) * macMahonSeries ℚ (-2) 2 - C (240 : ℚ) * macMahonSeries ℚ (-2) 1 + 1 =
      ramanujanUSeries ℚ 2 := by
  have h4 := coeff_omega_even_eq 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h4
  norm_num [Nat.factorial] at h4
  rw [← coeff_zero_eq_constantCoeff, coeff_omega_prod_small 0 (by decide),
    coeff_omega_prod_small 2 (by decide), coeff_omega_prod_small 4 (by decide)] at h4
  norm_num at h4
  have hmul := congrArg (C (120 : ℚ) * ·) h4
  simp only [mul_add, mul_neg, ← mul_assoc, ← map_mul] at hmul
  norm_num at hmul
  have hc1 : (C (160 : ℚ) + C (80 : ℚ)) * macMahonSeries ℚ (-2) 1 =
      C (240 : ℚ) * macMahonSeries ℚ (-2) 1 := by rw [← map_add]; norm_num
  linear_combination -hmul + hc1

/-- Series relation for $U_3(-2, q)$ at $[Z^6]$ of $\Omega(Z)$:
$-322560\,U_3(-2, q) + 67200\,U_2(-2, q) - 2184\,U_1(-2, q) + 1 = U_6(q)$. -/
theorem macMahonSeries_neg_two_three_eq :
    C (-322560 : ℚ) * macMahonSeries ℚ (-2) 3 + C (67200 : ℚ) * macMahonSeries ℚ (-2) 2 -
        C (2184 : ℚ) * macMahonSeries ℚ (-2) 1 + 1 =
      ramanujanUSeries ℚ 3 := by
  have h6 := coeff_omega_even_eq 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h6
  norm_num [Nat.factorial] at h6
  rw [← coeff_zero_eq_constantCoeff, coeff_omega_prod_small 0 (by decide),
    coeff_omega_prod_small 2 (by decide), coeff_omega_prod_small 4 (by decide),
    coeff_omega_prod_small 6 (by decide)] at h6
  norm_num at h6
  have hmul := congrArg (C (5040 : ℚ) * ·) h6
  simp only [mul_add, mul_neg, ← mul_assoc, ← map_mul] at hmul
  norm_num at hmul
  have hc1 : (C (896 : ℚ) + C (1120 : ℚ) + C (168 : ℚ)) * macMahonSeries ℚ (-2) 1 =
      C (2184 : ℚ) * macMahonSeries ℚ (-2) 1 := by rw [← map_add, ← map_add]; norm_num
  have hc2 : (C (53760 : ℚ) + C (13440 : ℚ)) * macMahonSeries ℚ (-2) 2 =
      C (67200 : ℚ) * macMahonSeries ℚ (-2) 2 := by rw [← map_add]; norm_num
  have hc3 : (C (-322560 : ℚ)) = -C (322560 : ℚ) := by rw [← map_neg]
  linear_combination -hmul + hc1 - hc2 + macMahonSeries ℚ (-2) 3 * hc3

private lemma coeff_macMahonSeries_rat (t n : ℕ) :
    (macMahonSeries ℚ (-2) t).coeff n = (macMahonCoeff (-2) t n : ℚ) := by
  have h := congrArg (coeff n) (map_macMahonSeries (Int.castRingHom ℚ) (-2) t)
  simpa [coeff_map, macMahonCoeff_def] using h.symm

private lemma coeff_X_mul_derivative_rat (f : ℚ⟦X⟧) (n : ℕ) :
    (X * derivative f).coeff n = (n : ℚ) * f.coeff n := by
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma coeff_eisensteinSeriesQ_rat {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (eisensteinSeriesQ ℚ m).coeff n =
      if n = 0 then 1
      else -(4 * (m : ℚ) / bernoulli (2 * m)) * (ArithmeticFunction.sigma (2 * m - 1) n : ℚ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, coeff_eisensteinSeriesQ_of_pos ℚ hm (Nat.pos_of_ne_zero hn)]
    simp

/-- Explicit divisor-sum formula for MacMahon's second series at $a = -2$:
$8\,MO(-2, 2; n) = \sigma_3(n) - (2n - 1)\,\sigma_1(n)$ for every $n \in \mathbb{N}$. -/
theorem eight_mul_macMahonCoeff_neg_two_two (n : ℕ) :
    8 * macMahonCoeff (-2) 2 n =
      (ArithmeticFunction.sigma 3 n : ℤ) -
        (2 * (n : ℤ) - 1) * (ArithmeticFunction.sigma 1 n : ℤ) := by
  have h := congrArg (coeff n) (macMahonSeries_neg_two_two_eq.trans ramanujanUSeries_two_eq)
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_macMahonSeries_rat,
    coeff_X_mul_derivative_rat, coeff_eisensteinSeriesQ_rat one_pos,
    coeff_eisensteinSeriesQ_rat two_pos] at h
  have h1 := congrArg (Int.cast : ℤ → ℚ) (coeff_macMahonSeries_neg_two_one n)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, CharP.cast_eq_zero, Int.cast_zero] at h h1
    rw [h1] at h
    have hz : macMahonCoeff (-2) 2 0 = 0 :=
      Int.cast_injective (α := ℚ) (by rw [Int.cast_zero]; linarith)
    simp [hz]
  · simp only [hn, ↓reduceIte, Int.cast_natCast] at h h1
    norm_num [bernoulli_two, bernoulli_four_val] at h
    rw [h1] at h
    refine Int.cast_injective (α := ℚ) ?_
    push_cast; linarith

/-- Explicit divisor-sum formula for MacMahon's third series at $a = -2$:
$1920\,MO(-2, 3; n) = 3\,\sigma_5(n) + (-30n + 50)\,\sigma_3(n) + (40n^2 - 100n + 37)\,\sigma_1(n)$
for every $n \in \mathbb{N}$. -/
theorem one_nine_two_zero_mul_macMahonCoeff_neg_two_three (n : ℕ) :
    1920 * macMahonCoeff (-2) 3 n =
      3 * (ArithmeticFunction.sigma 5 n : ℤ) +
        (-30 * (n : ℤ) + 50) * (ArithmeticFunction.sigma 3 n : ℤ) +
        (40 * (n : ℤ) ^ 2 - 100 * (n : ℤ) + 37) * (ArithmeticFunction.sigma 1 n : ℤ) := by
  have h := congrArg (coeff n) (macMahonSeries_neg_two_three_eq.trans ramanujanUSeries_three_eq)
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_macMahonSeries_rat,
    coeff_X_mul_derivative_rat, coeff_eisensteinSeriesQ_rat one_pos,
    coeff_eisensteinSeriesQ_rat two_pos, coeff_eisensteinSeriesQ_rat (by decide : 0 < 3)] at h
  have h1 := congrArg (Int.cast : ℤ → ℚ) (coeff_macMahonSeries_neg_two_one n)
  have h2 := congrArg (Int.cast : ℤ → ℚ) (eight_mul_macMahonCoeff_neg_two_two n)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, CharP.cast_eq_zero, Int.cast_zero, ArithmeticFunction.sigma_apply,
      Nat.divisors_zero, Finset.sum_empty] at h h1 h2
    push_cast at h2; rw [h1] at h
    have hz2 : (macMahonCoeff (-2) 2 0 : ℚ) = 0 := by linarith
    rw [hz2] at h
    have hz3 : macMahonCoeff (-2) 3 0 = 0 :=
      Int.cast_injective (α := ℚ) (by rw [Int.cast_zero]; linarith)
    simp [hz3]
  · simp only [hn, ↓reduceIte, Int.cast_natCast] at h h1 h2
    norm_num [bernoulli_two, bernoulli_four_val, bernoulli_six_val] at h
    push_cast at h2; rw [h1] at h
    refine Int.cast_injective (α := ℚ) ?_
    push_cast; linarith

end OmegaMacMahonBridge

section DivisorCancellationCongruences

private lemma two_mul_sum_divisors_eq {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    2 * ∑ d ∈ n.divisors, f d = ∑ d ∈ n.divisors, (f d + f (n / d)) := by
  rw [two_mul, Finset.sum_add_distrib]
  congr 1
  exact (Nat.sum_div_divisors n f).symm

private lemma modEq_zero_of_divisor_pair {p : ℕ} (c : ℤ) (a : ℤ) (n : ℕ)
    (r : ZMod p) (P : ZMod p → ZMod p)
    (hc : ∀ z : ZMod p, (c : ZMod p) * z = 0 → z = 0)
    (h2 : ∀ z : ZMod p, (2 : ZMod p) * z = 0 → z = 0)
    (hn : (n : ZMod p) = r)
    (hmul : (c : ZMod p) * (a : ZMod p) = ∑ d ∈ n.divisors, P (d : ZMod p))
    (hpair : ∀ x y : ZMod p, x * y = r → P x + P y = 0) :
    a ≡ 0 [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  refine hc _ ?_
  refine h2 _ ?_
  rw [hmul, two_mul_sum_divisors_eq]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  refine hpair (d : ZMod p) ((n / d : ℕ) : ZMod p) ?_
  rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn]

/-- Congruence $MO(-2, 2; 5N + 2) \equiv 0 \pmod 5$ for all $N \in \mathbb{N}$. -/
theorem macMahonCoeff_neg_two_two_five_mul_add_two (N : ℕ) :
    macMahonCoeff (-2) 2 (5 * N + 2) ≡ 0 [ZMOD 5] := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hn : ((5 * N + 2 : ℕ) : ZMod 5) = 2 := by push_cast; rw [h5, zero_mul, zero_add]
  have hn' : (5 : ZMod 5) * (N : ZMod 5) + 2 = 2 := by rw [h5, zero_mul, zero_add]
  refine modEq_zero_of_divisor_pair (p := 5) 8 (macMahonCoeff (-2) 2 (5 * N + 2))
    (5 * N + 2) 2 (fun x ↦ x ^ 3 - 3 * x) (by decide) (by decide) hn ?_ (by decide)
  have h := congrArg (Int.cast : ℤ → ZMod 5) (eight_mul_macMahonCoeff_neg_two_two (5 * N + 2))
  push_cast at h ⊢
  rw [h, hn', ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  push_cast
  simp only [pow_one]
  rw [show (2 * 2 - 1 : ZMod 5) = 3 by decide, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma macMahonCoeff_neg_two_three_seven_mul_add (N r : ℕ)
    (P : ZMod 7 → ZMod 7) (hr : ((7 * N + r : ℕ) : ZMod 7) = (r : ZMod 7))
    (hr' : (7 : ZMod 7) * (N : ZMod 7) + (r : ZMod 7) = (r : ZMod 7))
    (hpoly : ∀ x : ZMod 7,
      3 * x ^ 5 + (-30 * (r : ZMod 7) + 50) * x ^ 3 +
        (40 * (r : ZMod 7) ^ 2 - 100 * (r : ZMod 7) + 37) * x = P x)
    (hpair : ∀ x y : ZMod 7, x * y = (r : ZMod 7) → P x + P y = 0) :
    macMahonCoeff (-2) 3 (7 * N + r) ≡ 0 [ZMOD 7] := by
  refine modEq_zero_of_divisor_pair (p := 7) 1920 (macMahonCoeff (-2) 3 (7 * N + r))
    (7 * N + r) (r : ZMod 7) P (by decide) (by decide) hr ?_ hpair
  have h := congrArg (Int.cast : ℤ → ZMod 7)
    (one_nine_two_zero_mul_macMahonCoeff_neg_two_three (7 * N + r))
  push_cast at h ⊢
  rw [h, hr', ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply,
    ArithmeticFunction.sigma_apply]
  push_cast
  simp only [pow_one]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ hpoly (d : ZMod 7)

/-- Congruence $MO(-2, 3; 7N + 3) \equiv 0 \pmod 7$ for all $N \in \mathbb{N}$. -/
theorem macMahonCoeff_neg_two_three_seven_mul_add_three (N : ℕ) :
    macMahonCoeff (-2) 3 (7 * N + 3) ≡ 0 [ZMOD 7] := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  exact macMahonCoeff_neg_two_three_seven_mul_add N 3 (fun x ↦ 3 * x ^ 5 + 2 * x ^ 3 - x)
    (by push_cast; rw [h7, zero_mul, zero_add]) (by rw [h7, zero_mul, zero_add])
    (by decide) (by decide)

/-- Congruence $MO(-2, 3; 7N + 5) \equiv 0 \pmod 7$ for all $N \in \mathbb{N}$. -/
theorem macMahonCoeff_neg_two_three_seven_mul_add_five (N : ℕ) :
    macMahonCoeff (-2) 3 (7 * N + 5) ≡ 0 [ZMOD 7] := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  exact macMahonCoeff_neg_two_three_seven_mul_add N 5 (fun x ↦ 3 * x ^ 5 - 2 * x ^ 3 - 2 * x)
    (by push_cast; rw [h7, zero_mul, zero_add]) (by rw [h7, zero_mul, zero_add])
    (by decide) (by decide)

end DivisorCancellationCongruences

end Papers.arxiv_2411_11404
