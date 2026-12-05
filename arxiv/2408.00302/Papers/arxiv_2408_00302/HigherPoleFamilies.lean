module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Kumbhakar, "New and General Type
   Meromorphic $1$-forms on Curves", arXiv:2408.00302, https://arxiv.org/abs/2408.00302, DOI:
   https://doi.org/10.1080/00927872.2025.2569453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00302.RatFuncBridge
public import Papers.arxiv_2408_00302.Pullback
public import Papers.arxiv_2408_00302.EllipticHyperelliptic

import Mathlib.Data.Nat.Prime.Infinite

/-!
# Higher-Pole Families of New and General Type Meromorphic 1-Forms

This module formalizes Theorem 1.1 of *New and General Type
Meromorphic $1$-forms on Curves* (`arXiv:2408.00302`) under standard Lean axioms:

1. `P1ProdEngine` and `OddProdEngine`: explicit product-differential builders on `ℙ¹_C` and on
   odd-degree elliptic and hyperelliptic curve models `OddModel X g`, with exact local-order and
   zero/simple-pole/higher-pole support and cardinality formulas.
2. **Theorem 1.1 (`main_higher_poles_p1`, `main_higher_poles_oddModel`,
   `main_higher_poles_elliptic`, `main_higher_poles_hyperelliptic`, `main_higher_poles`)**:
   infinite families of new and general type meromorphic `1`-forms with `r` zeros, `n` simple
   poles, and `m` higher-order poles (`m ≥ 2`) on `ℙ¹`, elliptic curves, and hyperelliptic
   curves.

## Source correspondence

* `NGADE.tex` Theorem 1.1 (`\label{main-higher-poles}`, lines 116–118) and proof (lines 430–434).
-/

public section

noncomputable section

open CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section Helpers

private theorem infinite_of_forall_exists_kord_gt {C : Type*} [Field C] [IsAlgClosed C]
    [CharZero C] {X : RegularProperCurveCat C} (P₀ : Place C X.toScheme.functionField)
    (S : Set Ω[X.toScheme.functionField⁄C]) (hne : ∀ ω ∈ S, ω ≠ 0)
    (hex : ∀ B : ℕ, ∃ ω ∈ S, ∀ hω : ω ≠ 0, (B : ℤ) < -kord hω P₀) : S.Infinite := by
  classical
  by_contra hfin; rw [Set.not_infinite] at hfin
  let f : {ω // ω ∈ hfin.toFinset} → ℕ :=
    fun x ↦ (-kord (hne x.1 (hfin.mem_toFinset.mp x.2)) P₀).natAbs
  obtain ⟨ω, hmem, hgt⟩ := hex (hfin.toFinset.attach.sup f)
  let x : {ω // ω ∈ hfin.toFinset} := ⟨ω, hfin.mem_toFinset.mpr hmem⟩
  have hle : f x ≤ hfin.toFinset.attach.sup f := Finset.le_sup (f := f) (Finset.mem_attach _ x)
  have hgt' := hgt (hne ω hmem)
  change (-kord (hne ω (hfin.mem_toFinset.mp x.2)) P₀).natAbs ≤ _ at hle
  rw [kord_congr rfl _ (hne ω hmem) P₀] at hle; omega

private def freshSeq {C : Type*} [Field C] [CharZero C] (bad : Finset C) (k : ℕ) : C := by
  classical
  exact (((bad.preimage Nat.cast Nat.cast_injective.injOn).sup id + 1 + k : ℕ) : C)

private theorem freshSeq_injective {C : Type*} [Field C] [CharZero C] (bad : Finset C) :
    Function.Injective (freshSeq bad) := fun i j hij ↦ by
  unfold freshSeq at hij; have := Nat.cast_injective hij; omega

private theorem freshSeq_notMem {C : Type*} [Field C] [CharZero C] (bad : Finset C) (k : ℕ) :
    freshSeq bad k ∉ bad := by
  classical
  unfold freshSeq; intro hmem
  have hpre : (bad.preimage Nat.cast Nat.cast_injective.injOn).sup id + 1 + k ∈
      bad.preimage Nat.cast Nat.cast_injective.injOn := Finset.mem_preimage.mpr hmem
  have hle := Finset.le_sup (f := id) hpre
  change _ ≤ (bad.preimage Nat.cast Nat.cast_injective.injOn).sup id at hle
  simp only [id_eq] at hle; omega

private theorem exists_prime_pair_gt (N : ℕ) :
    ∃ p₁ p₂ : ℕ, N < p₁ ∧ p₁ < p₂ ∧ Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Odd p₁ ∧ Odd p₂ := by
  obtain ⟨p₁, _, hp₁⟩ := Nat.exists_infinite_primes (max N 2 + 1)
  obtain ⟨p₂, _, hp₂⟩ := Nat.exists_infinite_primes (p₁ + 1)
  exact ⟨p₁, p₂, by omega, by omega, hp₁, hp₂,
    hp₁.odd_of_ne_two (by omega), hp₂.odd_of_ne_two (by omega)⟩

private theorem card_fin_filter_Ico (N a b : ℕ) (ha : a ≤ b) (hb : b ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b)).card = b - a := by
  rw [← Finset.card_range (b - a)]
  refine Finset.card_bij (fun i _ ↦ i.1 - a)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_filter] at hi; omega))
    (fun i hi j hj _ ↦ by rw [Finset.mem_filter] at hi hj; exact Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨a + k, by have := Finset.mem_range.mp hk; omega⟩, ?_, by simp⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := Finset.mem_range.mp hk; omega

private theorem sum_fin_ite_lt {N : ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (v : ℤ)
    (g : Fin N → ℤ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1), if i.1 < b then v else g i) =
      ((b - a : ℕ) : ℤ) * v + ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ b ≤ i.1), g i := by
  classical
  rw [Finset.sum_ite, Finset.filter_filter, Finset.filter_filter, Finset.sum_const,
    card_fin_filter_Ico N a b hab hb, nsmul_eq_mul]
  congr 1; exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ by
    simp only [not_lt]; omega) fun _ _ ↦ rfl

private theorem sum_fin_ge_const {N : ℕ} (a : ℕ) (ha : a ≤ N) (v : ℤ) :
    (∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1), v) = ((N - a : ℕ) : ℤ) * v := by
  rw [Finset.sum_const, show Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1) =
    Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < N) from
      Finset.filter_congr fun i _ ↦ ⟨fun h ↦ ⟨h, i.isLt⟩, (·.1)⟩,
    card_fin_filter_Ico N a N ha le_rfl, nsmul_eq_mul]

private theorem sum_higherPoles_of_two_orders {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hcard : (higherPolesFinset hω).card = m)
    {S₀ : Place C X.toScheme.functionField} (hS₀ : S₀ ∈ higherPolesFinset hω) {w₁ w₂ : ℤ}
    (hk₀ : kord hω S₀ = -w₁) (hk_other : ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S = -w₂) :
    ∑ S ∈ higherPolesFinset hω, ((-kord hω S : ℤ) - 1) = (w₁ - 1) + ((m : ℤ) - 1) * (w₂ - 1) := by
  classical
  rw [← Finset.add_sum_erase _ _ hS₀, hk₀,
    Finset.sum_congr rfl (fun S hS ↦ show ((-kord hω S : ℤ) - 1) = w₂ - 1 from by
      rw [Finset.mem_erase] at hS; rw [hk_other S hS.2 hS.1]; ring),
    Finset.sum_const, Finset.card_erase_of_mem hS₀, hcard, nsmul_eq_mul,
    Int.ofNat_sub hm, Nat.cast_one]; ring

end Helpers

section P1ProdEngine

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private def p1ProdRatFunc {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) : RatFunc C :=
  ∏ i : Fin s, (RatFunc.X - RatFunc.C (c i)) ^ (d i)

private def p1ProdForm {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) :
    Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
  p1OfRatFunc (p1ProdRatFunc c d) • p1Dx C

omit [IsAlgClosed C] [CharZero C] in
private theorem p1ProdForm_ne_zero {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) :
    p1ProdForm c d ≠ 0 := by
  rw [p1ProdForm, ne_eq, p1OfRatFunc_smul_p1Dx_eq_zero_iff, p1ProdRatFunc]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    zpow_ne_zero (d i) (TauCeti.RatFunc.X_sub_C_ne_zero (c i))

private theorem kord_p1ProdForm_point_general [DecidableEq C] {s : ℕ} (c : Fin s → C)
    (d : Fin s → ℤ) (a : C) :
    kord (p1ProdForm_ne_zero c d) (p1Point a) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ c i = a), d i := by
  have hk := kord_smul_p1Dx_p1Point
    (show p1OfRatFunc (p1ProdRatFunc c d) • p1Dx C ≠ 0 from p1ProdForm_ne_zero c d) a
  change kord (p1ProdForm_ne_zero c d) (p1Point a) = _ at hk
  rw [hk, ← ord_p1OfRatFunc_p1Point a, show p1OfRatFunc (p1ProdRatFunc c d) =
      ∏ i : Fin s, (p1X C - algebraMap C _ (c i)) ^ (d i) by
      simp only [p1ProdRatFunc, p1OfRatFunc_prod, p1OfRatFunc_zpow, p1OfRatFunc_sub,
        p1OfRatFunc_X, p1OfRatFunc_C],
    (p1Point a).ord_prod Finset.univ fun i _ ↦ zpow_ne_zero _ (p1X_sub_C_ne_zero (c i)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Place.ord_zpow]; split_ifs with h
  · rw [h, ord_p1X_sub_C_p1Point, mul_one]
  · rw [ord_p1X_sub_C_p1Point_of_ne (Ne.symm h), mul_zero]

private theorem kord_p1ProdForm_point {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (i : Fin s) : kord (p1ProdForm_ne_zero c d) (p1Point (c i)) = d i := by
  classical
  rw [kord_p1ProdForm_point_general,
    show Finset.univ.filter (fun j : Fin s ↦ c j = c i) = {i} by ext j; simp [hc.eq_iff],
    Finset.sum_singleton]

private theorem kord_p1ProdForm_point_of_forall_ne {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ)
    {a : C} (ha : ∀ i, a ≠ c i) : kord (p1ProdForm_ne_zero c d) (p1Point a) = 0 := by
  classical
  rw [kord_p1ProdForm_point_general, Finset.filter_eq_empty_iff.mpr fun i _ h ↦ ha i h.symm,
    Finset.sum_empty]

private theorem kord_p1ProdForm_infty {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) : kord (p1ProdForm_ne_zero c d) (p1Infty C) = -(∑ i : Fin s, d i) - 2 := by
  classical
  set hω := p1ProdForm_ne_zero c d
  let F : Finset (Place C (projectiveLineCurve C).toScheme.functionField) :=
    insert (p1Infty C) (Finset.univ.image fun i : Fin s ↦ p1Point (c i))
  have hsupp : (kdiv hω).support ⊆ F := fun P hP ↦ by
    rw [WeilDivisor.mem_support_iff, coeff_kdiv] at hP
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · exact Finset.mem_insert_self _ _
    · by_cases ha : ∃ i, a = c i
      · obtain ⟨i, rfl⟩ := ha
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · push Not at ha; exact absurd (kord_p1ProdForm_point_of_forall_ne c d ha) hP
  have hdeg := degree_kdiv hω
  rw [genus_projectiveLineCurve, Divisor.degree_eq_sum_support,
    Finset.sum_subset hsupp (fun P _ hP ↦ by rw [Finsupp.notMem_support_iff.mp hP, zero_mul])]
    at hdeg
  have hdeg' : ∑ P ∈ F, kord hω P = -2 := by
    simp only [placeDegree_eq_one (projectiveLineCurve C), Nat.cast_one, mul_one,
      Nat.cast_zero, mul_zero, zero_sub] at hdeg
    convert hdeg using 2 with P; exact (coeff_kdiv hω P).symm
  have hnot : p1Infty C ∉ Finset.univ.image (fun i : Fin s ↦ p1Point (c i)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩; exact p1Point_ne_p1Infty (c i) hi
  rw [Finset.sum_insert hnot,
    Finset.sum_image (fun i _ j _ hij ↦ hc (p1Point_injective hij)),
    Finset.sum_congr rfl fun i _ ↦ kord_p1ProdForm_point hc d i] at hdeg'
  have hdeg'' : kord hω (p1Infty C) + ∑ i : Fin s, d i = -2 := hdeg'; omega

private theorem mem_p1ProdForm_iff {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (hsum : ∑ i : Fin s, d i = -2) (pred : ℤ → Prop) (h0 : ¬ pred 0)
    (P : Place C (projectiveLineCurve C).toScheme.functionField) :
    pred (kord (p1ProdForm_ne_zero c d) P) ↔ ∃ i : Fin s, P = p1Point (c i) ∧ pred (d i) := by
  constructor
  · intro hp; rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rw [kord_p1ProdForm_infty hc d, hsum] at hp; exact absurd (by simpa using hp) h0
    · by_cases ha : ∃ i, a = c i
      · obtain ⟨i, rfl⟩ := ha; rw [kord_p1ProdForm_point hc d i] at hp; exact ⟨i, rfl, hp⟩
      · push Not at ha; rw [kord_p1ProdForm_point_of_forall_ne c d ha] at hp; exact absurd hp h0
  · rintro ⟨i, rfl, hdi⟩; rwa [kord_p1ProdForm_point hc d i]

private theorem card_p1ProdForm_eq {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (hsum : ∑ i : Fin s, d i = -2)
    (S : Finset (Place C (projectiveLineCurve C).toScheme.functionField)) (pred : ℤ → Prop)
    [DecidablePred pred] (h0 : ¬ pred 0)
    (hS : ∀ P, P ∈ S ↔ pred (kord (p1ProdForm_ne_zero c d) P)) :
    S.card = (Finset.univ.filter (fun i : Fin s ↦ pred (d i))).card := by
  classical
  rw [show S = (Finset.univ.filter (fun i : Fin s ↦ pred (d i))).image (fun i ↦ p1Point (c i))
    from by
      ext P; rw [hS, mem_p1ProdForm_iff hc d hsum pred h0 P, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
      exact exists_congr fun _ ↦ and_comm,
    Finset.card_image_of_injective _ (fun _ _ h ↦ hc (p1Point_injective h))]

end P1ProdEngine

section OddProdEngine

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
variable {X : RegularProperCurveCat C} {g : ℕ}

private theorem kord_smul_unit {f : X.toScheme.functionField} (hf : f ≠ 0)
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) (P : Place C X.toScheme.functionField) :
    kord (smul_ne_zero hf hω) P = P.ord f + kord hω P := by
  let uf : X.toScheme.functionFieldˣ := Units.mk0 f hf
  rw [← coeff_kdiv, kdiv_congr (show f • ω = uf • ω from rfl) _ (smul_ne_zero uf.ne_zero hω),
    kdiv_smul hω uf, WeilDivisor.coeff_add, Divisor.coeff_principal, coeff_kdiv]; rfl

omit [IsAlgClosed C] [CharZero C] in
private theorem ord_x_sub_eq_zero_of_ord_eq_one (M : OddModel X g)
    {P : Place C X.toScheme.functionField} {a b : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hba : b ≠ a) :
    P.ord (M.x - algebraMap C X.toScheme.functionField b) = 0 := by
  by_contra h0
  have hd1 : (M.x - algebraMap C _ a) + -(M.x - algebraMap C _ b) =
      algebraMap C X.toScheme.functionField (b - a) := by simp only [map_sub]; ring
  have hle1 := P.min_ord_le_ord_add (f := M.x - algebraMap C _ a) (g := -(M.x - algebraMap C _ b))
    (hd1 ▸ (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hba))
  rw [hd1, P.ord_algebraMap, hPa, Place.ord_neg] at hle1
  have hd2 : -(M.x - algebraMap C _ a) + algebraMap C X.toScheme.functionField (b - a) =
      -(M.x - algebraMap C _ b) := by simp only [map_sub]; ring
  have hle2 := P.min_ord_le_ord_add (f := -(M.x - algebraMap C _ a))
    (g := algebraMap C _ (b - a)) (hd2 ▸ neg_ne_zero.mpr (M.x_sub_ne_zero b))
  rw [hd2, Place.ord_neg, Place.ord_neg, hPa, P.ord_algebraMap] at hle2; omega

private def oddProdCoeff (M : OddModel X g) {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) :
    X.toScheme.functionField :=
  (∏ i : Fin s, (M.x - algebraMap C X.toScheme.functionField (c i)) ^ (d i)) * M.y

private def oddProdForm (M : OddModel X g) {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) :
    Ω[X.toScheme.functionField⁄C] := oddProdCoeff M c d • D C X.toScheme.functionField M.x

omit [IsAlgClosed C] [CharZero C] in
private theorem oddProdCoeff_ne_zero (M : OddModel X g) {s : ℕ} (c : Fin s → C)
    (d : Fin s → ℤ) : oddProdCoeff M c d ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (M.x_sub_ne_zero (c i)))
    M.y_ne_zero

private theorem oddProdForm_ne_zero (M : OddModel X g) {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) :
    oddProdForm M c d ≠ 0 := smul_ne_zero (oddProdCoeff_ne_zero M c d) M.D_x_ne_zero

omit [IsAlgClosed C] [CharZero C] in
private theorem ord_oddProdCoeff (M : OddModel X g) {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ)
    (P : Place C X.toScheme.functionField) :
    P.ord (oddProdCoeff M c d) =
      (∑ i : Fin s, d i * P.ord (M.x - algebraMap C _ (c i))) + P.ord M.y := by
  rw [oddProdCoeff, P.ord_mul (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      zpow_ne_zero _ (M.x_sub_ne_zero (c i))) M.y_ne_zero,
    P.ord_prod Finset.univ fun i _ ↦ zpow_ne_zero _ (M.x_sub_ne_zero (c i))]
  simp only [Place.ord_zpow]

private theorem kord_oddProdForm_inftyPlace (M : OddModel X g) {s : ℕ} (c : Fin s → C)
    (d : Fin s → ℤ) : kord (oddProdForm_ne_zero M c d) M.inftyPlace =
      -2 * (∑ i : Fin s, d i) - 2 * (g : ℤ) - 4 := by
  rw [show kord (oddProdForm_ne_zero M c d) M.inftyPlace = _ from
      kord_smul_unit (oddProdCoeff_ne_zero M c d) M.D_x_ne_zero M.inftyPlace,
    ord_oddProdCoeff, M.kord_Dx_inftyPlace, M.ord_inftyPlace_y,
    show ∑ i : Fin s, d i * M.inftyPlace.ord (M.x - algebraMap C _ (c i)) =
      -2 * ∑ i : Fin s, d i by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [M.ord_inftyPlace_x_sub]; ring]
  ring

private theorem kord_oddProdForm_specialPlace [DecidableEq C] (M : OddModel X g) {s : ℕ}
    (c : Fin s → C) (d : Fin s → ℤ) (t : Fin (2 * g + 1)) :
    kord (oddProdForm_ne_zero M c d) (M.specialPlace t) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ c i = M.e t), 2 * d i) + 2 := by
  rw [show kord (oddProdForm_ne_zero M c d) (M.specialPlace t) = _ from
      kord_smul_unit (oddProdCoeff_ne_zero M c d) M.D_x_ne_zero (M.specialPlace t),
    ord_oddProdCoeff, M.kord_Dx_specialPlace t, M.ord_specialPlace_y t, Finset.sum_filter,
    show ∑ i : Fin s, d i * (M.specialPlace t).ord (M.x - algebraMap C _ (c i)) =
      ∑ i : Fin s, if c i = M.e t then 2 * d i else 0 from Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with heq
      · rw [heq, M.ord_specialPlace_x_sub_self t]; ring
      · rw [M.ord_specialPlace_x_sub_of_ne t (Ne.symm heq), mul_zero]]; ring

private theorem kord_oddProdForm_specialPlace_of_mem (M : OddModel X g) {s : ℕ} {c : Fin s → C}
    (hc : Function.Injective c) (d : Fin s → ℤ) {t : Fin (2 * g + 1)} {i : Fin s}
    (hi : c i = M.e t) : kord (oddProdForm_ne_zero M c d) (M.specialPlace t) = 2 * d i + 2 := by
  classical
  rw [kord_oddProdForm_specialPlace,
    show Finset.univ.filter (fun j : Fin s ↦ c j = M.e t) = {i} by ext j; simp [← hi, hc.eq_iff],
    Finset.sum_singleton]

private theorem kord_oddProdForm_ordinary [DecidableEq C] (M : OddModel X g) {s : ℕ}
    (c : Fin s → C) (d : Fin s → ℤ) {P : Place C X.toScheme.functionField} {a : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hy0 : P.ord M.y = 0) :
    kord (oddProdForm_ne_zero M c d) P =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ c i = a), d i := by
  rw [show kord (oddProdForm_ne_zero M c d) P = _ from
      kord_smul_unit (oddProdCoeff_ne_zero M c d) M.D_x_ne_zero P,
    ord_oddProdCoeff, M.kord_Dx_of_ord_x_sub_eq_one hPa, hy0, add_zero, add_zero,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with heq
  · rw [heq, hPa, mul_one]
  · rw [ord_x_sub_eq_zero_of_ord_eq_one M hPa heq, mul_zero]

private theorem exists_ordinaryPair_of_ne (M : OddModel X g) {a : C} (ha : ∀ t, a ≠ M.e t) :
    ∃ P : Place C X.toScheme.functionField, M.conjugatePlace P ≠ P ∧
      P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧
      (M.conjugatePlace P).ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧
      P.ord M.y = 0 ∧ (∀ Q : Place C X.toScheme.functionField,
        0 < Q.ord (M.x - algebraMap C X.toScheme.functionField a) →
          Q = P ∨ Q = M.conjugatePlace P) := by
  have hne : ∏ t : Fin (2 * g + 1), (a - M.e t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (ha t)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t : Fin (2 * g + 1), (a - M.e t)) two_pos
  obtain ⟨P, h1, h2, h3, -, -, h6, h7⟩ := M.exists_ordinaryPair
    (fun h0 ↦ hne (by rw [← hb, h0, zero_pow two_ne_zero])) hb
  exact ⟨P, h1, h2, h3, h6, h7⟩

private def ordinaryPairFinset (M : OddModel X g) (a : C) :
    Finset (Place C X.toScheme.functionField) := by
  classical
  exact if ha : ∀ t, a ≠ M.e t then
    let P := (exists_ordinaryPair_of_ne M ha).choose; {P, M.conjugatePlace P} else ∅

private theorem mem_ordinaryPairFinset_iff (M : OddModel X g) {a : C} (ha : ∀ t, a ≠ M.e t)
    (P : Place C X.toScheme.functionField) :
    P ∈ ordinaryPairFinset M a ↔ P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 := by
  classical
  dsimp only [ordinaryPairFinset]; split_ifs
  obtain ⟨-, h2, h3, -, h5⟩ := (exists_ordinaryPair_of_ne M ha).choose_spec
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun hm ↦ hm.elim (fun hm ↦ hm ▸ h2) (fun hm ↦ hm ▸ h3), fun hm ↦ h5 P (by omega)⟩

private theorem ordinaryPairFinset_card (M : OddModel X g) {a : C} (ha : ∀ t, a ≠ M.e t) :
    (ordinaryPairFinset M a).card = 2 := by
  classical
  dsimp only [ordinaryPairFinset]; split_ifs
  exact Finset.card_pair (exists_ordinaryPair_of_ne M ha).choose_spec.1.symm

private theorem ord_y_eq_zero_of_mem_ordinaryPairFinset (M : OddModel X g) {a : C}
    {P : Place C X.toScheme.functionField} (hP : P ∈ ordinaryPairFinset M a) : P.ord M.y = 0 := by
  classical
  dsimp only [ordinaryPairFinset] at hP; split_ifs at hP with h
  · obtain ⟨-, -, -, h4, -⟩ := (exists_ordinaryPair_of_ne M h).choose_spec
    exact (Finset.mem_insert.mp hP).elim (· ▸ h4)
      (fun hm ↦ by rw [Finset.mem_singleton.mp hm, M.ord_conjugatePlace_y, h4])
  · exact absurd hP (Finset.notMem_empty _)

private theorem ordinaryPairFinset_disjoint (M : OddModel X g) {a b : C} (hab : a ≠ b) :
    Disjoint (ordinaryPairFinset M a) (ordinaryPairFinset M b) := by
  classical
  rw [Finset.disjoint_left]; intro P hPa hPb
  by_cases ha : ∀ t, a ≠ M.e t
  · by_cases hb : ∀ t, b ≠ M.e t
    · have := ord_x_sub_eq_zero_of_ord_eq_one M ((mem_ordinaryPairFinset_iff M ha P).mp hPa)
        hab.symm
      rw [(mem_ordinaryPairFinset_iff M hb P).mp hPb] at this; omega
    · dsimp only [ordinaryPairFinset] at hPb; split_ifs at hPb; exact Finset.notMem_empty _ hPb
  · dsimp only [ordinaryPairFinset] at hPa; split_ifs at hPa; exact Finset.notMem_empty _ hPa

private theorem inftyPlace_notMem_ordinaryPairFinset (M : OddModel X g) (a : C) :
    M.inftyPlace ∉ ordinaryPairFinset M a := fun h ↦ by
  have := ord_y_eq_zero_of_mem_ordinaryPairFinset M h; rw [M.ord_inftyPlace_y] at this; omega

private theorem specialPlace_notMem_ordinaryPairFinset (M : OddModel X g) (t : Fin (2 * g + 1))
    (a : C) : M.specialPlace t ∉ ordinaryPairFinset M a := fun h ↦ by
  have := ord_y_eq_zero_of_mem_ordinaryPairFinset M h; rw [M.ord_specialPlace_y] at this; omega

private theorem mem_oddProdForm_iff (M : OddModel X g) {s : ℕ} {c : Fin s → C}
    (hc : Function.Injective c) (d : Fin s → ℤ) (pred : ℤ → Prop) (h0 : ¬ pred 0)
    (P : Place C X.toScheme.functionField) :
    pred (kord (oddProdForm_ne_zero M c d) P) ↔
      (P = M.inftyPlace ∧ pred (kord (oddProdForm_ne_zero M c d) M.inftyPlace)) ∨
        (∃ t : Fin (2 * g + 1),
          P = M.specialPlace t ∧ pred (kord (oddProdForm_ne_zero M c d) (M.specialPlace t))) ∨
        (∃ i : Fin s, (∀ t, c i ≠ M.e t) ∧ pred (d i) ∧ P ∈ ordinaryPairFinset M (c i)) := by
  classical
  constructor
  · intro hP; rcases M.place_trichotomy P with rfl | ⟨t, rfl⟩ | ⟨a, ha, hPa, hy0, -⟩
    · exact Or.inl ⟨rfl, hP⟩
    · exact Or.inr (Or.inl ⟨t, rfl, hP⟩)
    · rw [kord_oddProdForm_ordinary M c d hPa hy0] at hP
      by_cases hmem : ∃ i, c i = a
      · obtain ⟨i, rfl⟩ := hmem
        rw [show Finset.univ.filter (fun j : Fin s ↦ c j = c i) = {i} by
          ext j; simp [hc.eq_iff], Finset.sum_singleton] at hP
        exact Or.inr (Or.inr ⟨i, ha, hP, (mem_ordinaryPairFinset_iff M ha P).mpr hPa⟩)
      · push Not at hmem
        rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ hmem i, Finset.sum_empty] at hP
        exact absurd hP h0
  · rintro (⟨rfl, hp⟩ | ⟨t, rfl, ht⟩ | ⟨i, ha, hdi, hPi⟩)
    · exact hp
    · exact ht
    · have hk := kord_oddProdForm_ordinary M c d ((mem_ordinaryPairFinset_iff M ha P).mp hPi)
        (ord_y_eq_zero_of_mem_ordinaryPairFinset M hPi)
      rw [show Finset.univ.filter (fun j : Fin s ↦ c j = c i) = {i} by
        ext j; simp [hc.eq_iff], Finset.sum_singleton] at hk; rwa [hk]

private theorem card_oddProdForm_eq [DecidableEq C] (M : OddModel X g) {s : ℕ}
    {c : Fin s → C} (hc : Function.Injective c) (d : Fin s → ℤ)
    (S : Finset (Place C X.toScheme.functionField)) (pred : ℤ → Prop) [DecidablePred pred]
    (h0 : ¬ pred 0) (hS : ∀ P, P ∈ S ↔ pred (kord (oddProdForm_ne_zero M c d) P)) :
    S.card =
      (if pred (kord (oddProdForm_ne_zero M c d) M.inftyPlace) then 1 else 0) +
        (Finset.univ.filter (fun t : Fin (2 * g + 1) ↦
          pred (kord (oddProdForm_ne_zero M c d) (M.specialPlace t)))).card +
        2 * (Finset.univ.filter (fun i : Fin s ↦ (∀ t, c i ≠ M.e t) ∧ pred (d i))).card := by
  classical
  set hω := oddProdForm_ne_zero M c d
  let S₁ : Finset (Place C X.toScheme.functionField) :=
    if pred (kord hω M.inftyPlace) then {M.inftyPlace} else ∅
  let S₂ := (Finset.univ.filter (fun t : Fin (2 * g + 1) ↦
    pred (kord hω (M.specialPlace t)))).image M.specialPlace
  let S₃ := (Finset.univ.filter (fun i : Fin s ↦
    (∀ t, c i ≠ M.e t) ∧ pred (d i))).biUnion (fun i ↦ ordinaryPairFinset M (c i))
  have heq : S = S₁ ∪ (S₂ ∪ S₃) := by
    ext P; rw [hS, mem_oddProdForm_iff M hc d pred h0 P]
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨rfl, hp⟩ | ⟨t, rfl, ht⟩ | ⟨i, ha, hdi, hPi⟩
      · exact Or.inl (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; simp)
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, ⟨ha, hdi⟩, hPi⟩)
    · rcases h with hinf | ⟨t, ht, rfl⟩ | ⟨i, ⟨ha, hdi⟩, hPi⟩
      · split_ifs at hinf with hp
        · exact Or.inl ⟨Finset.mem_singleton.mp hinf, hp⟩
        · exact absurd hinf (Finset.notMem_empty _)
      · exact Or.inr (Or.inl ⟨t, rfl, ht⟩)
      · exact Or.inr (Or.inr ⟨i, ha, hdi, hPi⟩)
  have hd1 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_left.mpr fun P h1 h2 ↦ by
    dsimp only [S₁] at h1; split_ifs at h1
    · rw [Finset.mem_singleton.mp h1] at h2; rcases Finset.mem_union.mp h2 with hsp | hord
      · obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hsp; exact M.specialPlace_ne_inftyPlace t ht
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hord
        exact inftyPlace_notMem_ordinaryPairFinset M (c i) hi
    · exact Finset.notMem_empty _ h1
  have hd2 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun P h1 h2 ↦ by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h2
    exact specialPlace_notMem_ordinaryPairFinset M t (c i) hi
  rw [heq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_image_of_injective _ M.specialPlace_injective,
    Finset.card_biUnion (fun i _ j _ hij ↦ ordinaryPairFinset_disjoint M (hc.ne hij)),
    Finset.sum_congr rfl (fun i hi ↦ show (ordinaryPairFinset M (c i)).card = 2 from
      ordinaryPairFinset_card M (Finset.mem_filter.mp hi).2.1),
    Finset.sum_const, smul_eq_mul]
  dsimp only [S₁]; split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> ring

end OddProdEngine

section TheoremMainHigherPoles

/-- Theorem 1.1 on `ℙ¹_C` (`NGADE.tex:116–118`). -/
theorem main_higher_poles_p1 {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {r n m : ℕ} (hr : 0 < r) (hm : 2 ≤ m) (hn0 : n = 0 → (m : ℤ) - r ≥ 2) :
    {ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] |
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧ (zerosFinset hω).card = r ∧
        (simplePolesFinset hω).card = n ∧ (higherPolesFinset hω).card = m}.Infinite := by
  classical
  refine infinite_of_forall_exists_kord_gt (p1Point (0 : C)) _ (fun _ ⟨hω, _⟩ ↦ hω) fun B ↦ ?_
  obtain ⟨p₁, p₂, hp₁_gt, hp₂_gt, hp₁, hp₂, -, -⟩ := exists_prime_pair_gt (max (r + n + m) B)
  let w₁ : ℤ := (p₂ : ℤ) + 1; let w₂ : ℤ := (p₁ : ℤ) + 1
  obtain ⟨u₁, hu₁⟩ :
      ∃ u₁ : ℤ, u₁ = w₁ + ((m : ℤ) - 1) * w₂ + (n : ℤ) - (r : ℤ) - 1 := ⟨_, rfl⟩
  have hw₂_gt : (r + n + m : ℤ) + 1 < w₂ := by dsimp [w₂]; omega
  have hw₁_gt : w₂ < w₁ := by dsimp [w₁, w₂]; omega
  have hu₁_pos : 0 < u₁ := by
    have := le_mul_of_one_le_left (show 0 ≤ w₂ by omega) (show (1 : ℤ) ≤ (m : ℤ) - 1 by omega)
    rw [hu₁]; omega
  have hu₁_hn0 : n = 0 → (w₁ - 1) + ((m : ℤ) - 1) * (w₂ - 1) ≤ u₁ := fun hnz ↦ by
    have := hn0 hnz
    have : (w₁ - 1) + ((m : ℤ) - 1) * (w₂ - 1) = w₁ + ((m : ℤ) - 1) * w₂ - m := by ring
    rw [hu₁]; omega
  let c : Fin (m + n + r) → C := fun i ↦ if i.1 = 0 then 0 else freshSeq {0} (i.1 - 1)
  let d : Fin (m + n + r) → ℤ := fun i ↦ if i.1 < 1 then -w₁ else if i.1 < m then -w₂
    else if i.1 < m + n then -1 else if i.1 < m + n + 1 then u₁ else 1
  have hc : Function.Injective c := fun i j h ↦ by
    dsimp [c] at h; split_ifs at h with hi hj hj
    · exact Fin.ext (by omega)
    · exact absurd h.symm (by simpa using freshSeq_notMem ({0} : Finset C) (j.1 - 1))
    · exact absurd h (by simpa using freshSeq_notMem ({0} : Finset C) (i.1 - 1))
    · exact Fin.ext (by have := freshSeq_injective ({0} : Finset C) h; omega)
  have hd_sum : ∑ i : Fin (m + n + r), d i = -2 := by
    rw [show (∑ i : Fin (m + n + r), d i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n + r) ↦ 0 ≤ i.1), d i by simp]
    dsimp only [d]
    rw [sum_fin_ite_lt (by omega) (by omega), sum_fin_ite_lt (by omega) (by omega),
      sum_fin_ite_lt (by omega) (by omega), sum_fin_ite_lt (by omega) (by omega),
      sum_fin_ge_const (m + n + 1) (by omega), Int.ofNat_sub (by omega : 1 ≤ m),
      show m + n - m = n by omega, show m + n + r - (m + n + 1) = r - 1 by omega,
      Int.ofNat_sub hr, hu₁]
    simp only [Nat.sub_zero, Nat.add_sub_cancel_left]; push_cast; ring
  clear hu₁
  let hω := p1ProdForm_ne_zero c d
  have hcard_fn {S : Finset (Place C (projectiveLineCurve C).toScheme.functionField)}
      (pred : ℤ → Prop) [DecidablePred pred] (a b : ℕ)
      (hS : ∀ P, P ∈ S ↔ pred (kord hω P)) (h0 : ¬ pred 0) (ha : a ≤ b) (hb : b ≤ m + n + r)
      (hiff : ∀ i : Fin (m + n + r), pred (d i) ↔ a ≤ i.1 ∧ i.1 < b) : S.card = b - a := by
    rw [card_p1ProdForm_eq hc d hd_sum S pred h0 hS, Finset.filter_congr fun i _ ↦ hiff i,
      card_fin_filter_Ico _ a b ha hb]
  have hr_card : (zerosFinset hω).card = r := by
    rw [hcard_fn (0 < ·) (m + n) (m + n + r) (mem_zerosFinset_iff hω) (by omega)
      (by omega) le_rfl fun i ↦ by have := i.isLt; dsimp [d]; split_ifs <;> omega]; omega
  have hn_card : (simplePolesFinset hω).card = n := by
    rw [hcard_fn (· = -1) m (m + n) (mem_simplePolesFinset_iff hω) (by omega) (by omega)
      (by omega) fun i ↦ (by have := i.isLt; dsimp [d]; split_ifs <;>
        first | (rw [false_iff]; omega) | omega)]; omega
  have hm_card : (higherPolesFinset hω).card = m :=
    hcard_fn (· ≤ -2) 0 m (mem_higherPolesFinset_iff hω) (by omega) (Nat.zero_le m)
      (by omega) fun i ↦ by have := i.isLt; dsimp [d]; split_ifs <;> omega
  let S₀ := p1Point (c ⟨0, by omega⟩)
  have hS₀_kord : kord hω S₀ = -w₁ := by rw [kord_p1ProdForm_point hc d]; dsimp [d]
  have hS₀_mem : S₀ ∈ higherPolesFinset hω := (mem_higherPolesFinset_iff hω S₀).mpr (by omega)
  have hS_other : ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S = -w₂ := fun S hS hne ↦ by
    obtain ⟨i, rfl, hi⟩ := (mem_p1ProdForm_iff hc d hd_sum (· ≤ -2) (by omega) S).mp
      ((mem_higherPolesFinset_iff hω S).mp hS)
    have hi0 : i.1 ≠ 0 := fun h0 ↦ hne (congrArg (fun j ↦ p1Point (c j)) (Fin.ext h0))
    rw [kord_p1ProdForm_point hc d i]; dsimp only [d] at hi ⊢; split_ifs at hi ⊢ <;> omega
  have hS_hw (K : ℕ) (hK : K ≤ r + n + m) : ∀ S ∈ higherPolesFinset hω,
      Nat.Prime (-kord hω S - 1).natAbs ∧ (-kord hω S - 1).natAbs ∈ hurwitzSet K := fun S hS ↦ by
    by_cases h : S = S₀
    · rw [h, hS₀_kord, show (-(-w₁) - 1).natAbs = p₂ by dsimp [w₁]; omega]
      exact ⟨hp₂, prime_mem_hurwitzSet_of_lt hp₂ (by omega)⟩
    · rw [hS_other S hS h, show (-(-w₂) - 1).natAbs = p₁ by dsimp [w₂]; omega]
      exact ⟨hp₁, prime_mem_hurwitzSet_of_lt hp₁ (by omega)⟩
  have hnew_gen : IsNew (p1ProdForm c d) ∧ IsGeneralType (p1ProdForm c d) := by
    by_cases hnz : n = 0
    · refine isNew_and_isGeneralType_of_no_simplePoles hω (by omega)
        (Finset.card_eq_zero.mp (hn_card.trans hnz)) (by omega)
        (hS_hw _ (by rw [genus_projectiveLineCurve, hr_card, hm_card]; omega))
        ⟨S₀, hS₀_mem, fun S hS hne ↦ by rw [hS_other S hS hne, hS₀_kord]; omega⟩ ?_
      have hdu₁ : d ⟨m + n, by omega⟩ = u₁ := by dsimp only [d]; split_ifs <;> omega
      refine ⟨p1Point (c ⟨m + n, by omega⟩), (mem_zerosFinset_iff hω _).mpr
          (by rw [kord_p1ProdForm_point hc d, hdu₁]; exact hu₁_pos), ?_⟩
      rw [kord_p1ProdForm_point hc d, hdu₁,
        sum_higherPoles_of_two_orders hω (by omega) hm_card hS₀_mem hS₀_kord hS_other]
      exact hu₁_hn0 hnz
    · exact isNew_and_isGeneralType_of_simplePoles_nonempty hω (by omega) (by omega) (by omega)
        (fun S hS ↦ (hS_hw _ (by rw [genus_projectiveLineCurve, hr_card, hn_card]; omega) S hS).2)
        ⟨S₀, hS₀_mem, fun S hS hne ↦ by rw [hS_other S hS hne, hS₀_kord]; omega⟩
  refine ⟨p1ProdForm c d, ⟨hω, hnew_gen.1, hnew_gen.2, hr_card, hn_card, hm_card⟩, fun hω' ↦ ?_⟩
  rw [kord_congr rfl hω' hω, show (0 : C) = c ⟨0, by omega⟩ by simp [c], hS₀_kord]
  dsimp [w₁]; omega

/-- Theorem 1.1 on any odd-degree curve model `OddModel X g`
(`NGADE.tex:116–118`). -/
theorem main_higher_poles_oddModel {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g) {r n m : ℕ}
    (hr : 0 < r) (hn : Even n) (hm : 2 ≤ m) (hn0 : n = 0 → (m : ℤ) - r ≥ 2 - 2 * (g : ℤ)) :
    {ω : Ω[X.toScheme.functionField⁄C] |
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧ (zerosFinset hω).card = r ∧
        (simplePolesFinset hω).card = n ∧ (higherPolesFinset hω).card = m}.Infinite := by
  classical
  have hg := M.hg; let k_n := n / 2; have hkn : n = 2 * k_n := by obtain ⟨k, rfl⟩ := hn; omega
  let r_m := if m % 2 = 1 then 1 else 2; let q_m := (m - r_m) / 2
  have hrm_eq : 2 * q_m + r_m = m := by dsimp [r_m, q_m]; split_ifs <;> omega
  have hrm_val : r_m = 1 ∨ r_m = 2 := by dsimp [r_m]; split_ifs <;> omega
  let r_r := if r % 2 = 1 then 1 else 2; let q_r := (r - r_r) / 2
  have hrr_eq : 2 * q_r + r_r = r := by dsimp [r_r, q_r]; split_ifs <;> omega
  have hrr_val : r_r = 1 ∨ r_r = 2 := by dsimp [r_r]; split_ifs <;> omega
  refine infinite_of_forall_exists_kord_gt (M.specialPlace ⟨0, by omega⟩) _
    (fun _ ⟨hω, _⟩ ↦ hω) fun B ↦ ?_
  obtain ⟨p₁, p₂, hp₁_gt, hp₂_gt, hp₁, hp₂, hp₁_odd, hp₂_odd⟩ :=
    exists_prime_pair_gt (max (2 * g + r + n + m) B)
  obtain ⟨k₁, hk₁⟩ := hp₁_odd; obtain ⟨k₂, hk₂⟩ := hp₂_odd
  let w₁ : ℤ := 2 * (k₂ : ℤ) + 2; let w₂ : ℤ := 2 * (k₁ : ℤ) + 2
  have hk_lt : k₁ < k₂ := by omega
  have hk₁_pos : 1 ≤ k₁ := by omega
  let N := (2 * g + 1) + q_m + k_n + q_r; let bad : Finset C := Finset.univ.image M.e
  let c : Fin N → C := fun i ↦
    if hi : i.1 < 2 * g + 1 then M.e ⟨i.1, hi⟩ else freshSeq bad (i.1 - (2 * g + 1))
  have hc : Function.Injective c := fun i j h ↦ by
    dsimp [c] at h; split_ifs at h with hi hj hj
    · exact Fin.ext (by simpa using congrArg Fin.val (M.he h))
    · exact absurd (h ▸ Finset.mem_image_of_mem M.e (Finset.mem_univ _)) (freshSeq_notMem bad _)
    · exact absurd (h.symm ▸ Finset.mem_image_of_mem M.e (Finset.mem_univ _))
        (freshSeq_notMem bad _)
    · exact Fin.ext (by have := freshSeq_injective bad h; omega)
  have hc_sp (t : Fin (2 * g + 1)) : c ⟨t.1, by omega⟩ = M.e t := by
    dsimp [c]; split_ifs <;> [rfl; exact absurd t.isLt ‹_›]
  have hc_ord (i : Fin N) : (∀ t, c i ≠ M.e t) ↔ 2 * g + 1 ≤ i.1 := by
    dsimp [c]; split_ifs with hi
    · exact ⟨fun h ↦ absurd rfl (h ⟨i.1, hi⟩), fun h ↦ absurd h (by omega)⟩
    · exact ⟨fun _ ↦ by omega, fun _ t h ↦
        freshSeq_notMem bad _ (h ▸ Finset.mem_image_of_mem M.e (Finset.mem_univ t))⟩
  let d : Fin N → ℤ := fun i ↦ if i.1 < 1 then -((k₂ : ℤ) + 2)
    else if i.1 < 2 then (if r_m = 2 then -((k₁ : ℤ) + 2) else -1)
    else if i.1 < 3 then (if r_r = 2 then 0 else -1) else if i.1 < 2 * g + 1 then -1
    else if i.1 < 2 * g + 1 + q_m then -w₂ else if i.1 < 2 * g + 1 + q_m + k_n then -1 else 1
  let hω := oddProdForm_ne_zero M c d
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℤ,
      u₁ = w₁ + ((m : ℤ) - 1) * w₂ + (n : ℤ) + 2 * (g : ℤ) - (r : ℤ) - (r_r : ℤ) := ⟨_, rfl⟩
  have hu₁_pos : 0 < u₁ := by
    have hmw : (2 * (k₁ : ℤ) + 2) ≤ ((m : ℤ) - 1) * (2 * (k₁ : ℤ) + 2) :=
      le_mul_of_one_le_left (by omega) (by omega)
    rw [hu₁]; dsimp only [w₁, w₂]; omega
  have hu₁_hn0 : n = 0 → (w₁ - 1) + ((m : ℤ) - 1) * (w₂ - 1) ≤ u₁ := fun hnz ↦ by
    have := hn0 hnz
    have : (w₁ - 1) + ((m : ℤ) - 1) * (w₂ - 1) = w₁ + ((m : ℤ) - 1) * w₂ - m := by ring
    rw [hu₁]; rcases hrr_val with hrr | hrr <;> omega
  have hm_z : (m : ℤ) = 2 * q_m + r_m := by exact_mod_cast hrm_eq.symm
  have hr_z : (r : ℤ) = 2 * q_r + r_r := by exact_mod_cast hrr_eq.symm
  have hn_z : (n : ℤ) = 2 * k_n := by exact_mod_cast hkn
  have hk_inf : kord hω M.inftyPlace = u₁ := by
    rw [kord_oddProdForm_inftyPlace, show (∑ i : Fin N, d i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 ≤ i.1), d i by simp]
    dsimp only [d]
    rw [sum_fin_ite_lt (by omega) (by omega), sum_fin_ite_lt (by omega) (by omega),
      sum_fin_ite_lt (by omega) (by omega), sum_fin_ite_lt (by omega) (by omega),
      sum_fin_ite_lt (by omega) (by omega), sum_fin_ite_lt (by omega) (by omega),
      sum_fin_ge_const (2 * g + 1 + q_m + k_n) (by omega),
      show 2 * g + 1 - 3 = 2 * g - 2 by omega, Int.ofNat_sub (by omega : 2 ≤ 2 * g),
      show N - (2 * g + 1 + q_m + k_n) = q_r by dsimp [N]; omega]
    simp only [show (2 : ℕ) - 1 = 1 by rfl, Nat.add_sub_cancel_left]
    rcases hrm_val with hrm | hrm <;> rcases hrr_val with hrr | hrr <;>
      (rw [hu₁, hm_z, hr_z, hn_z]; simp only [hrm, hrr]; norm_num; dsimp only [w₁, w₂]; ring)
  clear hu₁
  have hd_ord {i : Fin N} (hi : 2 * g + 1 ≤ i.1) : d i = if i.1 < 2 * g + 1 + q_m then -w₂
      else if i.1 < 2 * g + 1 + q_m + k_n then -1 else 1 := by
    dsimp only [d]; iterate 4 rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hk_sp (t : Fin (2 * g + 1)) : kord hω (M.specialPlace t) =
      if t.1 = 0 then -w₁ else if t.1 = 1 then (if r_m = 2 then -w₂ else 0)
      else if t.1 = 2 then (if r_r = 2 then 2 else 0) else 0 := by
    rw [kord_oddProdForm_specialPlace_of_mem M hc d (hc_sp t)]; dsimp only [d, w₁, w₂]
    by_cases h0 : t.1 = 0; · simp [h0]; ring
    by_cases h1 : t.1 = 1; · simp [h1]; split_ifs <;> ring
    by_cases h2 : t.1 = 2; · simp [h2]; split_ifs <;> ring
    simp [show ¬ t.1 < 1 by omega, show ¬ t.1 < 2 by omega, show ¬ t.1 < 3 by omega,
      t.isLt, h0, h1, h2]
  have hord_card (pred : ℤ → Prop) [DecidablePred pred] (a b : ℕ) (ha : 2 * g + 1 ≤ a)
      (hab : a ≤ b) (hb : b ≤ N) (hiff : ∀ i : Fin N, 2 * g + 1 ≤ i.1 →
        (pred (d i) ↔ a ≤ i.1 ∧ i.1 < b)) :
      (Finset.univ.filter (fun i : Fin N ↦ (∀ t, c i ≠ M.e t) ∧ pred (d i))).card = b - a := by
    rw [show Finset.univ.filter (fun i : Fin N ↦ (∀ t, c i ≠ M.e t) ∧ pred (d i)) =
        Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b) from Finset.filter_congr
      fun i _ ↦ by rw [hc_ord i]; exact ⟨fun ⟨h1, h2⟩ ↦ (hiff i h1).mp h2,
        fun h ↦ ⟨by omega, (hiff i (by omega)).mpr h⟩⟩, card_fin_filter_Ico _ a b hab hb]
  have hr_card : (zerosFinset hω).card = r := by
    rw [card_oddProdForm_eq M hc d _ (0 < ·) (by omega) (mem_zerosFinset_iff hω), hk_inf,
      ite_eq_left_iff.mpr fun h ↦ absurd hu₁_pos h,
      hord_card (0 < ·) (2 * g + 1 + q_m + k_n) N (by omega) (by omega) le_rfl
        fun i hi ↦ by have := i.isLt; rw [hd_ord hi]; split_ifs <;> omega,
      show Finset.univ.filter (fun t : Fin (2 * g + 1) ↦ 0 < kord hω (M.specialPlace t)) =
        if r_r = 2 then {⟨2, by omega⟩} else ∅ from by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk_sp t]
        split_ifs <;> simp only [Finset.mem_singleton, Finset.notMem_empty, Fin.ext_iff,
          lt_self_iff_false, iff_false, false_iff] <;> omega]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
  have hn_card : (simplePolesFinset hω).card = n := by
    rw [card_oddProdForm_eq M hc d _ (· = -1) (by omega) (mem_simplePolesFinset_iff hω), hk_inf,
      ite_eq_right_iff.mpr fun h ↦ by omega, Finset.filter_eq_empty_iff.mpr (fun t _ ↦ by
        rw [hk_sp t]; split_ifs <;> first | exact not_false | omega),
      hord_card (· = -1) (2 * g + 1 + q_m) (2 * g + 1 + q_m + k_n) (by omega) (by omega)
        (by omega) fun i hi ↦ (by rw [hd_ord hi]; split_ifs <;>
          first | (rw [false_iff]; omega) | omega)]
    simp only [Finset.card_empty]; omega
  have hm_card : (higherPolesFinset hω).card = m := by
    rw [card_oddProdForm_eq M hc d _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω), hk_inf,
      ite_eq_right_iff.mpr fun h ↦ by omega,
      hord_card (· ≤ -2) (2 * g + 1) (2 * g + 1 + q_m) (by omega) (by omega) (by omega)
        fun i hi ↦ by rw [hd_ord hi]; split_ifs <;> omega,
      show Finset.univ.filter (fun t : Fin (2 * g + 1) ↦ kord hω (M.specialPlace t) ≤ -2) =
        if r_m = 2 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨0, by omega⟩} from by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk_sp t]
        split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> omega]
    split_ifs <;> [rw [Finset.card_pair (by simp [Fin.ext_iff])]; rw [Finset.card_singleton]]
    all_goals omega
  let S₀ := M.specialPlace ⟨0, by omega⟩
  have hS₀_kord : kord hω S₀ = -w₁ := by rw [hk_sp]; simp
  have hS₀_mem : S₀ ∈ higherPolesFinset hω := (mem_higherPolesFinset_iff hω S₀).mpr (by omega)
  have hS_other : ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S = -w₂ := fun S hS hne ↦ by
    rcases (mem_oddProdForm_iff M hc d (· ≤ -2) (by omega) S).mp
        ((mem_higherPolesFinset_iff hω S).mp hS) with
      ⟨rfl, h⟩ | ⟨t, rfl, ht⟩ | ⟨i, ha, hdi, hPi⟩
    · rw [hk_inf] at h; omega
    · have ht0 : t.1 ≠ 0 := fun h0 ↦ hne (congrArg M.specialPlace (Fin.ext h0))
      rw [hk_sp t] at ht ⊢; split_ifs at ht ⊢ <;> omega
    · have hk := kord_oddProdForm_ordinary M c d ((mem_ordinaryPairFinset_iff M ha S).mp hPi)
        (ord_y_eq_zero_of_mem_ordinaryPairFinset M hPi)
      rw [show Finset.univ.filter (fun j : Fin N ↦ c j = c i) = {i} by
        ext j; simp [hc.eq_iff], Finset.sum_singleton] at hk
      rw [hc_ord i] at ha; rw [hk]; rw [hd_ord ha] at hdi ⊢; split_ifs at hdi ⊢ <;> omega
  have hS_hw (K : ℕ) (hK : K ≤ 2 * g + r + n + m) : ∀ S ∈ higherPolesFinset hω,
      Nat.Prime (-kord hω S - 1).natAbs ∧ (-kord hω S - 1).natAbs ∈ hurwitzSet K := fun S hS ↦ by
    by_cases h : S = S₀
    · rw [h, hS₀_kord, show (-(-w₁) - 1).natAbs = p₂ by dsimp [w₁]; omega]
      exact ⟨hp₂, prime_mem_hurwitzSet_of_lt hp₂ (by omega)⟩
    · rw [hS_other S hS h, show (-(-w₂) - 1).natAbs = p₁ by dsimp [w₂]; omega]
      exact ⟨hp₁, prime_mem_hurwitzSet_of_lt hp₁ (by omega)⟩
  have hnew_gen : IsNew (oddProdForm M c d) ∧ IsGeneralType (oddProdForm M c d) := by
    by_cases hnz : n = 0
    · refine isNew_and_isGeneralType_of_no_simplePoles hω (by omega)
        (Finset.card_eq_zero.mp (hn_card.trans hnz)) (by omega)
        (hS_hw _ (by rw [M.genus_eq, hr_card, hm_card]; omega))
        ⟨S₀, hS₀_mem, fun S hS hne ↦ by rw [hS_other S hS hne, hS₀_kord]; omega⟩ ?_
      refine ⟨M.inftyPlace, (mem_zerosFinset_iff hω _).mpr (by rw [hk_inf]; exact hu₁_pos), ?_⟩
      rw [hk_inf, sum_higherPoles_of_two_orders hω (by omega) hm_card hS₀_mem hS₀_kord hS_other]
      exact hu₁_hn0 hnz
    · exact isNew_and_isGeneralType_of_simplePoles_nonempty hω (by omega) (by omega) (by omega)
        (fun S hS ↦ (hS_hw _ (by rw [M.genus_eq, hr_card, hn_card]; omega) S hS).2)
        ⟨S₀, hS₀_mem, fun S hS hne ↦ by rw [hS_other S hS hne, hS₀_kord]; omega⟩
  refine ⟨oddProdForm M c d, ⟨hω, hnew_gen.1, hnew_gen.2, hr_card, hn_card, hm_card⟩,
    fun hω' ↦ ?_⟩
  rw [kord_congr rfl hω' hω, show M.specialPlace ⟨0, by omega⟩ = S₀ from rfl, hS₀_kord]
  dsimp [w₁]; omega

/-- Theorem 1.1 on any elliptic curve (`NGADE.tex:116–118`). -/
theorem main_higher_poles_elliptic {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} (hX : IsEllipticCurve X) {r n m : ℕ}
    (hr : 0 < r) (hn : Even n) (hm : 2 ≤ m) (hn0 : n = 0 → (m : ℤ) - r ≥ 0) :
    {ω : Ω[X.toScheme.functionField⁄C] |
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧ (zerosFinset hω).card = r ∧
        (simplePolesFinset hω).card = n ∧ (higherPolesFinset hω).card = m}.Infinite := by
  obtain ⟨M⟩ := exists_oddModel_of_isEllipticCurve hX
  exact main_higher_poles_oddModel M hr hn hm fun h ↦ by simpa using hn0 h

/-- Theorem 1.1 on any hyperelliptic curve
(`NGADE.tex:116–118`). -/
theorem main_higher_poles_hyperelliptic {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} (hX : IsHyperellipticCurve X) {r n m : ℕ}
    (hr : 0 < r) (hn : Even n) (hm : 2 ≤ m)
    (hn0 : n = 0 → (m : ℤ) - r ≥ 2 - 2 * (X.toScheme.genus C : ℤ)) :
    {ω : Ω[X.toScheme.functionField⁄C] |
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧ (zerosFinset hω).card = r ∧
        (simplePolesFinset hω).card = n ∧ (higherPolesFinset hω).card = m}.Infinite := by
  obtain ⟨M⟩ := exists_oddModel_of_isHyperellipticCurve hX
  exact main_higher_poles_oddModel M hr hn hm hn0

/-- **Theorem 1.1** (`\label{main-higher-poles}`, `NGADE.tex:116–118`): on `ℙ¹`, any elliptic
curve, or any hyperelliptic curve of genus `g`, there exist infinitely many new and general type
meromorphic `1`-forms with `r` zeros, `n` simple poles, and `m ≥ 2` higher-order poles. -/
theorem main_higher_poles {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C}
    (hX : X = projectiveLineCurve C ∨ IsEllipticCurve X ∨ IsHyperellipticCurve X)
    {r n m : ℕ} (hr : 0 < r) (hn : (IsEllipticCurve X ∨ IsHyperellipticCurve X) → Even n)
    (hm : 2 ≤ m) (hn0 : n = 0 → (m : ℤ) - r ≥ 2 - 2 * (X.toScheme.genus C : ℤ)) :
    {ω : Ω[X.toScheme.functionField⁄C] |
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧ (zerosFinset hω).card = r ∧
        (simplePolesFinset hω).card = n ∧ (higherPolesFinset hω).card = m}.Infinite := by
  rcases hX with rfl | hE | hH
  · refine main_higher_poles_p1 hr hm fun h ↦ ?_
    have := hn0 h; rw [genus_projectiveLineCurve] at this; omega
  · refine main_higher_poles_elliptic hE hr (hn (Or.inl hE)) hm fun h ↦ ?_
    have := hn0 h; rw [(isEllipticCurve_iff_genus_eq_one X).mp hE] at this; omega
  · exact main_higher_poles_hyperelliptic hH hr (hn (Or.inr hH)) hm hn0

end TheoremMainHigherPoles

end Papers.arxiv_2408_00302
