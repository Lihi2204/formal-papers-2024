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

public import Papers.arxiv_2408_00302.Defs
public import Papers.arxiv_2408_00302.EllipticHyperelliptic

import Papers.arxiv_2408_00302.Pullback
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import all Papers.arxiv_2408_00302.EllipticHyperelliptic

/-!
# Explicit Elliptic and Hyperelliptic Curve Examples

This module formalizes Section 4.1 examples of *New and General Type Meromorphic $1$-forms on
Curves* (`arXiv:2408.00302`) under standard Lean axioms:
1. **Examples 4.4 (`example_4_4_i`, `example_4_4_ii`)** on `E₀ : y^2 = x^3 - 4 x`.
2. **Examples 4.5 (`example_4_5_i`, `example_4_5_ii`)** on `H₀ : y^2 = x(x+1)(x+2)(x-2)(x-3)`.

## Source correspondence

* `NGADE.tex` Section 4.1: Examples 4.4 (lines 455–461) and Examples 4.5 (lines 463–471).

## Formalization notes

* `NGADE.tex:459` (Ex. 4.4(ii)): swaps `-18[(2,0)]` and `-24[(-2,0)]`; prints `(5, √105)` twice.
* `NGADE.tex:465` (Ex. 4.5(i)): omits zeros of order `2` at `(-1,0), (-2,0), (3,0)` and pole `-6`
  at `∞` (true counts `(r, n, m) = (8, 2, 6)`).
* `NGADE.tex:468–469` (Ex. 4.5(ii)): omits zeros of order `2` at `(-1,0), (3,0)` and pole `-4` at
  `∞` (true counts `(r, n, m) = (5, 0, 3)`).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped IntermediateField PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section OddModelExamplesEngine

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
variable {X : RegularProperCurveCat C} {g : ℕ}

private def oddPts {r n m : ℕ} (xP : Fin r → C) (xR : Fin n → C) (xS : Fin m → C) :
    Fin r ⊕ Fin n ⊕ Fin m → C := Sum.elim xP (Sum.elim xR xS)

private def oddWts {r n m : ℕ} (u : Fin r → ℕ) (w : Fin m → ℕ) :
    Fin r ⊕ Fin n ⊕ Fin m → ℤ :=
  Sum.elim (fun i ↦ (u i : ℤ)) (Sum.elim (fun _ ↦ (-1 : ℤ)) (fun s ↦ -(w s : ℤ)))

private abbrev oddCount {r n m g : ℕ} (zInf : ℤ) (k : Fin (2 * g + 1) → ℤ)
    (u : Fin r → ℕ) (w : Fin m → ℕ) (p : ℤ → Prop) [DecidablePred p] : ℕ :=
  (if p zInf then 1 else 0) + (Finset.univ.filter fun t ↦ p (2 * k t + 2)).card +
    2 * (Finset.univ.filter fun q : Fin r ⊕ Fin n ⊕ Fin m ↦ p (oddWts u w q)).card

omit [IsAlgClosed C] [CharZero C] in
private theorem ord_x_sub_eq_zero_of_ord_eq_one (M : OddModel X g)
    {P : Place C X.toScheme.functionField} {a b : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hba : b ≠ a) :
    P.ord (M.x - algebraMap C X.toScheme.functionField b) = 0 := by
  have h := P.ord_add_eq_min_of_ord_ne (M.x_sub_ne_zero a)
    ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hba.symm))
    (by rw [hPa, P.ord_algebraMap]; decide)
  rw [show (M.x - algebraMap C _ a) + algebraMap C _ (a - b) = M.x - algebraMap C _ b by
    simp only [map_sub]; ring, hPa, P.ord_algebraMap] at h; omega

private theorem kord_smul_unit {f : X.toScheme.functionField} (hf : f ≠ 0)
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) (P : Place C X.toScheme.functionField) :
    kord (smul_ne_zero hf hω) P = P.ord f + kord hω P := by
  let uf : X.toScheme.functionFieldˣ := Units.mk0 f hf
  rw [← coeff_kdiv, kdiv_congr (show f • ω = uf • ω from rfl) _ (smul_ne_zero uf.ne_zero hω),
    kdiv_smul hω uf, WeilDivisor.coeff_add, Divisor.coeff_principal, coeff_kdiv]; rfl

private theorem kord_meromorphicForm_ordinary_of (M : OddModel X g) {r n m : ℕ} {xP : Fin r → C}
    {xR : Fin n → C} {xS : Fin m → C} (hc : Function.Injective (oddPts xP xR xS))
    (u : Fin r → ℕ) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℤ) (l : ℤ)
    {P : Place C X.toScheme.functionField} {a : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hy0 : P.ord M.y = 0)
    (ha : ∀ t, a ≠ M.e t) :
    (∀ q, a = oddPts xP xR xS q → kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P =
      oddWts u w q) ∧ ((∀ q, a ≠ oddPts xP xR xS q) →
        kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P = 0) := by
  have ht0 : ∑ t, k t * P.ord (M.x - algebraMap C _ (M.e t)) = 0 := Finset.sum_eq_zero fun t _ ↦
    by rw [ord_x_sub_eq_zero_of_ord_eq_one M hPa (ha t).symm, mul_zero]
  have hk : kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P =
      ∑ q, oddWts u w q * P.ord (M.x - algebraMap C _ (oddPts xP xR xS q)) := by
    rw [kord_congr (M.meromorphicForm_def xP u xR xS w k l) _ (smul_ne_zero
        (M.meromorphicCoeff_ne_zero xP u xR xS w k l) M.D_x_ne_zero) P, kord_smul_unit
        (M.meromorphicCoeff_ne_zero xP u xR xS w k l) M.D_x_ne_zero P,
      M.kord_Dx_of_ord_x_sub_eq_one hPa, add_zero, M.ord_meromorphicCoeff P, ht0]
    simp only [hy0, mul_zero, add_zero, Fintype.sum_sum_type, oddWts, oddPts,
      Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]; ring_nf
  exact ⟨by rintro q rfl; rw [hk, Finset.sum_eq_single q (fun _ _ hq' ↦ by
      rw [ord_x_sub_eq_zero_of_ord_eq_one M hPa (hc.ne hq'), mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim), hPa, mul_one], fun hne ↦ by
    rw [hk, Finset.sum_eq_zero fun q _ ↦ by
      rw [ord_x_sub_eq_zero_of_ord_eq_one M hPa (hne q).symm, mul_zero]]⟩

private theorem exists_ordinaryPair_of_ne (M : OddModel X g) {a : C} (ha : ∀ t, a ≠ M.e t) :
    ∃ P : Place C X.toScheme.functionField, M.conjugatePlace P ≠ P ∧
      P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧
      (M.conjugatePlace P).ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧
      P.ord M.y = 0 ∧ (∀ Q : Place C X.toScheme.functionField,
        0 < Q.ord (M.x - algebraMap C _ a) → Q = P ∨ Q = M.conjugatePlace P) := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t : Fin (2 * g + 1), (a - M.e t)) two_pos
  obtain ⟨P, h1, h2, h3, -, -, h6, h7⟩ := M.exists_ordinaryPair (fun h0 ↦
    Finset.prod_ne_zero_iff.mpr (fun t _ ↦ sub_ne_zero.mpr (ha t))
      (by rw [← hb, h0, zero_pow two_ne_zero])) hb
  exact ⟨P, h1, h2, h3, h6, h7⟩

private def ordinaryPairFinset (M : OddModel X g) (a : C) :
    Finset (Place C X.toScheme.functionField) := by
  classical
  exact if ha : ∀ t, a ≠ M.e t then {(exists_ordinaryPair_of_ne M ha).choose,
    M.conjugatePlace (exists_ordinaryPair_of_ne M ha).choose} else ∅

private theorem mem_ordinaryPairFinset_iff (M : OddModel X g) {a : C} (ha : ∀ t, a ≠ M.e t)
    (P : Place C X.toScheme.functionField) :
    P ∈ ordinaryPairFinset M a ↔ P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 := by
  classical
  dsimp only [ordinaryPairFinset]; split_ifs
  obtain ⟨-, h2, h3, -, h5⟩ := (exists_ordinaryPair_of_ne M ha).choose_spec
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun hm ↦ hm.elim (· ▸ h2) (· ▸ h3), fun hm ↦ h5 P (by omega)⟩

private theorem ord_y_eq_zero_of_mem_ordinaryPairFinset (M : OddModel X g) {a : C}
    {P : Place C X.toScheme.functionField} (hP : P ∈ ordinaryPairFinset M a) : P.ord M.y = 0 := by
  classical
  dsimp only [ordinaryPairFinset] at hP; split_ifs at hP with h
  · obtain ⟨-, -, -, h4, -⟩ := (exists_ordinaryPair_of_ne M h).choose_spec
    exact (Finset.mem_insert.mp hP).elim (· ▸ h4)
      (fun hm ↦ by rw [Finset.mem_singleton.mp hm, M.ord_conjugatePlace_y, h4])
  · exact absurd hP (Finset.notMem_empty _)

private theorem mem_meromorphicForm_iff (M : OddModel X g) {r n m : ℕ}
    {xP : Fin r → C} {xR : Fin n → C} {xS : Fin m → C}
    (hc : Function.Injective (oddPts xP xR xS)) (hce : ∀ q t, M.e t ≠ oddPts xP xR xS q)
    (u : Fin r → ℕ) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℤ) (l : ℤ)
    (pred : ℤ → Prop) (h0 : ¬ pred 0) (P : Place C X.toScheme.functionField) :
    pred (kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P) ↔
      (P = M.inftyPlace ∧ pred (kord (M.meromorphicForm_ne_zero xP u xR xS w k l) M.inftyPlace))
      ∨ (∃ t : Fin (2 * g + 1), P = M.specialPlace t ∧
        pred (kord (M.meromorphicForm_ne_zero xP u xR xS w k l) (M.specialPlace t)))
      ∨ (∃ q, pred (oddWts u w q) ∧ P ∈ ordinaryPairFinset M (oddPts xP xR xS q)) := by
  classical
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rcases M.place_trichotomy P with rfl | ⟨t, rfl⟩ | ⟨a, ha, hPa, hy0, -⟩
    exacts [Or.inl ⟨rfl, hp⟩, Or.inr (Or.inl ⟨t, rfl, hp⟩), by
      have hk := kord_meromorphicForm_ordinary_of M hc u w k l hPa hy0 ha
      by_cases hq : ∃ q, a = oddPts xP xR xS q
      · obtain ⟨q, rfl⟩ := hq; exact Or.inr (Or.inr ⟨q, (hk.1 q rfl) ▸ hp,
          (mem_ordinaryPairFinset_iff M (fun t ↦ (hce q t).symm) P).mpr hPa⟩)
      · push Not at hq; rw [hk.2 hq] at hp; exact absurd hp h0]
  · rcases hp with ⟨rfl, hp⟩ | ⟨t, rfl, hp⟩ | ⟨q, _, hPq⟩
    exacts [hp, hp, by
      have ha := fun t ↦ (hce q t).symm
      rwa [(kord_meromorphicForm_ordinary_of M hc u w k l ((mem_ordinaryPairFinset_iff M ha P).mp
        hPq) (ord_y_eq_zero_of_mem_ordinaryPairFinset M hPq) ha).1 q rfl]]

private theorem oddForm_cards (M : OddModel X g) {r n m : ℕ} {xP : Fin r → C}
    {xR : Fin n → C} {xS : Fin m → C} {v : Fin r ⊕ Fin n ⊕ Fin m → ℤ} {ev : Fin (2 * g + 1) → ℤ}
    (hv : ∀ q, oddPts xP xR xS q = (v q : C)) (hev : ∀ t, M.e t = (ev t : C))
    (hinj : Function.Injective v) (hdisj : ∀ q t, ev t ≠ v q) (u : Fin r → ℕ) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) {zInf : ℤ}
    (hk_inf : kord (M.meromorphicForm_ne_zero xP u xR xS w k 1) M.inftyPlace = zInf)
    (rz nz mz : ℕ) (hrz : oddCount (n := n) zInf k u w (0 < ·) = rz)
    (hnz : oddCount (n := n) zInf k u w (· = -1) = nz)
    (hmz : oddCount (n := n) zInf k u w (· ≤ -2) = mz) :
    let hω := M.meromorphicForm_ne_zero xP u xR xS w k 1
    Function.Injective (oddPts xP xR xS) ∧ (∀ q t, M.e t ≠ oddPts xP xR xS q) ∧
    (∀ t, kord hω (M.specialPlace t) = 2 * k t + 2) ∧ (zerosFinset hω).card = rz ∧
    (simplePolesFinset hω).card = nz ∧ (higherPolesFinset hω).card = mz := by
  classical
  set hω := M.meromorphicForm_ne_zero xP u xR xS w k 1
  have hc : Function.Injective (oddPts xP xR xS) :=
    fun a b h ↦ hinj (Int.cast_injective (by rwa [← hv a, ← hv b]))
  have hce : ∀ q t, M.e t ≠ oddPts xP xR xS q :=
    fun q t h ↦ hdisj q t (Int.cast_injective (by rwa [← hev t, ← hv q]))
  have hk_sp : ∀ t, kord hω (M.specialPlace t) = 2 * k t + 2 := fun t ↦ by
    rw [M.kord_meromorphicForm_specialPlace xP u xR xS w k 1 t (fun i ↦ hce (Sum.inl i) t)
      (fun j ↦ hce (Sum.inr (Sum.inl j)) t) (fun s ↦ hce (Sum.inr (Sum.inr s)) t)]; ring
  have hcard {pred : ℤ → Prop} [DecidablePred pred] (h0 : ¬ pred 0)
      (S : Finset (Place C X.toScheme.functionField)) (hS : ∀ P, P ∈ S ↔ pred (kord hω P)) :
      S.card = oddCount (n := n) zInf k u w pred := by
    let S₁ := ({M.inftyPlace} : Finset _).filter fun _ ↦ pred (kord hω M.inftyPlace)
    let S₂ := (Finset.univ.filter fun t : Fin (2 * g + 1) ↦
      pred (kord hω (M.specialPlace t))).image M.specialPlace
    let S₃ := (Finset.univ.filter fun q : Fin r ⊕ Fin n ⊕ Fin m ↦ pred (oddWts u w q)).biUnion
      fun q ↦ ordinaryPairFinset M (oddPts xP xR xS q)
    have heq : S = S₁ ∪ (S₂ ∪ S₃) := by
      ext P; rw [hS, mem_meromorphicForm_iff M hc hce u w k 1 pred h0]
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor <;> rintro (h | ⟨t, h1, h2⟩ | ⟨q, h1, h2⟩) <;>
        first | exact Or.inl h | exact Or.inr (Or.inl ⟨t, h2, h1.symm⟩) |
          exact Or.inr (Or.inl ⟨t, h2.symm, h1⟩) | exact Or.inr (Or.inr ⟨q, h1, h2⟩)
    have hd1 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_left.mpr fun P h1 h2 ↦ by
      obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp h1).1
      rcases Finset.mem_union.mp h2 with hs | ho
      · obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hs; exact M.specialPlace_ne_inftyPlace t ht
      · obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp ho
        have := ord_y_eq_zero_of_mem_ordinaryPairFinset M hq
        rw [M.ord_inftyPlace_y] at this; omega
    have hd2 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun P h1 h2 ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp h2
      have := ord_y_eq_zero_of_mem_ordinaryPairFinset M hq
      rw [M.ord_specialPlace_y] at this; omega
    rw [heq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ M.specialPlace_injective,
      Finset.card_biUnion fun q₁ _ q₂ _ hq ↦ Finset.disjoint_left.mpr fun P h1 h2 ↦ by
        have := ord_x_sub_eq_zero_of_ord_eq_one M
          ((mem_ordinaryPairFinset_iff M (fun t ↦ (hce q₁ t).symm) P).mp h1) (hc.ne hq.symm)
        rw [(mem_ordinaryPairFinset_iff M (fun t ↦ (hce q₂ t).symm) P).mp h2] at this; omega,
      Finset.sum_congr rfl fun q _ ↦ show (ordinaryPairFinset M _).card = 2 from by
        dsimp only [ordinaryPairFinset]; rw [dite_eq_left fun t ↦ (hce q t).symm]
        exact Finset.card_pair
          (exists_ordinaryPair_of_ne M fun t ↦ (hce q t).symm).choose_spec.1.symm,
      Finset.sum_const, smul_eq_mul, show S₁.card = if pred (kord hω M.inftyPlace) then 1 else 0
        from by by_cases h : pred (kord hω M.inftyPlace) <;> simp [S₁, h], hk_inf]
    dsimp only [oddCount]; simp_rw [hk_sp]; ring
  exact ⟨hc, hce, hk_sp, (hcard (by omega) _ (mem_zerosFinset_iff hω)).trans hrz,
    (hcard (by omega) _ (mem_simplePolesFinset_iff hω)).trans hnz,
    (hcard (by omega) _ (mem_higherPolesFinset_iff hω)).trans hmz⟩

private theorem ordinaryPair_witness (M : OddModel X g) {r n m : ℕ} {xP : Fin r → C}
    {xR : Fin n → C} {xS : Fin m → C} (hc : Function.Injective (oddPts xP xR xS))
    (hce : ∀ q t, M.e t ≠ oddPts xP xR xS q) (u : Fin r → ℕ) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) (q : Fin r ⊕ Fin n ⊕ Fin m) {a : C}
    (ha : oddPts xP xR xS q = a) {z : ℤ} (hz : oddWts u w q = z) :
    ∃ P : Place C X.toScheme.functionField, M.conjugatePlace P ≠ P ∧
      P.ord (M.x - algebraMap C _ a) = 1 ∧
      kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P = z ∧
      kord (M.meromorphicForm_ne_zero xP u xR xS w k l) (M.conjugatePlace P) = z := by
  have hne : ∀ t, oddPts xP xR xS q ≠ M.e t := fun t ↦ (hce q t).symm
  obtain ⟨P, h1, hPa, hPa', hPy, -⟩ := exists_ordinaryPair_of_ne M hne
  exact ⟨P, h1, ha ▸ hPa,
    hz ▸ (kord_meromorphicForm_ordinary_of M hc u w k l hPa hPy hne).1 q rfl,
    hz ▸ (kord_meromorphicForm_ordinary_of M hc u w k l hPa'
      ((M.ord_conjugatePlace_y P).trans hPy) hne).1 q rfl⟩

private theorem mem_higherPoles_meromorphicForm_cases (M : OddModel X g) {r n m : ℕ}
    {xP : Fin r → C} {xR : Fin n → C} {xS : Fin m → C}
    (hc : Function.Injective (oddPts xP xR xS)) (hce : ∀ q t, M.e t ≠ oddPts xP xR xS q)
    (u : Fin r → ℕ) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℤ) (l : ℤ)
    {S : Place C X.toScheme.functionField}
    (hS : S ∈ higherPolesFinset (M.meromorphicForm_ne_zero xP u xR xS w k l)) :
    (S = M.inftyPlace ∧ kord (M.meromorphicForm_ne_zero xP u xR xS w k l) M.inftyPlace ≤ -2) ∨
    (∃ t : Fin (2 * g + 1), S = M.specialPlace t ∧
      kord (M.meromorphicForm_ne_zero xP u xR xS w k l) (M.specialPlace t) ≤ -2) ∨
    (∃ s : Fin m, -(w s : ℤ) ≤ -2 ∧ S ∈ ordinaryPairFinset M (xS s) ∧
      kord (M.meromorphicForm_ne_zero xP u xR xS w k l) S = -(w s : ℤ)) := by
  rw [mem_higherPolesFinset_iff,
    mem_meromorphicForm_iff M hc hce u w k l (· ≤ -2) (by omega)] at hS
  rcases hS with h1 | h2 | ⟨q, hq, hSq⟩
  exacts [Or.inl h1, Or.inr (Or.inl h2), by
    have ha := fun t ↦ (hce q t).symm
    have hk := (kord_meromorphicForm_ordinary_of M hc u w k l
      ((mem_ordinaryPairFinset_iff M ha S).mp hSq)
      (ord_y_eq_zero_of_mem_ordinaryPairFinset M hSq) ha).1 q rfl
    rcases q with _ | _ | s <;> [ (simp [oddWts] at hq; omega);
      simp [oddWts] at hq; exact Or.inr (Or.inr ⟨s, hq, hSq, hk⟩)]]

private theorem exists_higherPole_fiber_mul {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    {hω : ω ≠ 0} (hη : η ≠ 0) (hpb : IsPullback φ ω η) (hdeg : 2 ≤ φ.degree)
    {P₀ : Place C X.toScheme.functionField} (hP₀ : P₀ ∈ higherPolesFinset hω)
    (he₀ : ramificationIndex φ P₀ = 1) :
    ∃ P₁ ∈ higherPolesFinset hω, P₁ ≠ P₀ ∧
      (kord hω P₀ + 1) * (ramificationIndex φ P₁ : ℤ) = kord hω P₁ + 1 := by
  have ⟨P₁, hP₁_fib, hP₁_ne⟩ : ∃ P₁ ∈ fiberPlaces φ (restrictPlace φ P₀), P₁ ≠ P₀ := by
    by_contra! h
    have hle := Finset.sum_le_sum_of_subset (f := ramificationIndex φ)
      fun P hP ↦ Finset.mem_singleton.mpr (h P hP)
    rw [Finset.sum_singleton, he₀, sum_ramificationIndex_fiberPlaces_eq_degree φ _] at hle; omega
  have hmul := obv_fiber_mul hpb hη hω
    ((mem_fiberPlaces_iff φ (restrictPlace φ P₀) _).mpr rfl) hP₁_fib
  rw [he₀, Nat.cast_one, mul_one] at hmul
  exact ⟨P₁, (obv_higher_pole hpb hη hω).2.2 _
    ((obv_higher_pole hpb hη hω).2.1 _ hP₀) _ hP₁_fib, hP₁_ne, hmul⟩

private theorem kord_D_of_ord_ne_zero {h : X.toScheme.functionField}
    (hDh : D C X.toScheme.functionField h ≠ 0) (P : Place C X.toScheme.functionField)
    (hordne : P.ord h ≠ 0) : kord hDh P = P.ord h - 1 := by
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have ht0 : t ≠ 0 := fun h0 ↦ one_ne_zero (ht.symm.trans (h0 ▸ P.ord_zero))
  have hh0 : h ≠ 0 := fun h0 ↦ hordne (h0 ▸ P.ord_zero)
  obtain ⟨htr, hsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one X.isFunctionField ht
  let _ := hsep; let _ := P.isSeparable_residueField_of_perfectField X.isFunctionField
  rw [kord_def, kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
      (isIntegrallyClosedIn_curve X) hDh (derivativeOfSeparating_smul_D htr h).symm P,
    kaehlerOrder_D_of_ord_eq_one X.isFunctionField (isIntegrallyClosedIn_curve X) ht
      (P.D_ne_zero_of_ord_eq_one ht), add_zero]
  set q := algebraMap C X.toScheme.functionField (P.ord h : C) * (t⁻¹ * h)
  have hmF : algebraMap C X.toScheme.functionField (P.ord h : C) ≠ 0 :=
    (map_ne_zero _).mpr (Int.cast_ne_zero.mpr hordne)
  have hord_q : P.ord q = P.ord h - 1 := by
    rw [P.ord_mul hmF (mul_ne_zero (inv_ne_zero ht0) hh0), P.ord_algebraMap, zero_add,
      P.ord_mul (inv_ne_zero ht0) hh0, P.ord_inv, ht]; ring
  rw [show derivativeOfSeparating htr h = q + (derivativeOfSeparating htr h - q) by abel]
  rcases eq_or_ne (derivativeOfSeparating htr h - q) 0 with h0 | hne
  · rw [h0, add_zero, hord_q]
  · have hmem := (P.mem_filtration_iff_le_ord hne).mp <| by
      simpa only [zsmul_eq_mul, ← map_intCast (algebraMap C X.toScheme.functionField)] using
        P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr (P.mem_filtration_ord h)
    rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero hmF (mul_ne_zero (inv_ne_zero ht0) hh0)) hne
      (by rw [hord_q]; omega), min_eq_left (by rw [hord_q]; omega), hord_q]

private theorem ord_ne_zero_of_conjugatePlace_eq (M : OddModel X g)
    {P : Place C X.toScheme.functionField} (hP : M.conjugatePlace P = P)
    {z : X.toScheme.functionField} (hz : M.involution z = -z) (hz0 : z ≠ 0) : P.ord z ≠ 0 := by
  intro hord
  obtain ⟨c, hc⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one P).mp
    (placeDegree_eq_one X P) z (P.mem_integers_iff_ord_nonneg.mpr hord.ge)
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [map_zero, sub_zero] at hc; have := (P.valuation_lt_one_iff_ord_pos hz0).mp hc; omega
  · have hsub : z - algebraMap C X.toScheme.functionField c ≠ 0 := fun h0 ↦ by
      have h1 : M.involution z = z := by rw [sub_eq_zero.mp h0, AlgEquiv.commutes]
      exact hz0 ((mul_eq_zero.mp
        (by linear_combination h1.symm.trans hz : (2 : _) * z = 0)).resolve_left
        ((map_ofNat (algebraMap C X.toScheme.functionField) 2).symm ▸
          (_root_.map_ne_zero _).mpr two_ne_zero))
    have hpos1 := (P.valuation_lt_one_iff_ord_pos hsub).mp hc
    have hpos2 : 0 < P.ord (z + algebraMap C _ c) := by
      have := M.ord_conjugatePlace P (z - algebraMap C _ c)
      rw [hP, map_sub, hz, AlgEquiv.commutes, show -z - algebraMap C _ c =
        -(z + algebraMap C _ c) by ring, Place.ord_neg] at this; omega
    have h2c : (z + algebraMap C _ c) + -(z - algebraMap C _ c) = algebraMap C _ (2 * c) := by
      simp only [map_mul, map_ofNat]; ring
    have hle := P.min_ord_le_ord_add (f := z + algebraMap C _ c) (g := -(z - algebraMap C _ c))
      (h2c ▸ (_root_.map_ne_zero _).mpr (mul_ne_zero two_ne_zero hc0))
    rw [h2c, P.ord_algebraMap, Place.ord_neg] at hle; omega

end OddModelExamplesEngine

section Examples44

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- **Example 4.4(i) (`NGADE.tex:457–458`)** on `E₀ : y^2 = x^3 - 4 x`: the differential
`x(x-3)^12 / ((x+1)(x-2)^7(x+2)^8) y dx` is new and of general type with `(r, n, m) = (3, 2, 2)`
and exact divisor orders. -/
theorem example_4_4_i :
    ∃ M₀ : OddModel (exampleEllipticCurve (C := C)) 1, M₀.e = ![0, 2, -2] ∧
      let ω := M₀.meromorphicForm ![3] ![12] ![-1] ![] ![] ![1, -7, -8] 1
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧
        (zerosFinset hω).card = 3 ∧ (simplePolesFinset hω).card = 2 ∧
        (higherPolesFinset hω).card = 2 ∧ kord hω M₀.inftyPlace = 0 ∧
        kord hω (M₀.specialPlace 0) = 4 ∧ kord hω (M₀.specialPlace 1) = -12 ∧
        kord hω (M₀.specialPlace 2) = -14 ∧
        (∃ P : Place C (exampleEllipticCurve (C := C)).toScheme.functionField,
          M₀.conjugatePlace P ≠ P ∧ P.ord (M₀.x - algebraMap C _ 3) = 1 ∧
          kord hω P = 12 ∧ kord hω (M₀.conjugatePlace P) = 12) ∧
        (∃ R : Place C (exampleEllipticCurve (C := C)).toScheme.functionField,
          M₀.conjugatePlace R ≠ R ∧ R.ord (M₀.x - algebraMap C _ (-1)) = 1 ∧
          kord hω R = -1 ∧ kord hω (M₀.conjugatePlace R) = -1) := by
  classical
  let M₀ : OddModel (exampleEllipticCurve (C := C)) 1 :=
    oddModelOfOddRoots le_rfl (exampleEllipticRoots_injective (C := C))
  let xP : Fin 1 → C := ![3]; let u : Fin 1 → ℕ := ![12]; let xR : Fin 1 → C := ![-1]
  let xS : Fin 0 → C := ![]; let w : Fin 0 → ℕ := ![]; let k : Fin 3 → ℤ := ![1, -7, -8]
  have hv : ∀ q, oddPts xP xR xS q = ((Sum.elim ![3] (Sum.elim ![-1] Fin.elim0) q : ℤ) : C) :=
    by rintro (i | j | s) <;> [fin_cases i; fin_cases j; exact s.elim0] <;> simp [oddPts, xP, xR]
  have hev : ∀ t, M₀.e t = ((![0, 2, -2] : Fin 3 → ℤ) t : C) := fun t ↦ by
    fin_cases t <;> simp [show M₀.e = ![0, 2, -2] from rfl]
  let hω := M₀.meromorphicForm_ne_zero xP u xR xS w k 1
  have hk_inf : kord hω M₀.inftyPlace = 0 := by
    rw [M₀.kord_meromorphicForm_elliptic_inftyPlace]; simp [Fin.sum_univ_succ, u, k]
  obtain ⟨hc, hce, hk_sp, hcz, hcs, hch⟩ := oddForm_cards M₀ hv hev
    (by decide) (by decide) u w k hk_inf 3 2 2 (by decide) (by decide) (by decide)
  have hhur : ∀ S ∈ higherPolesFinset hω, (-kord hω S - 1).natAbs ∈
      hurwitzSet (2 * (exampleEllipticCurve (C := C)).toScheme.genus C +
        (zerosFinset hω).card + (simplePolesFinset hω).card - 1) := fun S hS ↦ by
    rw [M₀.genus_eq, hcz, hcs]
    rcases mem_higherPoles_meromorphicForm_cases M₀ hc hce u w k 1 hS with
      ⟨rfl, _⟩ | ⟨t, rfl, ht⟩ | ⟨s, _⟩
    exacts [by omega, by rw [hk_sp t] at ht ⊢; fin_cases t <;> dsimp only [k] at ht ⊢ <;>
      (first | exact absurd ht (by decide) | apply prime_mem_hurwitzSet_of_lt <;> decide),
      s.elim0]
  have hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀ :=
    ⟨M₀.specialPlace 1, (mem_higherPolesFinset_iff hω _).mpr (by rw [hk_sp 1]; decide),
      fun S hS hne ↦ by
        rcases mem_higherPoles_meromorphicForm_cases M₀ hc hce u w k 1 hS with
          ⟨rfl, _⟩ | ⟨t, rfl, ht⟩ | ⟨s, _⟩
        exacts [by omega, by
          rw [hk_sp t] at ht; rw [hk_sp t, hk_sp 1]; dsimp only [k] at ht ⊢
          fin_cases t <;> [exact absurd ht (by decide); exact absurd rfl hne; decide], s.elim0]⟩
  have hng := isNew_and_isGeneralType_of_simplePoles_nonempty hω
    (by omega) (by omega) (by omega) hhur hdist
  refine ⟨M₀, rfl, hω, hng.1, hng.2, hcz, hcs, hch, hk_inf, by rw [hk_sp 0]; decide,
    by rw [hk_sp 1]; decide, by rw [hk_sp 2]; decide,
    ordinaryPair_witness M₀ hc hce u w k 1 (Sum.inl 0) rfl rfl,
    ordinaryPair_witness M₀ hc hce u w k 1 (Sum.inr (Sum.inl 0)) rfl rfl⟩

/-- **Example 4.4(ii) (`NGADE.tex:459–460`)** on `E₀ : y^2 = x^3 - 4 x`: the differential
`(x-3)^2 x^30 / ((x+2)^10 (x-2)^13 (x-5)^12) y dx` is new and of general type with
`(r, n, m) = (3, 0, 4)` and exact divisor orders. -/
theorem example_4_4_ii :
    ∃ M₀ : OddModel (exampleEllipticCurve (C := C)) 1, M₀.e = ![0, 2, -2] ∧
      let ω := M₀.meromorphicForm ![3] ![2] ![] ![5] ![12] ![30, -13, -10] 1
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧
        (zerosFinset hω).card = 3 ∧ (simplePolesFinset hω).card = 0 ∧
        (higherPolesFinset hω).card = 4 ∧ kord hω M₀.inftyPlace = 0 ∧
        kord hω (M₀.specialPlace 0) = 62 ∧ kord hω (M₀.specialPlace 1) = -24 ∧
        kord hω (M₀.specialPlace 2) = -18 ∧
        (∃ P : Place C (exampleEllipticCurve (C := C)).toScheme.functionField,
          M₀.conjugatePlace P ≠ P ∧ P.ord (M₀.x - algebraMap C _ 3) = 1 ∧
          kord hω P = 2 ∧ kord hω (M₀.conjugatePlace P) = 2) ∧
        (∃ S : Place C (exampleEllipticCurve (C := C)).toScheme.functionField,
          M₀.conjugatePlace S ≠ S ∧ S.ord (M₀.x - algebraMap C _ 5) = 1 ∧
          kord hω S = -12 ∧ kord hω (M₀.conjugatePlace S) = -12) := by
  classical
  let M₀ : OddModel (exampleEllipticCurve (C := C)) 1 :=
    oddModelOfOddRoots le_rfl (exampleEllipticRoots_injective (C := C))
  let xP : Fin 1 → C := ![3]; let u : Fin 1 → ℕ := ![2]; let xR : Fin 0 → C := ![]
  let xS : Fin 1 → C := ![5]; let w : Fin 1 → ℕ := ![12]; let k : Fin 3 → ℤ := ![30, -13, -10]
  have hv : ∀ q, oddPts xP xR xS q = ((Sum.elim ![3] (Sum.elim Fin.elim0 ![5]) q : ℤ) : C) :=
    by rintro (i | j | s) <;> [fin_cases i; exact j.elim0; fin_cases s] <;> simp [oddPts, xP, xS]
  have hev : ∀ t, M₀.e t = ((![0, 2, -2] : Fin 3 → ℤ) t : C) := fun t ↦ by
    fin_cases t <;> simp [show M₀.e = ![0, 2, -2] from rfl]
  let hω := M₀.meromorphicForm_ne_zero xP u xR xS w k 1
  have hk_inf : kord hω M₀.inftyPlace = 0 := by
    rw [M₀.kord_meromorphicForm_elliptic_inftyPlace]; simp [Fin.sum_univ_succ, u, w, k]
  obtain ⟨hc, hce, hk_sp, hcz, hcs, hch⟩ := oddForm_cards M₀ hv hev
    (by decide) (by decide) u w k hk_inf 3 0 4 (by decide) (by decide) (by decide)
  have hSe : ∀ t, (5 : C) ≠ M₀.e t := fun t ↦ by
    simpa [oddPts, xS] using (hce (Sum.inr (Sum.inr 0)) t).symm
  obtain ⟨S, hS_ne, hSa, hSa', hSy, hSfib⟩ := exists_ordinaryPair_of_ne M₀ hSe
  have hSk : kord hω S = -12 := (kord_meromorphicForm_ordinary_of M₀ hc u w k 1 hSa hSy hSe).1
    (Sum.inr (Sum.inr 0)) rfl
  have hSk' : kord hω (M₀.conjugatePlace S) = -12 := (kord_meromorphicForm_ordinary_of M₀ hc u w
    k 1 hSa' ((M₀.ord_conjugatePlace_y S).trans hSy) hSe).1 (Sum.inr (Sum.inr 0)) rfl
  have hhigh_eq : higherPolesFinset hω =
      {M₀.specialPlace 1, M₀.specialPlace 2, S, M₀.conjugatePlace S} := by
    ext Q; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hQ
    · rcases mem_higherPoles_meromorphicForm_cases M₀ hc hce u w k 1 hQ with
        ⟨rfl, _⟩ | ⟨t, rfl, ht⟩ | ⟨s, _, hQs, _⟩
      exacts [by omega, by rw [hk_sp t] at ht; fin_cases t <;>
        (first | exact absurd ht (by decide) | tauto),
        by rw [Fin.eq_zero s] at hQs
           rcases hSfib Q (by rw [(mem_ordinaryPairFinset_iff M₀ hSe Q).mp hQs]; exact one_pos)
             with rfl | rfl <;> tauto]
    · rcases hQ with rfl | rfl | rfl | rfl <;> rw [mem_higherPolesFinset_iff] <;>
        [rw [hk_sp 1]; rw [hk_sp 2]; rw [hSk]; rw [hSk']] <;> decide
  have hhur : ∀ S' ∈ higherPolesFinset hω, Nat.Prime (-kord hω S' - 1).natAbs ∧
      (-kord hω S' - 1).natAbs ∈
        hurwitzSet (2 * (exampleEllipticCurve (C := C)).toScheme.genus C +
          (zerosFinset hω).card + (higherPolesFinset hω).card) := fun S' hS' ↦ by
    rw [M₀.genus_eq, hcz, hch]; rw [hhigh_eq] at hS'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
    rcases hS' with rfl | rfl | rfl | rfl <;>
      (first | rw [hk_sp 1] | rw [hk_sp 2] | rw [hSk] | rw [hSk']) <;>
      exact ⟨by decide, by apply prime_mem_hurwitzSet_of_lt <;> decide⟩
  have hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S' ∈ higherPolesFinset hω, S' ≠ S₀ → kord hω S' ≠ kord hω S₀ :=
    ⟨M₀.specialPlace 1, (mem_higherPolesFinset_iff hω _).mpr (by rw [hk_sp 1]; decide),
      fun S' hS' hne ↦ by
        rw [hhigh_eq] at hS'; simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
        rcases hS' with rfl | rfl | rfl | rfl
        exacts [absurd rfl hne, by rw [hk_sp 2, hk_sp 1]; decide,
          by rw [hSk, hk_sp 1]; decide, by rw [hSk', hk_sp 1]; decide]⟩
  have hzero : ∃ P₀ ∈ zerosFinset hω,
      (∑ Q ∈ higherPolesFinset hω, ((-kord hω Q : ℤ) - 1)) ≤ kord hω P₀ := by
    refine ⟨M₀.specialPlace 0, (mem_zerosFinset_iff hω _).mpr (by rw [hk_sp 0]; decide), ?_⟩
    have hnotS (t : Fin 3) {Q} (hQ : Q.ord M₀.y = 0) : M₀.specialPlace t ≠ Q :=
      fun h ↦ absurd (h ▸ M₀.ord_specialPlace_y t) (by omega)
    rw [hhigh_eq, Finset.sum_insert (by simp [(M₀.specialPlace_injective.ne
          (by decide : (1 : Fin 3) ≠ 2)), hnotS 1 hSy,
        hnotS 1 ((M₀.ord_conjugatePlace_y S).trans hSy)]),
      Finset.sum_insert (by simp [hnotS 2 hSy,
        hnotS 2 ((M₀.ord_conjugatePlace_y S).trans hSy)]),
      Finset.sum_pair hS_ne.symm, hk_sp 1, hk_sp 2, hk_sp 0, hSk, hSk']; decide
  have hng := isNew_and_isGeneralType_of_no_simplePoles hω (by omega)
    (Finset.card_eq_zero.mp hcs) (by omega) hhur hdist hzero
  refine ⟨M₀, rfl, hω, hng.1, hng.2, hcz, hcs, hch, hk_inf, by rw [hk_sp 0]; decide,
    by rw [hk_sp 1]; decide, by rw [hk_sp 2]; decide,
    ordinaryPair_witness M₀ hc hce u w k 1 (Sum.inl 0) rfl rfl, ⟨S, hS_ne, hSa, hSk, hSk'⟩⟩

end Examples44

section Examples45

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- **Example 4.5(i) (`NGADE.tex:465–467`)** on `H₀ : y^2 = x(x+1)(x+2)(x-2)(x-3)`: the
differential `(x-2)^3 (x+4)^36 (x+5)^36 / (x^13 (x-1) (x-4)^30 (x-5)^32) y dx` is new and of
general type with `(r, n, m) = (8, 2, 6)` and exact divisor orders. -/
theorem example_4_5_i :
    ∃ M₂ : OddModel (exampleHyperellipticCurve (C := C)) 2, M₂.e = ![0, -1, -2, 2, 3] ∧
      let ω := M₂.meromorphicForm ![-4, -5] ![36, 36] ![1] ![4, 5] ![30, 32]
        ![-13, 0, 0, 3, 0] 1
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧
        (zerosFinset hω).card = 8 ∧ (simplePolesFinset hω).card = 2 ∧
        (higherPolesFinset hω).card = 6 ∧ kord hω M₂.inftyPlace = -6 ∧
        kord hω (M₂.specialPlace 0) = -24 ∧ kord hω (M₂.specialPlace 1) = 2 ∧
        kord hω (M₂.specialPlace 2) = 2 ∧ kord hω (M₂.specialPlace 3) = 8 ∧
        kord hω (M₂.specialPlace 4) = 2 ∧
        (∃ P₄ : Place C (exampleHyperellipticCurve (C := C)).toScheme.functionField,
          M₂.conjugatePlace P₄ ≠ P₄ ∧ P₄.ord (M₂.x - algebraMap C _ (-4)) = 1 ∧
          kord hω P₄ = 36 ∧ kord hω (M₂.conjugatePlace P₄) = 36) ∧
        (∃ P₅ : Place C (exampleHyperellipticCurve (C := C)).toScheme.functionField,
          M₂.conjugatePlace P₅ ≠ P₅ ∧ P₅.ord (M₂.x - algebraMap C _ (-5)) = 1 ∧
          kord hω P₅ = 36 ∧ kord hω (M₂.conjugatePlace P₅) = 36) ∧
        (∃ R : Place C (exampleHyperellipticCurve (C := C)).toScheme.functionField,
          M₂.conjugatePlace R ≠ R ∧ R.ord (M₂.x - algebraMap C _ 1) = 1 ∧
          kord hω R = -1 ∧ kord hω (M₂.conjugatePlace R) = -1) ∧
        (∃ S₄ : Place C (exampleHyperellipticCurve (C := C)).toScheme.functionField,
          M₂.conjugatePlace S₄ ≠ S₄ ∧ S₄.ord (M₂.x - algebraMap C _ 4) = 1 ∧
          kord hω S₄ = -30 ∧ kord hω (M₂.conjugatePlace S₄) = -30) ∧
        (∃ S₅ : Place C (exampleHyperellipticCurve (C := C)).toScheme.functionField,
          M₂.conjugatePlace S₅ ≠ S₅ ∧ S₅.ord (M₂.x - algebraMap C _ 5) = 1 ∧
          kord hω S₅ = -32 ∧ kord hω (M₂.conjugatePlace S₅) = -32) := by
  classical
  let M₂ : OddModel (exampleHyperellipticCurve (C := C)) 2 :=
    oddModelOfOddRoots (Nat.le_succ 1) (exampleHyperellipticRoots_injective (C := C))
  let xP : Fin 2 → C := ![-4, -5]; let u : Fin 2 → ℕ := ![36, 36]; let xR : Fin 1 → C := ![1]
  let xS : Fin 2 → C := ![4, 5]; let w : Fin 2 → ℕ := ![30, 32]
  let k : Fin 5 → ℤ := ![-13, 0, 0, 3, 0]
  have hv : ∀ q, oddPts xP xR xS q =
      ((Sum.elim ![-4, -5] (Sum.elim ![1] ![4, 5]) q : ℤ) : C) := by
    rintro (i | j | s) <;> [fin_cases i; fin_cases j; fin_cases s] <;> simp [oddPts, xP, xR, xS]
  have hev : ∀ t, M₂.e t = ((![0, -1, -2, 2, 3] : Fin 5 → ℤ) t : C) := fun t ↦ by
    fin_cases t <;> simp [show M₂.e = ![0, -1, -2, 2, 3] from rfl]
  let hω := M₂.meromorphicForm_ne_zero xP u xR xS w k 1
  have hk_inf : kord hω M₂.inftyPlace = -6 := by
    rw [M₂.kord_meromorphicForm_inftyPlace]; simp [Fin.sum_univ_succ, u, w, k]
  obtain ⟨hc, hce, hk_sp, hcz, hcs, hch⟩ := oddForm_cards M₂ hv hev
    (by decide) (by decide) u w k hk_inf 8 2 6 (by decide) (by decide) (by decide)
  obtain ⟨R, hR_ne, hRa, hRk, hRk'⟩ :=
    ordinaryPair_witness M₂ hc hce u w k 1 (Sum.inr (Sum.inl 0)) rfl rfl
  have hR_simp : R ∈ simplePolesFinset hω := (mem_simplePolesFinset_iff hω _).mpr hRk
  have hT₀_high : M₂.specialPlace 0 ∈ higherPolesFinset hω :=
    (mem_higherPolesFinset_iff hω _).mpr (by rw [hk_sp 0]; decide)
  have hgen : IsGeneralType _ := isGeneralType_of_higherPole_of_simplePole hω
    ⟨_, hT₀_high⟩ ⟨_, hR_simp⟩
  have hnew : IsNew _ := (isNew_iff _).mpr ⟨hω, fun hold ↦ by
    obtain ⟨Y, φ, η, hdeg, hη, hpb⟩ := (isOld_iff _).mp hold
    have hpb' : IsPullback φ _ η := (isPullback_iff φ _ η).mpr hpb
    have hdvd : ramificationIndex φ (M₂.specialPlace 0) ∣ 23 := by
      have h := ramificationIndex_dvd_kord_add_one_natAbs hpb' hη hω (M₂.specialPlace 0)
      rwa [hk_sp 0, show k 0 = -13 from rfl] at h
    have he_le : ramificationIndex φ (M₂.specialPlace 0) ≤ 13 := by
      by_cases hgY : 1 ≤ Y.toScheme.genus C
      · have := ramificationIndex_le_two_mul_genus_sub_one φ hgY (M₂.specialPlace 0)
        rw [M₂.genus_eq] at this; omega
      · obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
          (isGeneralType_of_pullback φ hpb' hgen) hη
        set QR := restrictPlace φ R
        have hQR : QR ∈ simplePolesFinset hη := (obv_simple_pole hpb' hη hω).1 R hR_simp
        have hsubQ := fiberPlaces_subset_zerosFinset hpb' hη hω hQ
        have hsubR := (obv_simple_pole hpb' hη hω).2 _ hQR
        have hnot : M₂.specialPlace 0 ∉ fiberPlaces φ Q ∪ fiberPlaces φ QR :=
          Finset.notMem_union.mpr ⟨fun hm ↦ absurd ((mem_zerosFinset_iff hω _).mp (hsubQ _ hm))
            (by rw [hk_sp 0]; decide), fun hm ↦ absurd ((mem_simplePolesFinset_iff hω _).mp
              (hsubR _ hm)) (by rw [hk_sp 0]; decide)⟩
        have hrh := sum_ramificationIndex_sub_one_le_riemann_hurwitz φ
          (insert (M₂.specialPlace 0) (fiberPlaces φ Q ∪ fiberPlaces φ QR))
        rw [M₂.genus_eq, show Y.toScheme.genus C = 0 by omega, Finset.sum_insert hnot,
          Finset.sum_union (Finset.disjoint_left.mpr fun U h1 h2 ↦ by
            rw [mem_fiberPlaces_iff] at h1 h2; rw [mem_zerosFinset_iff] at hQ
            rw [mem_simplePolesFinset_iff, ← h2, h1] at hQR; omega)] at hrh
        simp_rw [sum_ramificationIndex_sub_one_fiberPlaces] at hrh
        have := add_le_add ((Finset.card_le_card hsubQ).trans hcz.le)
          ((Finset.card_le_card hsubR).trans hcs.le)
        have := ramificationIndex_pos φ (M₂.specialPlace 0); omega
    have he1 : ramificationIndex φ (M₂.specialPlace 0) = 1 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp hdvd).resolve_right (by omega)
    obtain ⟨P₁, hP₁_high, hP₁_ne, hmul⟩ := exists_higherPole_fiber_mul φ hη hpb' hdeg hT₀_high he1
    rw [hk_sp 0, show k 0 = -13 from rfl] at hmul
    rcases mem_higherPoles_meromorphicForm_cases M₂ hc hce u w k 1 hP₁_high with
      ⟨rfl, _⟩ | ⟨t, rfl, ht⟩ | ⟨s, _, _, hkS⟩
    · rw [hk_inf] at hmul; omega
    · rw [hk_sp t] at ht hmul; fin_cases t <;>
        (first | exact absurd rfl hP₁_ne | exact absurd ht (by decide))
    · rw [hkS] at hmul; fin_cases s <;> simp [w] at hmul <;> omega⟩
  let wit := ordinaryPair_witness M₂ hc hce u w k 1
  refine ⟨M₂, rfl, hω, hnew, hgen, hcz, hcs, hch, hk_inf,
    by rw [hk_sp 0]; decide, by rw [hk_sp 1]; decide, by rw [hk_sp 2]; decide,
    by rw [hk_sp 3]; decide, by rw [hk_sp 4]; decide,
    wit (Sum.inl 0) (by simp [oddPts, xP]) (by simp [oddWts, u]),
    wit (Sum.inl 1) (by simp [oddPts, xP]) (by simp [oddWts, u]),
    ⟨R, hR_ne, hRa, hRk, hRk'⟩,
    wit (Sum.inr (Sum.inr 0)) (by simp [oddPts, xS]) (by simp [oddWts, w]),
    wit (Sum.inr (Sum.inr 1)) (by simp [oddPts, xS]) (by simp [oddWts, w])⟩

/-- **Example 4.5(ii) (`NGADE.tex:468–470`)** on `H₀ : y^2 = x(x+1)(x+2)(x-2)(x-3)`: the
differential `x^14 (x-1)^2 / ((x+2)^8 (x-2)^10) y dx` is new and of general type with
`(r, n, m) = (5, 0, 3)` and exact divisor orders. -/
theorem example_4_5_ii :
    ∃ M₂ : OddModel (exampleHyperellipticCurve (C := C)) 2, M₂.e = ![0, -1, -2, 2, 3] ∧
      let ω := M₂.meromorphicForm ![1] ![2] ![] ![] ![] ![14, 0, -8, -10, 0] 1
      ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧
        (zerosFinset hω).card = 5 ∧ (simplePolesFinset hω).card = 0 ∧
        (higherPolesFinset hω).card = 3 ∧ kord hω M₂.inftyPlace = -4 ∧
        kord hω (M₂.specialPlace 0) = 30 ∧ kord hω (M₂.specialPlace 1) = 2 ∧
        kord hω (M₂.specialPlace 2) = -14 ∧ kord hω (M₂.specialPlace 3) = -18 ∧
        kord hω (M₂.specialPlace 4) = 2 ∧
        (∃ P : Place C (exampleHyperellipticCurve (C := C)).toScheme.functionField,
          M₂.conjugatePlace P ≠ P ∧ P.ord (M₂.x - algebraMap C _ 1) = 1 ∧
          kord hω P = 2 ∧ kord hω (M₂.conjugatePlace P) = 2) := by
  classical
  let E := exampleHyperellipticCurve (C := C)
  let M₂ : OddModel E 2 := oddModelOfOddRoots (Nat.le_succ 1) exampleHyperellipticRoots_injective
  let xP : Fin 1 → C := ![1]; let u : Fin 1 → ℕ := ![2]; let xR : Fin 0 → C := ![]
  let xS : Fin 0 → C := ![]; let w : Fin 0 → ℕ := ![]; let k : Fin 5 → ℤ := ![14, 0, -8, -10, 0]
  have hv : ∀ q, oddPts xP xR xS q =
      ((Sum.elim ![1] (Sum.elim Fin.elim0 Fin.elim0) q : ℤ) : C) := by
    rintro (i | j | s) <;> [fin_cases i; exact j.elim0; exact s.elim0]; simp [oddPts, xP]
  have hev : ∀ t, M₂.e t = ((![0, -1, -2, 2, 3] : Fin 5 → ℤ) t : C) := fun t ↦ by
    fin_cases t <;> simp [show M₂.e = ![0, -1, -2, 2, 3] from rfl]
  let ω := M₂.meromorphicForm xP u xR xS w k 1
  let hω : ω ≠ 0 := M₂.meromorphicForm_ne_zero xP u xR xS w k 1
  have hk_inf : kord hω M₂.inftyPlace = -4 := by
    rw [M₂.kord_meromorphicForm_inftyPlace]; simp [Fin.sum_univ_succ, u, k]
  obtain ⟨hc, hce, hk_sp, hcz, hcs, hch⟩ := oddForm_cards M₂ hv hev
    (by decide) (by decide) u w k hk_inf 5 0 3 (by decide) (by decide) (by decide)
  have hT₂_high : M₂.specialPlace 2 ∈ higherPolesFinset hω :=
    (mem_higherPolesFinset_iff hω _).mpr (by rw [hk_sp 2]; decide)
  have hhigh_eq : higherPolesFinset hω =
      {M₂.inftyPlace, M₂.specialPlace 2, M₂.specialPlace 3} := by
    ext Q; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hQ
    · rcases mem_higherPoles_meromorphicForm_cases M₂ hc hce u w k 1 hQ with
        ⟨rfl, _⟩ | ⟨t, rfl, ht⟩ | ⟨s, _⟩
      exacts [Or.inl rfl, by rw [hk_sp t] at ht; fin_cases t <;>
        (first | exact absurd ht (by decide) | tauto), s.elim0]
    · rcases hQ with rfl | rfl | rfl <;> rw [mem_higherPolesFinset_iff] <;>
        [rw [hk_inf]; rw [hk_sp 2]; rw [hk_sp 3]] <;> decide
  have hnot_exact : ¬ IsExactType ω := by
    intro hex; obtain ⟨f, hf_eq⟩ := (isExactType_iff _).mp hex
    have hpb_σ : pullbackDifferential (homOfAlgHom M₂.involution.toAlgHom) ω = -ω := by
      dsimp only [ω]; rw [M₂.meromorphicForm_def, pullbackDifferential_smul,
        pullbackDifferential_D, functionFieldAlgHom_homOfAlgHom]
      let c := (∏ i, (M₂.x - algebraMap C _ (xP i)) ^ u i) *
        (∏ j, (M₂.x - algebraMap C _ (xR j)))⁻¹ * (∏ s, (M₂.x - algebraMap C _ (xS s)) ^ w s)⁻¹ *
        (∏ t, (M₂.x - algebraMap C _ (M₂.e t)) ^ k t) * M₂.y ^ (1 : ℤ)
      change M₂.involution c • D C _ (M₂.involution M₂.x) = -(c • D C _ M₂.x)
      simp only [c, map_mul, map_inv₀, map_prod, map_pow, map_zpow₀, map_sub,
        AlgEquiv.commutes, M₂.involution_x, M₂.involution_y, zpow_one, mul_neg, neg_smul]
    have hσf : D C _ (M₂.involution f) = -ω := by
      rw [← hpb_σ, hf_eq, pullbackDifferential_D, functionFieldAlgHom_homOfAlgHom]; rfl
    let _ := E.isFunctionField.isSeparable_adjoin_iff_D_ne_zero.mpr M₂.D_x_ne_zero
    obtain ⟨c, hc0⟩ := (TauCeti.derivativeOfSeparating_eq_zero_iff E.isFunctionField
      (isIntegrallyClosedIn_curve E) M₂.hx (f + M₂.involution f)).mp
      (TauCeti.eq_derivativeOfSeparating M₂.hx (f + M₂.involution f) 0
        (by rw [zero_smul, map_add, ← hf_eq, hσf, add_neg_cancel])).symm
    let f₀ := f - algebraMap C _ (c / 2)
    have hf₀_D : D C _ f₀ = ω := by
      dsimp only [f₀]; rw [map_sub, Derivation.map_algebraMap, sub_zero, hf_eq]
    have hf₀_σ : M₂.involution f₀ = -f₀ := by
      dsimp only [f₀]; rw [map_sub, AlgEquiv.commutes]
      have hc2 := congrArg (algebraMap C E.toScheme.functionField) (add_halves c)
      rw [map_add, hc0] at hc2; linear_combination -hc2
    have hDf₀ : D C _ f₀ ≠ 0 := hf₀_D.symm ▸ hω
    have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hDf₀ (by rw [h0, map_zero])
    have hord_eq (P) (hP : M₂.conjugatePlace P = P) : P.ord f₀ = kord hω P + 1 := by
      have h := kord_D_of_ord_ne_zero hDf₀ P (ord_ne_zero_of_conjugatePlace_eq M₂ hP hf₀_σ hf₀_ne)
      rw [kord_congr hf₀_D hDf₀ hω P] at h; omega
    let uf := Units.mk0 f₀ hf₀_ne; let Dp := Divisor.principal E.isFunctionField uf
    let S₀ : Finset (Place C E.toScheme.functionField) :=
      insert M₂.inftyPlace (Finset.univ.image M₂.specialPlace)
    have hDp (P) : Dp P = P.ord f₀ := Divisor.coeff_principal _ uf P
    have hsub : S₀ ⊆ Dp.support := fun P hP ↦ Finsupp.mem_support_iff.mpr <| hDp P ▸ by
      rcases Finset.mem_insert.mp hP with rfl | ht
      · exact ord_ne_zero_of_conjugatePlace_eq M₂ M₂.conjugatePlace_inftyPlace hf₀_σ hf₀_ne
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp ht
        exact ord_ne_zero_of_conjugatePlace_eq M₂ (M₂.conjugatePlace_specialPlace t) hf₀_σ hf₀_ne
    have hdeg := TauCeti.Divisor.degree_principal E.isFunctionField uf
    rw [Divisor.degree_eq_sum_support, Finset.sum_congr rfl fun P _ ↦ by
      rw [placeDegree_eq_one, Nat.cast_one, mul_one], ← Finset.sum_sdiff hsub] at hdeg
    have h0le : 0 ≤ ∑ P ∈ Dp.support \ S₀, Dp P := Finset.sum_nonneg fun P hP ↦ by
      have hP_ge : 0 ≤ kord hω P := by_contra fun hlt ↦ by
        have h1 : kord hω P ≠ -1 := fun h ↦ Finset.notMem_empty P
          ((Finset.card_eq_zero.mp hcs) ▸ (mem_simplePolesFinset_iff hω P).mpr h)
        have hm := (mem_higherPolesFinset_iff hω P).mpr (by omega)
        rw [hhigh_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact (Finset.mem_sdiff.mp hP).2 (by rcases hm with rfl | rfl | rfl <;> simp [S₀])
      have := kord_D_of_ord_ne_zero hDf₀ P (hDp P ▸ Finsupp.mem_support_iff.mp
        (Finset.mem_sdiff.mp hP).1); rw [kord_congr hf₀_D hDf₀ hω P] at this; rw [hDp]; omega
    have hval : ∑ P ∈ S₀, Dp P = 4 := by
      simp_rw [hDp]; rw [Finset.sum_insert (by simp [M₂.specialPlace_ne_inftyPlace]),
        Finset.sum_image (fun _ _ _ _ h ↦ M₂.specialPlace_injective h),
        hord_eq _ M₂.conjugatePlace_inftyPlace, hk_inf]
      rw [Finset.sum_congr rfl fun t _ ↦ by
        rw [hord_eq _ (M₂.conjugatePlace_specialPlace t), hk_sp t]]; simp [Fin.sum_univ_succ, k]
    change (Dp.support \ S₀).sum Dp + S₀.sum Dp = 0 at hdeg; linarith
  have hgen : IsGeneralType ω := (isGeneralType_iff _).mpr ⟨hω, hnot_exact,
    fun hexp ↦ Finset.notMem_empty _ ((key_proposition_exponential hexp hω).2.1 ▸ hT₂_high),
    fun hweier ↦ by have := (isHolomorphic_iff _).mp (key_proposition_weierstrass hweier) hω
                      (M₂.specialPlace 2)
                    rw [mem_higherPolesFinset_iff] at hT₂_high; omega⟩
  have hnew : IsNew ω := (isNew_iff _).mpr ⟨hω, fun hold ↦ by
    obtain ⟨Y, φ, η, hdeg, hη, hpb⟩ := (isOld_iff _).mp hold
    have hpb' : IsPullback φ _ η := (isPullback_iff φ _ η).mpr hpb
    have hd_le : φ.degree ≤ 21 := by
      have hbd := degree_le_of_isGeneralType φ hpb' hgen
      have hsum_k : ∑ P ∈ (kdiv hω).support, kord hω P = 2 := by
        have h := degree_kdiv hω; rw [M₂.genus_eq, Divisor.degree_eq_sum_support] at h
        have heq : ∀ P, (kdiv hω) P = kord hω P := coeff_kdiv hω
        simpa [placeDegree_eq_one E, heq] using h
      have hsupp : (kdiv hω).support = zerosFinset hω ∪ higherPolesFinset hω := by
        ext P; rw [WeilDivisor.mem_support_iff, coeff_kdiv, Finset.mem_union,
          mem_zerosFinset_iff, mem_higherPolesFinset_iff]
        refine ⟨fun h0 ↦ ?_, by omega⟩
        by_contra!; exact Finset.notMem_empty P ((Finset.card_eq_zero.mp hcs) ▸
          (mem_simplePolesFinset_iff hω P).mpr (by omega))
      have hsum_h : ∑ P ∈ higherPolesFinset hω, kord hω P = -36 := by
        rw [hhigh_eq, Finset.sum_insert (by simp [(M₂.specialPlace_ne_inftyPlace _).symm]),
          Finset.sum_pair (M₂.specialPlace_injective.ne (by decide)), hk_inf, hk_sp 2, hk_sp 3]
        decide
      rw [hsupp, Finset.sum_union (Finset.disjoint_left.mpr fun P h1 h2 ↦ by
        rw [mem_zerosFinset_iff] at h1; rw [mem_higherPolesFinset_iff] at h2; omega),
        hsum_h] at hsum_k; rw [hcz] at hbd; omega
    set Q₂ := restrictPlace φ (M₂.specialPlace 2); set Q₃ := restrictPlace φ (M₂.specialPlace 3)
    have he_eq (t : Fin 5) {p : ℕ} (htp : (t = 2 ∧ p = 13) ∨ (t = 3 ∧ p = 17)) :
        ramificationIndex φ (M₂.specialPlace t) = p := by
      have hp : Nat.Prime p := by rcases htp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      obtain ⟨ht_in, hk_p⟩ : M₂.specialPlace t ∈ higherPolesFinset hω ∧
          kord hω (M₂.specialPlace t) + 1 = -(p : ℤ) := by
        rcases htp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨(mem_higherPolesFinset_iff hω _).mpr
          (by rw [hk_sp]; decide), by rw [hk_sp]; decide⟩
      have hdvd := ramificationIndex_dvd_kord_add_one_natAbs hpb' hη hω (M₂.specialPlace t)
      rw [hk_p, Int.natAbs_neg, Int.natAbs_natCast] at hdvd
      by_contra hne; have h1 := ((Nat.dvd_prime hp).mp hdvd).resolve_right hne
      obtain ⟨P₁, hP₁_high, hP₁_ne, hmul⟩ := exists_higherPole_fiber_mul φ hη hpb' hdeg ht_in h1
      rw [hk_p] at hmul; rw [hhigh_eq] at hP₁_high
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP₁_high
      rcases htp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hP₁_high with rfl | rfl | rfl <;>
        first | (rw [hk_inf] at hmul; omega) | exact absurd rfl hP₁_ne |
          (rw [hk_sp, show k 3 = -10 from rfl] at hmul; omega) |
          (rw [hk_sp, show k 2 = -8 from rfl] at hmul; omega)
    have he₂_13 := he_eq 2 (Or.inl ⟨rfl, rfl⟩); have he₃_17 := he_eq 3 (Or.inr ⟨rfl, rfl⟩)
    have hQ₂₃ : Q₂ ≠ Q₃ := fun heq ↦ by
      have hsum := Finset.sum_le_sum_of_subset (f := ramificationIndex φ)
        (Finset.insert_subset ((mem_fiberPlaces_iff φ Q₂ _).mpr rfl)
          (Finset.singleton_subset_iff.mpr ((mem_fiberPlaces_iff φ Q₂ _).mpr heq.symm)))
      rw [Finset.sum_pair (M₂.specialPlace_injective.ne (by decide)),
        sum_ramificationIndex_fiberPlaces_eq_degree φ Q₂] at hsum; omega
    have hdeg_ge : 17 ≤ φ.degree := by
      rw [← sum_ramificationIndex_fiberPlaces_eq_degree φ Q₃, ← he₃_17]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ((mem_fiberPlaces_iff φ Q₃ _).mpr rfl)
    have hsub₂ : fiberPlaces φ Q₂ ⊆ {M₂.specialPlace 2, M₂.inftyPlace} := fun P hP ↦ by
      have hP_high := (obv_higher_pole hpb' hη hω).2.2 _
        ((obv_higher_pole hpb' hη hω).2.1 _ hT₂_high) _ hP
      rw [hhigh_eq] at hP_high; simp only [Finset.mem_insert, Finset.mem_singleton] at hP_high ⊢
      rcases hP_high with rfl | rfl | rfl
      exacts [Or.inr rfl, Or.inl rfl, absurd ((mem_fiberPlaces_iff φ Q₂ _).mp hP) hQ₂₃.symm]
    have hdeg_le : φ.degree ≤ 16 := by
      rw [← sum_ramificationIndex_fiberPlaces_eq_degree φ Q₂]
      by_cases hinf : M₂.inftyPlace ∈ fiberPlaces φ Q₂
      · have hmul := obv_fiber_mul hpb' hη hω ((mem_fiberPlaces_iff φ Q₂ _).mpr rfl) hinf
        rw [hk_sp 2, hk_inf, he₂_13, show k 2 = -8 from rfl] at hmul
        have hsum := Finset.sum_le_sum_of_subset (f := ramificationIndex φ) hsub₂
        rw [Finset.sum_pair (M₂.specialPlace_ne_inftyPlace 2), he₂_13] at hsum; omega
      · have hsum := Finset.sum_le_sum_of_subset (f := ramificationIndex φ) fun P hP ↦
          Finset.mem_singleton.mpr ((Finset.mem_insert.mp (hsub₂ hP)).resolve_right
            fun h ↦ hinf ((Finset.mem_singleton.mp h) ▸ hP))
        rw [Finset.sum_singleton, he₂_13] at hsum; omega
    omega⟩
  refine ⟨M₂, rfl, hω, hnew, hgen, hcz, hcs, hch, hk_inf, by rw [hk_sp 0]; decide,
    by rw [hk_sp 1]; decide, by rw [hk_sp 2]; decide, by rw [hk_sp 3]; decide,
    by rw [hk_sp 4]; decide, ordinaryPair_witness M₂ hc hce u w k 1 (Sum.inl 0) rfl rfl⟩

end Examples45

end Papers.arxiv_2408_00302
