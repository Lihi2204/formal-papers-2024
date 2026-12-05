module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Papers.arxiv_2401_17955.ProgressionObstruction

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.Int.Basic

/-!
# Locally Integer Polynomial Functions: Minimal Obstructions (Circuits)

This module formalizes the second half of Section 4 of Alexander Borisov,
*Locally Integer Polynomial Functions* (`arXiv:2401.17955`, lines 374–411): minimal obstructions
(circuits) to the LIP condition, non-integrality of the top-degree coefficient on a circuit,
divisibility of pairwise differences by its reduced denominator, uniqueness of the circuit
`{-1, 1}` on `2ℤ ∪ {-1, 1}`, infinitely many circuits for the triangular-number function on `ℤ`,
and characterizations of two-element and three-element circuits.

## Main declarations

* `Papers.arxiv_2401_17955.IsCircuit`, `Papers.arxiv_2401_17955.not_isLIP_iff_exists_isCircuit`:
  circuits as minimal finite obstructions to `IsLIP`.
* `Papers.arxiv_2401_17955.IsCircuit.coeff_card_sub_one_not_mem_range_intCast`,
  `Papers.arxiv_2401_17955.IsCircuit.den_dvd_sub`: non-integrality of the top-degree coefficient
  on a circuit and divisibility of pairwise differences by its reduced denominator.
* `Papers.arxiv_2401_17955.isCircuit_iff_eq_pair_of_nonLIP_on_exampleThreeSet`: uniqueness of
  `{-1, 1}` as a circuit for any non-LIP function on `2ℤ ∪ {-1, 1}` whose single-point punctures
  are LIP.
* `Papers.arxiv_2401_17955.infinite_circuits_triangularFun`: infinitude of circuits for
  `x ↦ triangularFun (x : ℤ)` on `Set.univ`.
* `Papers.arxiv_2401_17955.isCircuit_pair_iff`, `Papers.arxiv_2401_17955.evenTwoSet`,
  `Papers.arxiv_2401_17955.halfSqEven`, `Papers.arxiv_2401_17955.halfSqCircuit`,
  `Papers.arxiv_2401_17955.isCircuit_half_sq_even`: characterization of two-element circuits and a
  three-element circuit on `2ℤ`.

## Source correspondence

All references are to Section 4 of `main.tex` (lines 374–411):

* Definition 5 (lines 376–377) -> `IsCircuit`, `isCircuit_def`, `isCircuit_iff`,
  `IsCircuit.nonempty`, `IsCircuit.not_isLIP`, `not_isLIP_iff_exists_isCircuit`.
* Lemma 7 (lines 391–404) -> `IsCircuit.coeff_card_sub_one_not_mem_range_intCast`,
  `IsCircuit.den_dvd_sub`.
* Remark 8 (lines 406–407) -> `isCircuit_iff_eq_pair_of_nonLIP_on_exampleThreeSet`,
  `infinite_circuits_triangularFun`.
* Remark 9 (lines 409–410) -> `isCircuit_pair_iff`, `evenTwoSet`, `halfSqEven`,
  `halfSqCircuit`, `isCircuit_half_sq_even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17955

open Polynomial

private lemma monic_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*}
    (X : Finset ι) (v : ι → R) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).Monic :=
  Polynomial.monic_prod_of_monic X (fun z ↦ Polynomial.X - Polynomial.C (v z))
    fun z _ ↦ Polynomial.monic_X_sub_C (v z)

private lemma natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (X : Finset ι) (v : ι → R) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).natDegree = X.card := by
  simp [Polynomial.natDegree_prod_of_monic (h := fun z _ ↦ Polynomial.monic_X_sub_C (v z))]

private lemma coeff_card_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (X : Finset ι) (v : ι → R) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).coeff X.card = 1 := by
  rw [← natDegree_prod_X_sub_C X v, ← Polynomial.leadingCoeff,
    (monic_prod_X_sub_C X v).leadingCoeff]

private lemma prod_subtype_X_sub_C_mem_range_intCast {U : Set ℤ} (X : Finset U) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C ((z : ℤ) : ℚ))) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  refine ⟨∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℤ)), ?_⟩
  simp [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]

private lemma subtype_mem_range_intCast_of_C_mul_prod_mem_range_intCast {U : Set ℤ} {X : Finset U}
    {c : ℚ}
    (h : Polynomial.C c * ∏ z ∈ X, (Polynomial.X - Polynomial.C ((z : ℤ) : ℚ)) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    c ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q.coeff X.card, ?_⟩
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff X.card) hq
  simp only [Polynomial.coeff_C_mul, coeff_card_prod_X_sub_C, mul_one,
    Polynomial.coeff_map, Int.coe_castRingHom] at hc
  exact hc

private lemma C_mem_range_intCast_of_mem_range {c : ℚ} (hc : c ∈ Set.range (Int.cast : ℤ → ℚ)) :
    Polynomial.C c ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨n, rfl⟩ := hc
  exact ⟨Polynomial.C n, by simp⟩

private lemma add_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p + q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ + q₀, Polynomial.map_add _⟩

private lemma sub_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p - q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ - q₀, Polynomial.map_sub _⟩

private lemma mul_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p * q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ * q₀, Polynomial.map_mul _⟩

/-! ### Circuits and denominator divisibility -/

/-- A finite subset `X : Finset U` is a **circuit** for `f : U → ℤ` if the Lagrange interpolant
of `f` on `X` does not have integer coefficients, while its interpolant on `X.erase a` has integer
coefficients for every `a ∈ X`. -/
def IsCircuit {U : Set ℤ} (f : U → ℤ) (X : Finset U) : Prop :=
  (interpPolyOn f X ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) ∧
    ∀ a ∈ X, interpPolyOn f (X.erase a) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))

/-- Definitional unfolding of `IsCircuit`. -/
theorem isCircuit_def {U : Set ℤ} (f : U → ℤ) (X : Finset U) :
    IsCircuit f X =
      ((interpPolyOn f X ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) ∧
        ∀ a ∈ X, interpPolyOn f (X.erase a) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :=
  rfl

/-- Characterization of `IsCircuit`. -/
@[simp, grind =]
theorem isCircuit_iff {U : Set ℤ} {f : U → ℤ} {X : Finset U} :
    IsCircuit f X ↔
      (interpPolyOn f X ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) ∧
        ∀ a ∈ X, interpPolyOn f (X.erase a) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) :=
  Iff.rfl

/-- Every circuit for `f : U → ℤ` is nonempty. -/
theorem IsCircuit.nonempty {U : Set ℤ} {f : U → ℤ} {X : Finset U} (hX : IsCircuit f X) :
    X.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  apply hX.1
  rw [interpPolyOn_empty]
  exact ⟨0, Polynomial.map_zero _⟩

/-- If `f : U → ℤ` admits a circuit, then `f` is not LIP. -/
theorem IsCircuit.not_isLIP {U : Set ℤ} {f : U → ℤ} {X : Finset U} (hX : IsCircuit f X) :
    ¬ IsLIP f := fun hlip ↦
  hX.1 ((isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp hlip) X)

/-- A function `f : U → ℤ` fails `IsLIP` if and only if it admits a circuit `X : Finset U`. -/
theorem not_isLIP_iff_exists_isCircuit {U : Set ℤ} {f : U → ℤ} :
    ¬ IsLIP f ↔ ∃ X : Finset U, IsCircuit f X := by
  refine ⟨fun hnot ↦ ?_, fun ⟨X, hX⟩ ↦ hX.not_isLIP⟩
  rw [isLIP_iff_forall_interpPolyOn_mem_range_intCast, not_forall] at hnot
  classical
  have hex : ∃ n : ℕ, ∃ X : Finset U,
      X.card = n ∧ interpPolyOn f X ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    obtain ⟨X, hX⟩ := hnot
    exact ⟨X.card, X, rfl, hX⟩
  obtain ⟨X₀, hX₀_card, hX₀_not⟩ := Nat.find_spec hex
  refine ⟨X₀, hX₀_not, fun a ha ↦ ?_⟩
  by_contra ha_not
  have hlt : (X₀.erase a).card < Nat.find hex := by
    rw [← hX₀_card]; exact Finset.card_erase_lt_of_mem ha
  exact Nat.find_min hex hlt ⟨X₀.erase a, rfl, ha_not⟩

/-- **Lemma 7, Part 1**: if `X : Finset U` is a circuit for `f : U → ℤ`, then the coefficient of
`X ^ (X.card - 1)` in `interpPolyOn f X` is not an integer. -/
theorem IsCircuit.coeff_card_sub_one_not_mem_range_intCast {U : Set ℤ} {f : U → ℤ} {X : Finset U}
    (hX : IsCircuit f X) :
    ∀ n : ℤ, (n : ℚ) ≠ (interpPolyOn f X).coeff (X.card - 1) := by
  intro n hn
  obtain ⟨a, ha⟩ := hX.nonempty
  have hins := interpPolyOn_insert_eq f (Finset.notMem_erase a X)
  rw [Finset.insert_erase ha, Finset.card_erase_of_mem ha] at hins
  apply hX.1
  rw [hins, ← hn]
  exact add_mem_range_intCast (hX.2 a ha)
    (mul_mem_range_intCast (C_mem_range_intCast_of_mem_range ⟨n, rfl⟩)
      (prod_subtype_X_sub_C_mem_range_intCast (X.erase a)))

/-- **Lemma 7, Part 2**: if `X : Finset U` is a circuit for `f : U → ℤ` and `c` is the coefficient
of `X ^ (X.card - 1)` in `interpPolyOn f X`, then `c.den` divides `(a : ℤ) - (b : ℤ)` for all
`a, b ∈ X`. -/
theorem IsCircuit.den_dvd_sub {U : Set ℤ} {f : U → ℤ} {X : Finset U}
    (hX : IsCircuit f X) {a b : U} (ha : a ∈ X) (hb : b ∈ X) :
    (((interpPolyOn f X).coeff (X.card - 1)).den : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
  by_cases hab : a = b
  · subst hab; simp
  · classical
    let Y : Finset U := (X.erase a).erase b
    have haY : a ∉ Y := fun h ↦ Finset.notMem_erase a X (Finset.mem_of_mem_erase h)
    have hbY : b ∉ Y := Finset.notMem_erase b (X.erase a)
    have hins_a : insert a Y = X.erase b := by
      dsimp only [Y]
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, ha⟩)]
    have hins_b : insert b Y = X.erase a :=
      Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩)
    have hins_ab : insert a (insert b Y) = X := by rw [hins_b, Finset.insert_erase ha]
    have hcard : Y.card + 1 = X.card - 1 := by
      have h1 : (insert b Y).card = Y.card + 1 := Finset.card_insert_of_notMem hbY
      rw [hins_b, Finset.card_erase_of_mem ha] at h1
      exact h1.symm
    have hexch := interpPolyOn_insert_sub_interpPolyOn_insert f haY hbY hab
    rw [hins_ab, hins_a, hins_b, hcard] at hexch
    set c : ℚ := (interpPolyOn f X).coeff (X.card - 1)
    have hprod_mem : Polynomial.C (c * (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ))) *
        ∏ z ∈ Y, (Polynomial.X - Polynomial.C ((z : ℤ) : ℚ)) ∈
        Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
      rw [← hexch]; exact sub_mem_range_intCast (hX.2 b hb) (hX.2 a ha)
    obtain ⟨k, hk⟩ := subtype_mem_range_intCast_of_C_mul_prod_mem_range_intCast hprod_mem
    have hden_mul : (c.num : ℚ) * (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) = (k : ℚ) * (c.den : ℚ) := by
      rw [← Rat.mul_den_eq_num, mul_right_comm, hk]
    have hden_mulZ : c.num * ((a : ℤ) - (b : ℤ)) = k * (c.den : ℤ) := by exact_mod_cast hden_mul
    exact (Int.isCoprime_iff_nat_coprime.mpr c.reduced).symm.dvd_of_dvd_mul_left ⟨k, by linarith⟩

/-- **Remark 9, Part 1**: for distinct `a, b : U`, `{a, b}` is a circuit for `f : U → ℤ` if and
only if `(a : ℤ) - (b : ℤ)` does not divide `f a - f b`. -/
theorem isCircuit_pair_iff {U : Set ℤ} (f : U → ℤ) {a b : U} (hab : a ≠ b) :
    IsCircuit f {a, b} ↔ ¬ ((a : ℤ) - (b : ℤ) ∣ f a - f b) := by
  have herase_mem : ∀ x ∈ ({a, b} : Finset U),
      interpPolyOn f (({a, b} : Finset U).erase x) ∈
        Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hab), interpPolyOn_singleton]
      exact C_mem_range_intCast_of_mem_range ⟨f b, rfl⟩
    · rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm),
        interpPolyOn_singleton]
      exact C_mem_range_intCast_of_mem_range ⟨f a, rfl⟩
  rw [isCircuit_iff, and_iff_left herase_mem]
  have hins := interpPolyOn_insert_eq f (Finset.notMem_singleton.mpr hab)
  rw [Finset.card_singleton, interpPolyOn_singleton, Finset.prod_singleton] at hins
  set c : ℚ := (interpPolyOn f {a, b}).coeff 1
  have heval_a : (f a : ℚ) = (f b : ℚ) + c * (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) := by
    have hv := congrArg (fun p : Polynomial ℚ ↦ p.eval ((a : ℤ) : ℚ)) hins
    have hlhs : (interpPolyOn f {a, b}).eval ((a : ℤ) : ℚ) = (f a : ℚ) :=
      eval_interpPolyOn_of_mem f (Finset.mem_insert_self a {b})
    simpa [hlhs] using hv
  have hint_iff : interpPolyOn f {a, b} ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) ↔
      c ∈ Set.range (Int.cast : ℤ → ℚ) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨q.coeff 1, ?_⟩, fun hc ↦ ?_⟩
    · simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hq
    · rw [hins]
      exact add_mem_range_intCast (C_mem_range_intCast_of_mem_range ⟨f b, rfl⟩)
        (mul_mem_range_intCast (C_mem_range_intCast_of_mem_range hc)
          ⟨Polynomial.X - Polynomial.C (b : ℤ), by simp⟩)
  rw [hint_iff]
  refine not_iff_not.mpr ⟨fun ⟨k, hk⟩ ↦ ⟨k, Int.cast_injective (α := ℚ) ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · push_cast; rw [hk]; linarith
  · have hkQ : (f a : ℚ) - (f b : ℚ) = (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) * (k : ℚ) := by
      exact_mod_cast hk
    have hne0 : (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab)
    exact mul_left_cancel₀ hne0 (by linarith)

private lemma odd_finset_prod {ι : Type*} (S : Finset ι) (g : ι → ℤ)
    (hg : ∀ z ∈ S, Odd (g z)) : Odd (∏ z ∈ S, g z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).mul (ih fun z hz ↦ hg z (Finset.mem_insert_of_mem hz))

private lemma interpPolyOn_mem_range_of_notMem_sdiff {S : Set ℤ} (t : Set ℤ) {f : S → ℤ}
    (hf : IsLIP (fun x : (S \ t : Set ℤ) ↦ f (Set.inclusion Set.sdiff_subset x)))
    {Y : Finset S} (hY : ∀ y ∈ Y, (y : ℤ) ∉ t) :
    interpPolyOn f Y ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  classical
  let Y' : Finset (S \ t : Set ℤ) :=
    Y.attach.image (fun x ↦ ⟨(x.1 : ℤ), ⟨x.1.2, hY x.1 x.2⟩⟩)
  have hcomp := interpPolyOn_comp_inclusion (Set.sdiff_subset (s := S) (t := t)) f Y'
  have himg : Y'.image (Set.inclusion Set.sdiff_subset) = Y := by
    ext y
    simp only [Y', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, _, rfl⟩, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨(y : ℤ), ⟨y.2, hY y hy⟩⟩, ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, Subtype.ext rfl⟩
  rw [himg] at hcomp
  rw [← hcomp]
  exact (isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp hf) Y'

/-- **Remark 8**: for any non-LIP function `f : exampleThreeSet → ℤ` whose restrictions away
from `-1` and `1` are both LIP, the unique circuit for `f` is `{-1, 1}`. -/
theorem isCircuit_iff_eq_pair_of_nonLIP_on_exampleThreeSet {f : exampleThreeSet → ℤ}
    (hf1 : IsLIP (fun x : (exampleThreeSet \ {-1} : Set ℤ) ↦ f (Set.inclusion Set.sdiff_subset x)))
    (hf2 : IsLIP (fun x : (exampleThreeSet \ {1} : Set ℤ) ↦ f (Set.inclusion Set.sdiff_subset x)))
    (hnot : ¬ IsLIP f) (X : Finset exampleThreeSet) :
    IsCircuit f X ↔
      X = {⟨-1, Or.inr (Or.inl rfl)⟩, ⟨1, Or.inr (Or.inr rfl)⟩} := by
  classical
  let a₀ : exampleThreeSet := ⟨-1, Or.inr (Or.inl rfl)⟩
  let b₀ : exampleThreeSet := ⟨1, Or.inr (Or.inr rfl)⟩
  have hab₀ : a₀ ≠ b₀ := by decide
  have hmiss1 : ∀ {Y : Finset exampleThreeSet}, a₀ ∉ Y →
      interpPolyOn f Y ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := fun haY ↦
    interpPolyOn_mem_range_of_notMem_sdiff {-1} hf1 fun y hy hy1 ↦
      haY ((Subtype.ext (Set.mem_singleton_iff.mp hy1) : y = a₀) ▸ hy)
  have hmiss2 : ∀ {Y : Finset exampleThreeSet}, b₀ ∉ Y →
      interpPolyOn f Y ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := fun hbY ↦
    interpPolyOn_mem_range_of_notMem_sdiff {1} hf2 fun y hy hy1 ↦
      hbY ((Subtype.ext (Set.mem_singleton_iff.mp hy1) : y = b₀) ▸ hy)
  have hnot_dvd : ¬ ((a₀ : ℤ) - (b₀ : ℤ) ∣ f a₀ - f b₀) := by
    intro hdvd
    have hdvd2 : (2 : ℤ) ∣ f b₀ - f a₀ := by
      have hsub : (a₀ : ℤ) - (b₀ : ℤ) = -2 := by decide
      rw [hsub] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      calc
        f b₀ - f a₀ = -(f a₀ - f b₀) := by ring
        _ = -(-2 * k) := by rw [hk]
        _ = 2 * k := by ring
    apply hnot
    rw [isLIP_iff_forall_interpPolyOn_mem_range_intCast]
    intro Y
    by_cases haY : a₀ ∈ Y
    · by_cases hbY : b₀ ∈ Y
      · let S : Finset exampleThreeSet := (Y.erase a₀).erase b₀
        have haS : a₀ ∉ S := fun h ↦ Finset.notMem_erase a₀ Y (Finset.mem_of_mem_erase h)
        have hbS : b₀ ∉ S := Finset.notMem_erase b₀ (Y.erase a₀)
        have hins_a : insert a₀ S = Y.erase b₀ := by
          dsimp only [S]
          rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hab₀, haY⟩)]
        have hins_b : insert b₀ S = Y.erase a₀ :=
          Finset.insert_erase (Finset.mem_erase.mpr ⟨hab₀.symm, hbY⟩)
        have hins_ab : insert a₀ (insert b₀ S) = Y := by rw [hins_b, Finset.insert_erase haY]
        obtain ⟨pa, hpa⟩ :=
          hmiss2 (Y := insert a₀ S) (by rw [hins_a]; exact Finset.notMem_erase b₀ Y)
        obtain ⟨pb, hpb⟩ :=
          hmiss1 (Y := insert b₀ S) (by rw [hins_b]; exact Finset.notMem_erase a₀ Y)
        obtain ⟨ps, hps⟩ := hmiss1 (Y := S) haS
        let α : ℤ := pa.coeff S.card
        let β : ℤ := pb.coeff S.card
        have hpa_eq :
            pa = ps + Polynomial.C α * ∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ)) := by
          apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
            hpa, hps, interpPolyOn_insert_eq f haS]
          have hc : (interpPolyOn f (insert a₀ S)).coeff S.card = (α : ℚ) := by
            rw [← hpa, Polynomial.coeff_map, Int.coe_castRingHom]
          simp [α, hc]
        have hpb_eq :
            pb = ps + Polynomial.C β * ∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ)) := by
          apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
            hpb, hps, interpPolyOn_insert_eq f hbS]
          have hc : (interpPolyOn f (insert b₀ S)).coeff S.card = (β : ℚ) := by
            rw [← hpb, Polynomial.coeff_map, Int.coe_castRingHom]
          simp [β, hc]
        have heval_pa : ∀ x ∈ insert a₀ S, pa.eval (x : ℤ) = f x := by
          intro x hx
          apply Int.cast_injective (α := ℚ)
          have hv := congrArg (fun p : Polynomial ℚ ↦ p.eval ((x : ℤ) : ℚ)) hpa
          simpa [eval_interpPolyOn_of_mem f hx] using hv
        have heval_pb : ∀ x ∈ insert b₀ S, pb.eval (x : ℤ) = f x := by
          intro x hx
          apply Int.cast_injective (α := ℚ)
          have hv := congrArg (fun p : Polynomial ℚ ↦ p.eval ((x : ℤ) : ℚ)) hpb
          simpa [eval_interpPolyOn_of_mem f hx] using hv
        have heven_S : ∀ z ∈ S, Even (z : ℤ) := by
          intro z hz
          rcases z.2 with hz_even | hz_neg | hz_pos
          · exact hz_even
          · exact absurd (Subtype.ext hz_neg : z = a₀) (fun h ↦ haS (h ▸ hz))
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hz_pos) : z = b₀)
              (fun h ↦ hbS (h ▸ hz))
        have hprod_a_odd :
            Odd ((∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))).eval (a₀ : ℤ)) := by
          rw [Polynomial.eval_prod]
          refine odd_finset_prod S _ fun z hz ↦ ?_
          obtain ⟨m, hm⟩ := heven_S z hz
          refine ⟨-m - 1, ?_⟩
          have ha_val : (a₀ : ℤ) = -1 := rfl
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ha_val, hm]; ring
        have hprod_b_odd :
            Odd ((∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))).eval (b₀ : ℤ)) := by
          rw [Polynomial.eval_prod]
          refine odd_finset_prod S _ fun z hz ↦ ?_
          obtain ⟨m, hm⟩ := heven_S z hz
          refine ⟨-m, ?_⟩
          have hb_val : (b₀ : ℤ) = 1 := rfl
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hb_val, hm]; ring
        have hps_mod : (2 : ℤ) ∣ ps.eval (b₀ : ℤ) - ps.eval (a₀ : ℤ) := by
          have hb_val : (b₀ : ℤ) = 1 := rfl
          have ha_val : (a₀ : ℤ) = -1 := rfl
          rw [hb_val, ha_val]
          simpa using Polynomial.sub_dvd_eval_sub (1 : ℤ) (-1 : ℤ) ps
        have hfa : f a₀ = ps.eval (a₀ : ℤ) +
            α * (∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))).eval (a₀ : ℤ) := by
          rw [← heval_pa a₀ (Finset.mem_insert_self a₀ S), hpa_eq]; simp
        have hfb : f b₀ = ps.eval (b₀ : ℤ) +
            β * (∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))).eval (b₀ : ℤ) := by
          rw [← heval_pb b₀ (Finset.mem_insert_self b₀ S), hpb_eq]; simp
        have hdvd_ba : (2 : ℤ) ∣ β - α := by
          obtain ⟨ka, hka⟩ := hprod_a_odd
          obtain ⟨kb, hkb⟩ := hprod_b_odd
          obtain ⟨ks, hks⟩ := hps_mod
          obtain ⟨kf, hkf⟩ := hdvd2
          refine ⟨kf - ks - β * kb + α * ka, ?_⟩
          calc
            β - α = (f b₀ - f a₀) - (ps.eval (b₀ : ℤ) - ps.eval (a₀ : ℤ)) -
                β * ((∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))).eval (b₀ : ℤ) - 1) +
                α * ((∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))).eval (a₀ : ℤ) - 1) := by
              rw [hfa, hfb]; ring
            _ = 2 * (kf - ks - β * kb + α * ka) := by rw [hkf, hks, hkb, hka]; ring
        obtain ⟨k, hk⟩ := hdvd_ba
        let Q : Polynomial ℤ :=
          ps + (Polynomial.C k * Polynomial.X + Polynomial.C (α + k)) *
            ∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))
        have hQ_eval : ∀ x ∈ Y, Q.eval (x : ℤ) = f x := by
          intro x hx
          rw [← hins_ab] at hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxS
          · rw [hfa]
            simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, show (a₀ : ℤ) = -1 from rfl]
            ring
          · rw [hfb]
            simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, show (b₀ : ℤ) = 1 from rfl]
            have hβ : α + 2 * k = β := by linarith
            rw [← hβ]; ring
          · have hprod0 : (∏ z ∈ S, (Polynomial.X - Polynomial.C (z : ℤ))).eval (x : ℤ) = 0 := by
              rw [Polynomial.eval_prod]
              exact Finset.prod_eq_zero hxS (by simp)
            rw [(heval_pa x (Finset.mem_insert_of_mem hxS)).symm, hpa_eq]
            simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, hprod0, mul_zero, add_zero]
        have hdeg : (interpPolyOn f Y).degree < (Y.image Subtype.val).card := by
          rw [Finset.card_image_of_injective Y Subtype.coe_injective]
          exact degree_interpPolyOn_lt f Y
        refine mem_range_map_intCast_of_degree_lt_of_eval_eq (Y.image Subtype.val)
          (interpPolyOn f Y) hdeg Q fun z hz ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [eval_interpPolyOn_of_mem f hx, hQ_eval x hx]
      · exact hmiss2 hbY
    · exact hmiss1 haY
  have hpair_circ : IsCircuit f {a₀, b₀} := (isCircuit_pair_iff f hab₀).mpr hnot_dvd
  constructor
  · intro hX
    have haX : a₀ ∈ X := by by_contra h; exact hX.1 (hmiss1 h)
    have hbX : b₀ ∈ X := by by_contra h; exact hX.1 (hmiss2 h)
    have hsub : ({a₀, b₀} : Finset exampleThreeSet) ⊆ X :=
      Finset.insert_subset haX (Finset.singleton_subset_iff.mpr hbX)
    by_contra hne
    have hssub : ({a₀, b₀} : Finset exampleThreeSet) ⊂ X := lt_of_le_of_ne hsub (Ne.symm hne)
    obtain ⟨z, hzX, hz_not⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨p, hp⟩ := hX.2 z hzX
    have hsub_erase : ({a₀, b₀} : Finset exampleThreeSet) ⊆ X.erase z := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, hsub hw⟩
      rintro rfl; exact hz_not hw
    apply hpair_circ.1
    have hdeg : (interpPolyOn f {a₀, b₀}).degree <
        (({a₀, b₀} : Finset exampleThreeSet).image Subtype.val).card := by
      rw [Finset.card_image_of_injective _ Subtype.coe_injective]
      exact degree_interpPolyOn_lt f {a₀, b₀}
    refine mem_range_map_intCast_of_degree_lt_of_eval_eq
      (({a₀, b₀} : Finset exampleThreeSet).image Subtype.val)
      (interpPolyOn f {a₀, b₀}) hdeg p fun w hw ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    rw [eval_interpPolyOn_of_mem f hy]
    have hv := congrArg (fun q : Polynomial ℚ ↦ q.eval ((y : ℤ) : ℚ)) hp
    rw [eval_interpPolyOn_of_mem f (hsub_erase hy), show ((y : ℤ) : ℚ) = Int.castRingHom ℚ (y : ℤ)
      from rfl, Polynomial.eval_map, Polynomial.eval₂_at_apply, Int.coe_castRingHom] at hv
    exact hv.symm
  · rintro rfl; exact hpair_circ

/-- **Remark 8, Part 2**: the function `x ↦ triangularFun (x : ℤ)` on `Set.univ` admits
infinitely many circuits, witnessed by `{0, 2k + 2}` for `k : ℕ`. -/
theorem infinite_circuits_triangularFun :
    {X : Finset (Set.univ : Set ℤ) |
      IsCircuit (fun x ↦ triangularFun (x : ℤ)) X}.Infinite := by
  let C : ℕ → Finset (Set.univ : Set ℤ) :=
    fun k ↦ {⟨0, trivial⟩, ⟨2 * (k : ℤ) + 2, trivial⟩}
  have hC_inj : Function.Injective C := by
    intro k₁ k₂ hk
    have hmem : (⟨2 * (k₁ : ℤ) + 2, trivial⟩ : (Set.univ : Set ℤ)) ∈ C k₂ := by
      rw [← hk]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [C, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    omega
  have hC_mem : ∀ k : ℕ, IsCircuit (fun x ↦ triangularFun (x : ℤ)) (C k) := by
    intro k
    let a : (Set.univ : Set ℤ) := ⟨0, trivial⟩
    let b : (Set.univ : Set ℤ) := ⟨2 * (k : ℤ) + 2, trivial⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Subtype.val h
      dsimp only [a, b] at hv
      omega
    refine (isCircuit_pair_iff (fun x ↦ triangularFun (x : ℤ)) hab).mpr ?_
    rintro ⟨m, hm⟩
    have htri0 : triangularFun (a : ℤ) = 0 := by simp [a, triangularFun_def]
    have h2b : 2 * triangularFun (b : ℤ) = (2 * ((k : ℤ) + 1)) * (2 * (k : ℤ) + 3) := by
      rw [two_mul_triangularFun]
      dsimp only [b]
      ring
    have htb : triangularFun (b : ℤ) = ((k : ℤ) + 1) * (2 * (k : ℤ) + 3) := by linarith
    have hab_eq : (a : ℤ) - (b : ℤ) = -(2 * ((k : ℤ) + 1)) := by
      dsimp only [a, b]
      ring
    rw [htri0, htb, hab_eq] at hm
    have hmul : ((k : ℤ) + 1) * (2 * (k : ℤ) + 3) = ((k : ℤ) + 1) * (2 * m) := by linarith
    have h2odd : 2 * (k : ℤ) + 3 = 2 * m := mul_left_cancel₀ (by omega) hmul
    omega
  exact (Set.infinite_range_of_injective hC_inj).mono (Set.range_subset_iff.mpr hC_mem)

/-- The set `2ℤ` of even integers. -/
def evenTwoSet : Set ℤ := {x : ℤ | Even x}

/-- The function `x ↦ x^2 / 2` on `2ℤ`. -/
def halfSqEven (x : evenTwoSet) : ℤ := (x : ℤ) ^ 2 / 2

/-- The three-element subset `{-2, 0, 2}` of `2ℤ`. -/
def halfSqCircuit : Finset evenTwoSet := {⟨-2, ⟨-1, rfl⟩⟩, ⟨0, ⟨0, rfl⟩⟩, ⟨2, ⟨1, rfl⟩⟩}

private lemma interpPolyOn_pair_mem_range_of_eval {U : Set ℤ} (f : U → ℤ) {x y : U} (hxy : x ≠ y)
    (p : Polynomial ℤ) (hdeg : (p.map (Int.castRingHom ℚ)).degree < 2)
    (hx : p.eval (x : ℤ) = f x) (hy : p.eval (y : ℤ) = f y) :
    interpPolyOn f {x, y} ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  refine ⟨p, eq_interpPolyOn_of_degree_lt_of_eval_eq ?_ fun z hz ↦ ?_⟩
  · rwa [Finset.card_pair hxy, Nat.cast_two]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzx | hzy
    · rw [hzx, show ((x : ℤ) : ℚ) = Int.castRingHom ℚ (x : ℤ) from rfl,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, Int.coe_castRingHom, hx]
    · rw [hzy, show ((y : ℤ) : ℚ) = Int.castRingHom ℚ (y : ℤ) from rfl,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, Int.coe_castRingHom, hy]

/-- **Remark 9, Part 2**: for `f(x) = x^2 / 2` on `U = 2ℤ`, the subset `{-2, 0, 2}` is a
three-element circuit. -/
theorem isCircuit_half_sq_even : IsCircuit halfSqEven halfSqCircuit := by
  let a : evenTwoSet := ⟨-2, ⟨-1, rfl⟩⟩
  let b : evenTwoSet := ⟨0, ⟨0, rfl⟩⟩
  let c : evenTwoSet := ⟨2, ⟨1, rfl⟩⟩
  have hab : a ≠ b := by decide
  have hac : a ≠ c := by decide
  have hbc : b ≠ c := by decide
  have hpoly : interpPolyOn halfSqEven halfSqCircuit = (1 / 2 : ℚ) • Polynomial.X ^ 2 := by
    symm
    refine eq_interpPolyOn_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_
    · have hdeg : ((1 / 2 : ℚ) • (Polynomial.X : Polynomial ℚ) ^ 2).degree ≤ 2 :=
        (Polynomial.degree_smul_le _ _).trans
          (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_le_coe.mpr (le_refl 2))
      rw [show halfSqCircuit.card = 3 by decide]
      exact lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (by decide))
    · simp only [halfSqCircuit, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [halfSqEven]
  refine ⟨?_, ?_⟩
  · rw [hpoly]
    rintro ⟨q, hq⟩
    have hc : (q.coeff 2 : ℚ) = 1 / 2 := by
      simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) hq
    have h2 : (2 : ℤ) * q.coeff 2 = 1 := by
      exact_mod_cast (show (2 : ℚ) * (q.coeff 2 : ℚ) = 1 by linarith)
    omega
  · intro x hx
    simp only [halfSqCircuit, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc
    · rw [hxa, show halfSqCircuit.erase a = {b, c} by decide]
      exact interpPolyOn_pair_mem_range_of_eval halfSqEven hbc Polynomial.X
        (by rw [Polynomial.map_X, Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by decide))
        (by norm_num [b, halfSqEven]) (by norm_num [c, halfSqEven])
    · rw [hxb, show halfSqCircuit.erase b = {a, c} by decide]
      refine interpPolyOn_pair_mem_range_of_eval halfSqEven hac (Polynomial.C 2) ?_
        (by norm_num [a, halfSqEven]) (by norm_num [c, halfSqEven])
      rw [Polynomial.map_C]
      exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
    · rw [hxc, show halfSqCircuit.erase c = {a, b} by decide]
      refine interpPolyOn_pair_mem_range_of_eval halfSqEven hab
        (Polynomial.C (-1 : ℤ) * Polynomial.X : Polynomial ℤ) ?_
        (by norm_num [a, halfSqEven]) (by norm_num [b, halfSqEven])
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
        (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X.le) (by decide))

end Papers.arxiv_2401_17955
