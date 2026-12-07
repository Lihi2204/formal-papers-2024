module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darsana N, S. S. Rout, "Zeros and $S$-units
   in sums of terms of recurrence sequences in function fields", arXiv:2408.09448,
   https://arxiv.org/abs/2408.09448. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.BinetOperator
public import PaperLib.FieldTheory.FunctionField.BrownawellMasser
public import PaperLib.NumberTheory.FunctionField.ShiftedUnitGcd
public import Mathlib.FieldTheory.SplittingField.Construction

import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.FieldTheory.FunctionField.ConstantField

/-!
# Function-Field Heights, Multiplicative Independence, and Simple Recurrences

This module develops the preliminary projective-height, height-calculus, Brownawell–Masser,
multiplicative-independence, and linear-recurrence infrastructure for Darsana N and S. S. Rout,
*"Zeros and $S$-units in sums of terms of recurrence sequences in function fields"*
(`arXiv:2408.09448v2`, `main.tex`, Sections 1 and 3), all proved
under standard Lean axioms on canonical `PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2408.09448».projectiveHeightSupport`, `placeMinOrd`, `projectiveHeight`,
  `projectiveHeight_zero`, `projectiveHeight_one_pair`, `projectiveHeight_smul`: projective
  function-field height in `WithTop ℕ` agreeing with `TauCeti.Divisor.extGlobalHeight` on `(1, f)`.
* `Papers.«arxiv-2408.09448».height_inv`, `height_add_le`, `sub_height_le_add`,
  `height_mul_le`, `sub_height_le_mul`, `height_div_le`, `sub_height_le_div`, `height_zpow`,
  `height_eq_zero_iff`, `height_poly_aeval`: the six height properties of
  `TauCeti.Divisor.globalHeight` on `Lˣ` (Lemma 3.1).
* `Papers.«arxiv-2408.09448».brownawellMasser_sUnit_bound`,
  `Papers.«arxiv-2408.09448».brownawellMasser_minimal_zeroSum_bound`:
  Brownawell–Masser $S$-unit height inequality and minimal subsum bridge (Proposition 3.2).
* `Papers.«arxiv-2408.09448».PairwiseMulIndepModConst`,
  `Papers.«arxiv-2408.09448».exists_max_le_of_height_zpow_div_le`: pairwise multiplicative
  independence modulo constants (`TauCeti.IsMulIndepModConstants`) and the two-variable height
  bound `max n m ≤ C` from `h(γ^n / δ^m) ≤ M` (Lemma 3.3).
* `Papers.«arxiv-2408.09448».IsNonDegenerate`,
  `Papers.«arxiv-2408.09448».existsUnique_binetCoeff_of_simpleRecurrence`,
  `Papers.«arxiv-2408.09448».splittingField_isFunctionField`: non-degeneracy, distinct-root Binet
  recovery, and splitting-field function-field structure (Section 1).

## Source correspondence

* `main.tex` (`arXiv:2408.09448v2`):
  * Section 1 (`\label{eq4}`–`\label{eq6}`): `IsNonDegenerate`,
    `existsUnique_binetCoeff_of_simpleRecurrence`, `splittingField_isFunctionField`.
  * Section 3 (`\label{eq1}`–`\label{eq2}`): `projectiveHeight`, `projectiveHeight_one_pair`,
    `projectiveHeight_smul`.
  * Section 3, Lemma 3.1 (`\label{lem1}`): `height_inv`, `height_add_le`, `sub_height_le_add`,
    `height_mul_le`, `sub_height_le_mul`, `height_zpow`, `height_eq_zero_iff`, `height_poly_aeval`.
  * Section 3, Proposition 3.2 (`\label{browthm}`): `brownawellMasser_sUnit_bound`,
    `brownawellMasser_minimal_zeroSum_bound`.
  * Section 3, Lemma 3.3 (`\label{lem2}`): `exists_max_le_of_height_zpow_div_le`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial TauCeti AlgebraicGeometry
open scoped BigOperators IntermediateField

namespace Papers.arxiv_2408_09448

/-! ### 1. Projective function-field height (Section 3, `\label{eq1}`–`\label{eq2}`) -/

section ProjectiveHeight

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Finite set of places where at least one nonzero coordinate of `u : Fin n → L` has nonzero
valuation order. -/
def projectiveHeightSupport (hL : IsFunctionField k L) {n : ℕ} (u : Fin n → L) :
    Finset (Place k L) :=
  let : DecidableEq (Place k L) := Classical.decEq (Place k L)
  Finset.univ.biUnion fun i ↦
    @dite _ (u i = 0) (Classical.propDecidable (u i = 0))
      (fun _ ↦ (∅ : Finset (Place k L)))
      (fun hi ↦ (Divisor.principal hL (Units.mk0 (u i) hi)).support)

/-- Defining formula for `projectiveHeightSupport`. -/
theorem projectiveHeightSupport_def (hL : IsFunctionField k L) {n : ℕ} (u : Fin n → L) :
    projectiveHeightSupport hL u =
      @Finset.biUnion (Fin n) (Place k L) (Classical.decEq (Place k L)) Finset.univ (fun i ↦
        @dite _ (u i = 0) (Classical.propDecidable (u i = 0))
          (fun _ ↦ (∅ : Finset (Place k L)))
          (fun hi ↦ (Divisor.principal hL (Units.mk0 (u i) hi)).support)) := rfl

private theorem mem_projectiveHeightSupport_iff (hL : IsFunctionField k L) {n : ℕ} (u : Fin n → L)
    (P : Place k L) :
    P ∈ projectiveHeightSupport hL u ↔ ∃ i : Fin n, u i ≠ 0 ∧ P.ord (u i) ≠ 0 := by
  classical
  rw [projectiveHeightSupport_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with h0
    · simp at hi
    · rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal] at hi
      exact ⟨i, h0, hi⟩
  · rintro ⟨i, h0, hord⟩
    refine ⟨i, ?_⟩
    rw [@dite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false h0),
      WeilDivisor.mem_support_iff, Divisor.coeff_principal]
    exact hord

/-- Minimum valuation order `min_{u_i ≠ 0} ord_P(u_i)` of a tuple `u : Fin n → L` at place `P`
(totalized to `0` on the all-zero tuple). -/
def placeMinOrd (P : Place k L) {n : ℕ} (u : Fin n → L) : ℤ :=
  @dite _ (∃ i : Fin n, u i ≠ 0) (Classical.propDecidable (∃ i : Fin n, u i ≠ 0))
    (fun h ↦
      let : DecidablePred (fun i : Fin n ↦ u i ≠ 0) := Classical.decPred _
      let s := (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).image fun i ↦ P.ord (u i)
      s.min' (Finset.Nonempty.image (by
        obtain ⟨i, hi⟩ := h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) _))
    (fun _ ↦ 0)

/-- Defining formula for `placeMinOrd`. -/
theorem placeMinOrd_def (P : Place k L) {n : ℕ} (u : Fin n → L) :
    placeMinOrd P u =
      @dite _ (∃ i : Fin n, u i ≠ 0) (Classical.propDecidable (∃ i : Fin n, u i ≠ 0))
        (fun h ↦
          let : DecidablePred (fun i : Fin n ↦ u i ≠ 0) := Classical.decPred _
          let s := (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).image fun i ↦ P.ord (u i)
          s.min' (Finset.Nonempty.image (by
            obtain ⟨i, hi⟩ := h
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) _))
        (fun _ ↦ 0) := rfl

private theorem placeMinOrd_le (P : Place k L) {n : ℕ} {u : Fin n → L} {i : Fin n}
    (hi : u i ≠ 0) :
    placeMinOrd P u ≤ P.ord (u i) := by
  have hex : ∃ j : Fin n, u j ≠ 0 := ⟨i, hi⟩
  rw [placeMinOrd_def,
    @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hex)]
  let : DecidablePred (fun j : Fin n ↦ u j ≠ 0) := Classical.decPred _
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

private theorem exists_eq_placeMinOrd (P : Place k L) {n : ℕ} {u : Fin n → L}
    (hu : ∃ i : Fin n, u i ≠ 0) :
    ∃ i : Fin n, u i ≠ 0 ∧ P.ord (u i) = placeMinOrd P u := by
  rw [placeMinOrd_def,
    @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hu)]
  let : DecidablePred (fun j : Fin n ↦ u j ≠ 0) := Classical.decPred _
  let s : Finset ℤ := (Finset.univ.filter fun j : Fin n ↦ u j ≠ 0).image fun j ↦ P.ord (u j)
  have hmem : s.min' (Finset.Nonempty.image (by
      obtain ⟨i, hi⟩ := hu
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) _) ∈ s :=
    Finset.min'_mem s _
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨i, (Finset.mem_filter.mp hi).2, heq⟩

private theorem placeMinOrd_eq_zero_of_notMem (hL : IsFunctionField k L) {n : ℕ} {u : Fin n → L}
    (hu : ∃ i : Fin n, u i ≠ 0) {P : Place k L} (hP : P ∉ projectiveHeightSupport hL u) :
    placeMinOrd P u = 0 := by
  obtain ⟨i, hi, heq⟩ := exists_eq_placeMinOrd P hu
  rw [← heq]
  by_contra hne
  exact hP ((mem_projectiveHeightSupport_iff hL u P).mpr ⟨i, hi, hne⟩)

private theorem sum_ord_eq_zero_of_subset (hL : IsFunctionField k L) (z : Lˣ)
    {S : Finset (Place k L)} (hS : (Divisor.principal hL z).support ⊆ S) :
    ∑ P ∈ S, P.ord (z : L) * (P.degree : ℤ) = 0 := by
  rw [← Finset.sum_subset hS fun P _ hnot ↦ by
    rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal, not_not] at hnot
    simp [hnot]]
  have hdeg := Divisor.degree_principal hL z
  rw [Divisor.degree_eq_sum_support] at hdeg
  change ∑ P ∈ (Divisor.principal hL z).support,
    (Divisor.principal hL z).coeff P * (P.degree : ℤ) = 0 at hdeg
  simpa only [Divisor.coeff_principal] using hdeg

private theorem sum_placeMinOrd_mul_degree_nonpos (hL : IsFunctionField k L) {n : ℕ}
    {u : Fin n → L} (hu : ∃ i : Fin n, u i ≠ 0) :
    ∑ P ∈ projectiveHeightSupport hL u, placeMinOrd P u * (P.degree : ℤ) ≤ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hu
  let z : Lˣ := Units.mk0 (u i₀) hi₀
  have hle : ∑ P ∈ projectiveHeightSupport hL u, placeMinOrd P u * (P.degree : ℤ) ≤
      ∑ P ∈ projectiveHeightSupport hL u, P.ord (u i₀) * (P.degree : ℤ) :=
    Finset.sum_le_sum fun P _ ↦
      mul_le_mul_of_nonneg_right (placeMinOrd_le P hi₀) (Int.natCast_nonneg _)
  have hsub : (Divisor.principal hL z).support ⊆ projectiveHeightSupport hL u := fun P hP ↦ by
    rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal] at hP
    exact (mem_projectiveHeightSupport_iff hL u P).mpr ⟨i₀, hi₀, hP⟩
  exact hle.trans_eq (sum_ord_eq_zero_of_subset hL z hsub)

/-- **Projective function-field height** `ℋ(u₁, …, uₙ) = -∑_ν deg(ν) min_i ν(uᵢ) ∈ ℕ ∪ {∞}`
of a tuple `u : Fin n → L`, taking `⊤` on the all-zero tuple. -/
def projectiveHeight (hL : IsFunctionField k L) {n : ℕ} (u : Fin n → L) : WithTop ℕ :=
  @dite _ (∃ i : Fin n, u i ≠ 0) (Classical.propDecidable (∃ i : Fin n, u i ≠ 0))
    (fun _ ↦
      ((-∑ P ∈ projectiveHeightSupport hL u, placeMinOrd P u * (P.degree : ℤ)).toNat : WithTop ℕ))
    (fun _ ↦ (⊤ : WithTop ℕ))

/-- Defining formula for `projectiveHeight`. -/
theorem projectiveHeight_def (hL : IsFunctionField k L) {n : ℕ} (u : Fin n → L) :
    projectiveHeight hL u =
      @dite _ (∃ i : Fin n, u i ≠ 0) (Classical.propDecidable (∃ i : Fin n, u i ≠ 0))
        (fun _ ↦
          ((-∑ P ∈ projectiveHeightSupport hL u,
            placeMinOrd P u * (P.degree : ℤ)).toNat : WithTop ℕ))
        (fun _ ↦ (⊤ : WithTop ℕ)) := rfl

/-- The projective height of `(0, …, 0)` is `⊤`. -/
@[simp, grind =]
theorem projectiveHeight_zero (hL : IsFunctionField k L) (n : ℕ) :
    projectiveHeight hL (0 : Fin n → L) = (⊤ : WithTop ℕ) := by
  have hne : ¬ ∃ i : Fin n, (0 : Fin n → L) i ≠ 0 := by simp
  rw [projectiveHeight_def,
    @dite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hne)]

/-- **Affine-projective height compatibility**: for any `f : Lˣ`,
`ℋ(1, f) = ĥ_{L/k}(f) = h_{L/k}(f)`. -/
@[simp]
theorem projectiveHeight_one_pair (hL : IsFunctionField k L) (f : Lˣ) :
    projectiveHeight hL ![1, (f : L)] = Divisor.extGlobalHeight hL (f : L) := by
  classical
  have hex : ∃ i : Fin 2, (![1, (f : L)] : Fin 2 → L) i ≠ 0 := ⟨0, one_ne_zero⟩
  rw [projectiveHeight_def,
    @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hex),
    Divisor.extGlobalHeight_coe_units]
  congr 1
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr (sum_placeMinOrd_mul_degree_nonpos hL hex)),
    Divisor.natCast_globalHeight_eq_degree_poles hL f, Divisor.degree_eq_sum_support]
  have hmin : ∀ P : Place k L,
      placeMinOrd P ![1, (f : L)] = -max (-P.ord (f : L)) 0 := fun P ↦ by
    have h0 : placeMinOrd P ![1, (f : L)] ≤ 0 := by
      simpa using placeMinOrd_le P (u := ![1, (f : L)]) (i := 0) one_ne_zero
    have h1 : placeMinOrd P ![1, (f : L)] ≤ P.ord (f : L) := by
      simpa using placeMinOrd_le P (u := ![1, (f : L)]) (i := 1) f.ne_zero
    obtain ⟨i, _, hi⟩ := exists_eq_placeMinOrd P hex
    fin_cases i
    · change P.ord (1 : L) = placeMinOrd P ![1, (f : L)] at hi
      rw [P.ord_one] at hi
      omega
    · change P.ord (f : L) = placeMinOrd P ![1, (f : L)] at hi
      omega
  have hsupp_sub : (Divisor.poles hL f).support ⊆ projectiveHeightSupport hL ![1, (f : L)] :=
    fun P hP ↦ (mem_projectiveHeightSupport_iff hL _ P).mpr
      ⟨1, f.ne_zero, ((Divisor.mem_support_poles_iff hL).mp hP).ne⟩
  rw [← Finset.sum_subset hsupp_sub (f := fun P : Place k L ↦ placeMinOrd P ![1, (f : L)] *
      (P.degree : ℤ)) fun P _ hnot ↦ by
    have hnot_neg : ¬ P.ord (f : L) < 0 := fun hlt ↦
      hnot ((Divisor.mem_support_poles_iff hL).mpr hlt)
    rw [hmin P]
    have hmax0 : max (-P.ord (f : L)) 0 = 0 := max_eq_right (by omega)
    simp [hmax0]]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hlt := (Divisor.mem_support_poles_iff hL).mp hP
  change -(placeMinOrd P ![1, (f : L)] * (P.degree : ℤ)) =
    (Divisor.poles hL f).coeff P * (P.degree : ℤ)
  rw [hmin P, Divisor.coeff_poles]
  simp only [neg_mul, neg_neg, max_eq_left (by omega : 0 ≤ -P.ord (f : L))]

/-- **Projective scaling invariance**: multiplying all coordinates of `u : Fin n → L` by a
nonzero scalar `c : Lˣ` leaves `ℋ(u)` unchanged. -/
theorem projectiveHeight_smul (hL : IsFunctionField k L) (c : Lˣ) {n : ℕ} (u : Fin n → L) :
    projectiveHeight hL (fun i ↦ (c : L) * u i) = projectiveHeight hL u := by
  classical
  by_cases hu : ∃ i : Fin n, u i ≠ 0
  · have hcu : ∃ i : Fin n, (c : L) * u i ≠ 0 :=
      let ⟨i, hi⟩ := hu; ⟨i, mul_ne_zero c.ne_zero hi⟩
    rw [projectiveHeight_def,
      @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hcu),
      projectiveHeight_def,
      @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hu)]
    congr 2
    set S := projectiveHeightSupport hL u ∪
      projectiveHeightSupport hL (fun i ↦ (c : L) * u i) ∪ (Divisor.principal hL c).support
    have hS₁ : projectiveHeightSupport hL u ⊆ S :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hS₂ : projectiveHeightSupport hL (fun i ↦ (c : L) * u i) ⊆ S :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have hS₃ : (Divisor.principal hL c).support ⊆ S := Finset.subset_union_right
    have hmin_eq : ∀ P : Place k L,
        placeMinOrd P (fun i ↦ (c : L) * u i) = P.ord (c : L) + placeMinOrd P u := fun P ↦ by
      apply le_antisymm
      · obtain ⟨i, hi, heq⟩ := exists_eq_placeMinOrd P hu
        rw [← heq, ← P.ord_mul c.ne_zero hi]
        exact placeMinOrd_le P (mul_ne_zero c.ne_zero hi)
      · obtain ⟨i, hci, heq⟩ := exists_eq_placeMinOrd P hcu
        have hi : u i ≠ 0 := right_ne_zero_of_mul hci
        rw [← heq, P.ord_mul c.ne_zero hi]
        exact add_le_add_right (placeMinOrd_le P hi) _
    have hsum_c : ∑ P ∈ S, P.ord (c : L) * (P.degree : ℤ) = 0 :=
      sum_ord_eq_zero_of_subset hL c hS₃
    have h1 : ∑ P ∈ projectiveHeightSupport hL u, placeMinOrd P u * (P.degree : ℤ) =
        ∑ P ∈ S, placeMinOrd P u * (P.degree : ℤ) :=
      Finset.sum_subset hS₁ fun P _ hnot ↦ by
        rw [placeMinOrd_eq_zero_of_notMem hL hu hnot, zero_mul]
    have h2 : ∑ P ∈ projectiveHeightSupport hL (fun i ↦ (c : L) * u i),
          placeMinOrd P (fun i ↦ (c : L) * u i) * (P.degree : ℤ) =
        ∑ P ∈ S, (P.ord (c : L) + placeMinOrd P u) * (P.degree : ℤ) := by
      rw [Finset.sum_subset hS₂ fun P _ hnot ↦ by
        rw [placeMinOrd_eq_zero_of_notMem hL hcu hnot, zero_mul]]
      exact Finset.sum_congr rfl fun P _ ↦ by rw [hmin_eq P]
    rw [h1, h2]
    have hadd : ∑ P ∈ S, (P.ord (c : L) + placeMinOrd P u) * (P.degree : ℤ) =
        ∑ P ∈ S, placeMinOrd P u * (P.degree : ℤ) := by
      simp_rw [add_mul, Finset.sum_add_distrib, hsum_c, zero_add]
    rw [hadd]
  · have hcu : ¬ ∃ i : Fin n, (c : L) * u i ≠ 0 := by
      rintro ⟨i, hi⟩
      exact hu ⟨i, right_ne_zero_of_mul hi⟩
    rw [projectiveHeight_def,
      @dite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hcu),
      projectiveHeight_def,
      @dite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hu)]

end ProjectiveHeight

/-! ### 2. Height calculus (Section 3, Lemma 3.1, `\label{lem1}`) -/

section HeightProperties

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Negating a unit preserves `Divisor.globalHeight`. -/
theorem height_neg (hL : IsFunctionField k L) (f : Lˣ) :
    Divisor.globalHeight hL (-f) = Divisor.globalHeight hL f :=
  Divisor.globalHeight_neg_units hL f

/-- Inversion preserves `Divisor.globalHeight` on `Lˣ`. -/
theorem height_inv (hL : IsFunctionField k L) (f : Lˣ) :
    Divisor.globalHeight hL f⁻¹ = Divisor.globalHeight hL f :=
  Divisor.globalHeight_inv hL f

/-- Ultrametric upper bound `h(f + g) ≤ h(f) + h(g)` for `f + g ≠ 0`. -/
theorem height_add_le (hL : IsFunctionField k L) {f g : Lˣ} (hfg : (f : L) + (g : L) ≠ 0) :
    Divisor.globalHeight hL (Units.mk0 ((f : L) + (g : L)) hfg) ≤
      Divisor.globalHeight hL f + Divisor.globalHeight hL g :=
  Divisor.globalHeight_add_le hL hfg

/-- Ultrametric lower bound `h(f) - h(g) ≤ h(f + g)` for `f + g ≠ 0`. -/
theorem sub_height_le_add (hL : IsFunctionField k L) {f g : Lˣ} (hfg : (f : L) + (g : L) ≠ 0) :
    (Divisor.globalHeight hL f : ℤ) - (Divisor.globalHeight hL g : ℤ) ≤
      (Divisor.globalHeight hL (Units.mk0 ((f : L) + (g : L)) hfg) : ℤ) := by
  set ufg : Lˣ := Units.mk0 ((f : L) + (g : L)) hfg
  have hf_eq : (ufg : L) + ((-g : Lˣ) : L) = (f : L) := by
    simp [ufg]
  have h1 := Divisor.globalHeight_add_le hL (u := ufg) (v := -g) (hf_eq.symm ▸ f.ne_zero)
  have hu : Units.mk0 ((ufg : L) + ((-g : Lˣ) : L)) (hf_eq.symm ▸ f.ne_zero) = f :=
    Units.ext hf_eq
  rw [hu, height_neg] at h1
  omega

/-- Multiplicative upper bound `h(f * g) ≤ h(f) + h(g)` for `f, g : Lˣ`. -/
theorem height_mul_le (hL : IsFunctionField k L) (f g : Lˣ) :
    Divisor.globalHeight hL (f * g) ≤ Divisor.globalHeight hL f + Divisor.globalHeight hL g :=
  Divisor.globalHeight_mul_le hL f g

/-- Multiplicative lower bound `h(f) - h(g) ≤ h(f * g)` for `f, g : Lˣ`. -/
theorem sub_height_le_mul (hL : IsFunctionField k L) (f g : Lˣ) :
    (Divisor.globalHeight hL f : ℤ) - (Divisor.globalHeight hL g : ℤ) ≤
      (Divisor.globalHeight hL (f * g) : ℤ) := by
  have h1 : Divisor.globalHeight hL f ≤
      Divisor.globalHeight hL (f * g) + Divisor.globalHeight hL g⁻¹ := by
    simpa [mul_assoc] using Divisor.globalHeight_mul_le hL (f * g) g⁻¹
  rw [height_inv] at h1
  omega

/-- Quotient upper bound `h(f / g) ≤ h(f) + h(g)` for `f, g : Lˣ`. -/
theorem height_div_le (hL : IsFunctionField k L) (f g : Lˣ) :
    Divisor.globalHeight hL (f / g) ≤ Divisor.globalHeight hL f + Divisor.globalHeight hL g := by
  rw [div_eq_mul_inv]
  exact (height_mul_le hL f g⁻¹).trans_eq (by rw [height_inv])

/-- Quotient lower bound `h(f) - h(g) ≤ h(f / g)` for `f, g : Lˣ`. -/
theorem sub_height_le_div (hL : IsFunctionField k L) (f g : Lˣ) :
    (Divisor.globalHeight hL f : ℤ) - (Divisor.globalHeight hL g : ℤ) ≤
      (Divisor.globalHeight hL (f / g) : ℤ) := by
  rw [div_eq_mul_inv]
  have h := sub_height_le_mul hL f g⁻¹
  rwa [height_inv] at h

/-- Integer power scaling `h(f ^ n) = |n| * h(f)` for `f : Lˣ` and `n : ℤ`. -/
theorem height_zpow (hL : IsFunctionField k L) (f : Lˣ) (n : ℤ) :
    Divisor.globalHeight hL (f ^ n) = n.natAbs * Divisor.globalHeight hL f :=
  Divisor.globalHeight_zpow hL f n

/-- Over an algebraically closed base field `k`, `h(f) = 0` iff `f ∈ k`. -/
theorem height_eq_zero_iff [IsAlgClosed k] (hL : IsFunctionField k L) (f : Lˣ) :
    Divisor.globalHeight hL f = 0 ↔ (f : L) ∈ Set.range (algebraMap k L) :=
  Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hL isIntegrallyClosedIn_of_isAlgClosed f

/-- Over an algebraically closed base field `k`, every non-constant `f : Lˣ` has `1 ≤ h(f)`. -/
theorem one_le_height_of_notMem_range [IsAlgClosed k] (hL : IsFunctionField k L) {f : Lˣ}
    (hf : (f : L) ∉ Set.range (algebraMap k L)) :
    1 ≤ Divisor.globalHeight hL f := by
  have hne : Divisor.globalHeight hL f ≠ 0 :=
    fun h0 ↦ hf ((height_eq_zero_iff hL f).mp h0)
  omega

/-- Polynomial evaluation height identity `h(P(f)) = deg(P) * h(f)` for `P ∈ k[X] \ {0}` with
`P(f) ≠ 0`. -/
theorem height_poly_aeval (hL : IsFunctionField k L) (f : Lˣ) {P : k[X]}
    (hP : P ≠ 0) (hPf : Polynomial.aeval (f : L) P ≠ 0) :
    Divisor.globalHeight hL (Units.mk0 (Polynomial.aeval (f : L) P) hPf) =
      P.natDegree * Divisor.globalHeight hL f :=
  Divisor.globalHeight_aeval hL f hP hPf

/-- Over an algebraically closed base field `k`, for any non-constant `f : Lˣ` and nonzero
polynomial `P ∈ k[X]`, `P(f) ≠ 0` and `ĥ(P(f)) = deg(P) * ĥ(f)`. -/
theorem height_poly_aeval_of_notMem_range [IsAlgClosed k] (hL : IsFunctionField k L) {f : Lˣ}
    (hf : (f : L) ∉ Set.range (algebraMap k L)) {P : k[X]} (hP : P ≠ 0) :
    Polynomial.aeval (f : L) P ≠ 0 ∧
      Divisor.extGlobalHeight hL (Polynomial.aeval (f : L) P) =
        P.natDegree * Divisor.extGlobalHeight hL (f : L) := by
  have hPf : Polynomial.aeval (f : L) P ≠ 0 := fun h0 ↦
    hf ((hL.isAlgebraic_iff_mem_range_algebraMap hL
      isIntegrallyClosedIn_of_isAlgClosed).mp ⟨P, hP, h0⟩)
  exact ⟨hPf, Divisor.extGlobalHeight_aeval hL f.ne_zero hP hPf⟩

/-- Any unit whose principal divisor support is contained in `S` belongs to `Place.sUnits S`. -/
theorem mem_sUnits_of_principal_support_subset (hL : IsFunctionField k L) {S : Finset (Place k L)}
    {u : Lˣ} (hsub : (Divisor.principal hL u).support ⊆ S) :
    u ∈ Place.sUnits S := Place.mem_sUnits_iff.mpr fun P hP ↦ by
  by_contra hne
  exact hP (hsub (by rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]; exact hne))

/-- Exponent bound from a ratio height bound `h((a₁ * α₁^n) / (a₂ * α₂^n)) ≤ M` when
`α₁ / α₂ ∉ k`. -/
theorem height_ratio_zpow_bound [IsAlgClosed k] (hL : IsFunctionField k L) {a₁ a₂ α₁ α₂ : Lˣ}
    (hdiv_nc : ((α₁ : L) / (α₂ : L)) ∉ Set.range (algebraMap k L))
    (M : ℕ) (n : ℕ)
    (hle : Divisor.globalHeight hL ((a₁ * α₁ ^ n) / (a₂ * α₂ ^ n)) ≤ M) :
    n ≤ M + Divisor.globalHeight hL (a₂ / a₁) := by
  have hident : (a₁ * α₁ ^ n) / (a₂ * α₂ ^ n) = (α₁ / α₂) ^ n / (a₂ / a₁) := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, div_pow]
    field_simp
  rw [hident] at hle
  have hsub := sub_height_le_div hL ((α₁ / α₂) ^ n) (a₂ / a₁)
  rw [Divisor.globalHeight_pow] at hsub
  have h1 : 1 ≤ Divisor.globalHeight hL (α₁ / α₂) :=
    one_le_height_of_notMem_range hL (by simpa [Units.val_div_eq_div_val] using hdiv_nc)
  have hle_z : (Divisor.globalHeight hL ((α₁ / α₂) ^ n / (a₂ / a₁)) : ℤ) ≤ M :=
    Int.ofNat_le.mpr hle
  have hqn_nat : n * Divisor.globalHeight hL (α₁ / α₂) ≤
      M + Divisor.globalHeight hL (a₂ / a₁) := by omega
  exact (Nat.le_mul_of_pos_right n (by omega)).trans hqn_nat

/-- Exponent bound from `h((a * α^n) / c) ≤ M` when `α ∉ k`. -/
theorem height_unit_zpow_bound [IsAlgClosed k] (hL : IsFunctionField k L) {a α c : Lˣ}
    (hα_nc : (α : L) ∉ Set.range (algebraMap k L)) (M : ℕ) (n : ℕ)
    (hle : Divisor.globalHeight hL ((a * α ^ n) / c) ≤ M) :
    n ≤ M + Divisor.globalHeight hL (c / a) := by
  have hident : (a * α ^ n) / c = α ^ n / (c / a) := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
    field_simp
  rw [hident] at hle
  have hsub := sub_height_le_div hL (α ^ n) (c / a)
  rw [Divisor.globalHeight_pow] at hsub
  have h1 : 1 ≤ Divisor.globalHeight hL α := one_le_height_of_notMem_range hL hα_nc
  have hle_z : (Divisor.globalHeight hL (α ^ n / (c / a)) : ℤ) ≤ M := Int.ofNat_le.mpr hle
  have hqn_nat : n * Divisor.globalHeight hL α ≤ M + Divisor.globalHeight hL (c / a) := by omega
  exact (Nat.le_mul_of_pos_right n (by omega)).trans hqn_nat

end HeightProperties

/-! ### 3. Brownawell–Masser $S$-unit bound (Section 3, Proposition 3.2) -/

section BrownawellMasserBridge

variable {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L]

/-- **Brownawell–Masser $S$-unit height bound**: if `u₁, …, uₙ` are $S$-units of `L/k` satisfying
`1 + ∑ i, u i = 0` with no nonempty subsum of `u` vanishing, then every `u i` has global height at
most `choose n 2 * (|S| + max 0 (2g - 2))`. -/
theorem brownawellMasser_sUnit_bound (hL : IsFunctionField k L) (S : Finset (Place k L)) {n : ℕ}
    {u : Fin n → Lˣ} (huS : ∀ i : Fin n, u i ∈ Place.sUnits S)
    (hsum : 1 + ∑ i : Fin n, (u i : L) = 0)
    (hnondeg : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, (u i : L) ≠ 0) (i : Fin n) :
    (Divisor.globalHeight hL (u i) : ℤ) ≤
      (Nat.choose n 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) :=
  Divisor.brownawell_masser_isAlgClosed hL S huS hsum hnondeg i

/-- **Minimal vanishing subsum corollary of Brownawell–Masser**: if `I : Finset ι` is a minimal
nonempty vanishing subsum of $S$-units (`∑ i ∈ I, f i = 0` with no proper nonempty subset `J ⊂ I`
having zero sum), then for all `i₁, i₂ ∈ I`,
`h(f i₁ / f i₂) ≤ choose (|I| - 1) 2 * (|S| + max 0 (2g - 2))`. -/
theorem brownawellMasser_minimal_zeroSum_bound (hL : IsFunctionField k L) {ι : Type*}
    (S : Finset (Place k L)) (I : Finset ι) (f : ι → Lˣ)
    (hfS : ∀ i ∈ I, f i ∈ Place.sUnits S)
    (hsum : ∑ i ∈ I, (f i : L) = 0)
    (hmin : ∀ J : Finset ι, J.Nonempty → J ⊂ I → ∑ j ∈ J, (f j : L) ≠ 0)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ I) (hi₂ : i₂ ∈ I) :
    (Divisor.globalHeight hL (f i₁ / f i₂) : ℤ) ≤
      (Nat.choose (I.card - 1) 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) := by
  classical
  by_cases h12 : i₁ = i₂
  · subst h12
    have h1 : f i₁ / f i₁ = 1 := div_self' (f i₁)
    have hgh1 : Divisor.globalHeight hL (1 : Lˣ) = 0 :=
      (height_eq_zero_iff hL 1).mpr ⟨1, map_one _⟩
    rw [h1, hgh1, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
  · let I' := I.erase i₂
    have hcard_I' : I'.card = I.card - 1 := Finset.card_erase_of_mem hi₂
    let e : I' ≃ Fin (I.card - 1) := Fintype.equivFinOfCardEq (by simp [hcard_I'])
    let u : Fin (I.card - 1) → Lˣ := fun j ↦ f (e.symm j).1 / f i₂
    have huS : ∀ j : Fin (I.card - 1), u j ∈ Place.sUnits S := fun j ↦
      (Place.sUnits S).div_mem (hfS _ (Finset.erase_subset i₂ I (e.symm j).2)) (hfS i₂ hi₂)
    have hu_val : ∀ j : Fin (I.card - 1),
        (u j : L) = (f (e.symm j).1 : L) * ((f i₂ : L))⁻¹ := fun j ↦ by
      simp [u, div_eq_mul_inv]
    have hsum_u : 1 + ∑ j : Fin (I.card - 1), (u j : L) = 0 := by
      have hsplit : (f i₂ : L) + ∑ x ∈ I', (f x : L) = 0 := by
        rw [Finset.add_sum_erase I (fun x ↦ (f x : L)) hi₂]
        exact hsum
      have hsum_I' : ∑ j : Fin (I.card - 1), (f (e.symm j).1 : L) = ∑ x ∈ I', (f x : L) := by
        rw [Fintype.sum_equiv e.symm _ (fun x : I' ↦ (f x.1 : L)) (fun _ ↦ rfl),
          Finset.univ_eq_attach, Finset.sum_attach I' (fun x ↦ (f x : L))]
      have hsum_eq : ∑ j : Fin (I.card - 1), (u j : L) =
          (∑ x ∈ I', (f x : L)) * ((f i₂ : L))⁻¹ := by
        simp_rw [hu_val, ← Finset.sum_mul, hsum_I']
      rw [hsum_eq]
      have hne : (f i₂ : L) ≠ 0 := (f i₂).ne_zero
      field_simp
      linear_combination hsplit
    have hnondeg_u : ∀ K : Finset (Fin (I.card - 1)), K.Nonempty → ∑ j ∈ K, (u j : L) ≠ 0 := by
      intro K hK hKsum
      let J : Finset ι := K.image fun j ↦ (e.symm j).1
      have hinj : Function.Injective (fun j : Fin (I.card - 1) ↦ (e.symm j).1) :=
        Subtype.coe_injective.comp e.symm.injective
      have hJsub : J ⊆ I := fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.erase_subset i₂ I (e.symm j).2
      have hi₂_not : i₂ ∉ J := fun hi2 ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi2
        exact Finset.ne_of_mem_erase (e.symm j).2 hj
      have hJssub : J ⊂ I :=
        Finset.ssubset_iff.mpr ⟨i₂, hi₂_not, Finset.insert_subset hi₂ hJsub⟩
      have hJsum : ∑ x ∈ J, (f x : L) = 0 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
        have hmul : (∑ j ∈ K, (f (e.symm j).1 : L)) * ((f i₂ : L))⁻¹ = 0 := by
          simpa only [hu_val, ← Finset.sum_mul] using hKsum
        exact (mul_eq_zero.mp hmul).resolve_right (inv_ne_zero (f i₂).ne_zero)
      exact hmin J (hK.image _) hJssub hJsum
    let j₁ : Fin (I.card - 1) := e ⟨i₁, Finset.mem_erase.mpr ⟨h12, hi₁⟩⟩
    have hbound := brownawellMasser_sUnit_bound hL S huS hsum_u hnondeg_u j₁
    simpa [j₁, u] using hbound

end BrownawellMasserBridge

/-! ### 4. Multiplicative independence modulo constants (Section 3, Lemma 3.3) -/

section MultiplicativeIndependence

/-- Pairwise multiplicative independence modulo `kˣ` (`TauCeti.IsMulIndepModConstants`) for a
finite family `α : Fin d → Lˣ`. -/
def PairwiseMulIndepModConst (k L : Type*) [Field k] [Field L] [Algebra k L]
    {d : ℕ} (α : Fin d → Lˣ) : Prop :=
  ∀ i j : Fin d, i ≠ j → IsMulIndepModConstants k L (α i) (α j)

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Defining equation for `PairwiseMulIndepModConst`. -/
theorem pairwiseMulIndepModConst_def {d : ℕ} (α : Fin d → Lˣ) :
    PairwiseMulIndepModConst k L α ↔
      ∀ i j : Fin d, i ≠ j → IsMulIndepModConstants k L (α i) (α j) :=
  Iff.rfl

/-- If `d ≥ 2` and `α : Fin d → Lˣ` is pairwise multiplicatively independent modulo `kˣ`, then no
`α i` lies in `k`. -/
theorem notMem_range_of_pairwiseMulIndepModConst {d : ℕ} (hd : 2 ≤ d) {α : Fin d → Lˣ}
    (hα : PairwiseMulIndepModConst k L α) (i : Fin d) :
    (α i : L) ∉ Set.range (algebraMap k L) := by
  obtain ⟨j, hij⟩ : ∃ j : Fin d, i ≠ j := by
    by_cases hi : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have h1 : i.1 = 1 := congrArg Fin.val h
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by
        have h0 : i.1 = 0 := congrArg Fin.val h
        omega⟩
  exact (hα i j hij).left_notMem_range

/-- If `α : Fin d → Lˣ` is pairwise multiplicatively independent modulo `kˣ`, then no ratio
`α i / α j` (`i ≠ j`) lies in `k`. -/
theorem div_notMem_range_of_pairwiseMulIndepModConst {d : ℕ} {α : Fin d → Lˣ}
    (hα : PairwiseMulIndepModConst k L α) {i j : Fin d} (hij : i ≠ j) :
    ((α i : L) / (α j : L)) ∉ Set.range (algebraMap k L) := by
  intro hmem
  have h1 : (((α i) ^ (1 : ℤ) * (α j) ^ (-1 : ℤ) : Lˣ) : L) ∈ Set.range (algebraMap k L) := by
    simpa [div_eq_mul_inv] using hmem
  exact one_ne_zero (hα i j hij 1 (-1) h1).1

private theorem sum_abs_eq_two_mul_sum_max_neg {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∑ x ∈ s, f x = 0) :
    ∑ x ∈ s, |f x| = 2 * ∑ x ∈ s, max (-f x) 0 := by
  have hpt : ∀ x : ι, |f x| = 2 * max (-f x) 0 + f x := fun x ↦ by
    rcases le_total (f x) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left (by omega)]
      ring
    · rw [abs_of_nonneg h, max_eq_right (by omega)]
      ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hf, add_zero]

private theorem two_mul_height_zpow_div_zpow [IsAlgClosed k] (hL : IsFunctionField k L)
    (γ δ : Lˣ) (S₀ : Finset (Place k L))
    (hS₀ : (Divisor.principal hL γ).support ∪ (Divisor.principal hL δ).support ⊆ S₀) (n m : ℕ) :
    2 * (Divisor.globalHeight hL (γ ^ n / δ ^ m) : ℤ) =
      ∑ P ∈ S₀, |(n : ℤ) * P.ord (γ : L) - (m : ℤ) * P.ord (δ : L)| := by
  let u : Lˣ := γ ^ n / δ ^ m
  have hu_ord : ∀ P : Place k L,
      P.ord (u : L) = (n : ℤ) * P.ord (γ : L) - (m : ℤ) * P.ord (δ : L) := fun P ↦ by
    simp only [u, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    rw [P.ord_div (pow_ne_zero n γ.ne_zero) (pow_ne_zero m δ.ne_zero), P.ord_pow, P.ord_pow]
  have hsupp : (Divisor.principal hL u).support ⊆ S₀ := fun P hP ↦ by
    rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal, hu_ord] at hP
    by_contra hnot
    have hγ0 : P.ord (γ : L) = 0 := by
      by_contra hne
      exact hnot (hS₀ (Finset.mem_union_left _
        (by rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]; exact hne)))
    have hδ0 : P.ord (δ : L) = 0 := by
      by_contra hne
      exact hnot (hS₀ (Finset.mem_union_right _
        (by rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]; exact hne)))
    simp [hγ0, hδ0] at hP
  have hsum0 : ∑ P ∈ S₀, P.ord (u : L) = 0 := by
    have hdeg := sum_ord_eq_zero_of_subset hL u hsupp
    have h1 : ∑ P ∈ S₀, P.ord (u : L) * (P.degree : ℤ) = ∑ P ∈ S₀, P.ord (u : L) :=
      Finset.sum_congr rfl fun P _ ↦ by
        rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL, Nat.cast_one, mul_one]
    exact h1.symm.trans hdeg
  have hpoles_sub : (Divisor.poles hL u).support ⊆ S₀ := fun P hP ↦
    hsupp (by
      rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]
      exact ((Divisor.mem_support_poles_iff hL).mp hP).ne)
  have hH : (Divisor.globalHeight hL u : ℤ) = ∑ P ∈ S₀, max (-P.ord (u : L)) 0 := by
    rw [Divisor.natCast_globalHeight_eq_degree_poles hL u, Divisor.degree_eq_sum_support]
    calc ∑ P ∈ (Divisor.poles hL u).support,
          (Divisor.poles hL u).coeff P * (P.degree : ℤ)
        = ∑ P ∈ (Divisor.poles hL u).support, max (-P.ord (u : L)) 0 * (P.degree : ℤ) :=
          Finset.sum_congr rfl fun P _ ↦ by rw [Divisor.coeff_poles]
      _ = ∑ P ∈ S₀, max (-P.ord (u : L)) 0 * (P.degree : ℤ) := by
          apply Finset.sum_subset hpoles_sub
          intro P _ hnot
          rw [Divisor.mem_support_poles_iff hL, not_lt] at hnot
          have hmax : max (-P.ord (u : L)) 0 = 0 := by omega
          simp [hmax]
      _ = ∑ P ∈ S₀, max (-P.ord (u : L)) 0 :=
          Finset.sum_congr rfl fun P _ ↦ by
            rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL, Nat.cast_one, mul_one]
  rw [show γ ^ n / δ ^ m = u from rfl, hH,
    ← sum_abs_eq_two_mul_sum_max_neg S₀ (fun P ↦ P.ord (u : L)) hsum0]
  exact Finset.sum_congr rfl fun P _ ↦ by rw [hu_ord P]

/-- **Multiplicative independence height bound**: if `γ, δ : Lˣ` are multiplicatively independent
modulo `kˣ` (`TauCeti.IsMulIndepModConstants k L γ δ`) and `h(γ^n / δ^m) ≤ M` for `n, m : ℕ`,
then `max n m ≤ C` for a constant `C` depending only on `γ, δ, M`. -/
theorem exists_max_le_of_height_zpow_div_le [IsAlgClosed k] (hL : IsFunctionField k L)
    (γ δ : Lˣ) (hIndep : IsMulIndepModConstants k L γ δ) (M : ℕ) :
    ∃ C : ℕ, ∀ m n : ℕ, Divisor.globalHeight hL (γ ^ n / δ ^ m) ≤ M → max n m ≤ C := by
  classical
  let S₀ : Finset (Place k L) :=
    (Divisor.principal hL γ).support ∪ (Divisor.principal hL δ).support
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (S₀ → ℚ) :=
    { toFun := fun v P ↦ v 0 * (P.1.ord (γ : L) : ℚ) + v 1 * (P.1.ord (δ : L) : ℚ)
      map_add' := fun v w ↦ funext fun P ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c v ↦ funext fun P ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    let D : ℤ := ((v 0).den : ℤ) * ((v 1).den : ℤ)
    have hDpos : 0 < D := mul_pos (Int.natCast_pos.mpr (v 0).pos) (Int.natCast_pos.mpr (v 1).pos)
    let a : ℤ := (v 0).num * ((v 1).den : ℤ)
    let b : ℤ := (v 1).num * ((v 0).den : ℤ)
    have ha_rat : (a : ℚ) = (D : ℚ) * v 0 := by
      simp only [a, D, Int.cast_mul, Int.cast_natCast]
      have h0 : v 0 * ((v 0).den : ℚ) = ((v 0).num : ℚ) := Rat.mul_den_eq_num (v 0)
      rw [← h0]
      ring
    have hb_rat : (b : ℚ) = (D : ℚ) * v 1 := by
      simp only [b, D, Int.cast_mul, Int.cast_natCast]
      have h1 : v 1 * ((v 1).den : ℚ) = ((v 1).num : ℚ) := Rat.mul_den_eq_num (v 1)
      rw [← h1]
      ring
    have hord_all : ∀ P : Place k L, a * P.ord (γ : L) + b * P.ord (δ : L) = 0 := by
      intro P
      by_cases hPS : P ∈ S₀
      · have hTP := congrFun hv ⟨P, hPS⟩
        dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hTP
        have hq : ((a * P.ord (γ : L) + b * P.ord (δ : L) : ℤ) : ℚ) = 0 := by
          push_cast
          rw [ha_rat, hb_rat]
          linear_combination (D : ℚ) * hTP
        exact_mod_cast hq
      · have hγ0 : P.ord (γ : L) = 0 := by
          by_contra hne
          exact hPS (Finset.mem_union_left _
            (by rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]; exact hne))
        have hδ0 : P.ord (δ : L) = 0 := by
          by_contra hne
          exact hPS (Finset.mem_union_right _
            (by rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]; exact hne))
        simp [hγ0, hδ0]
    let u : Lˣ := γ ^ a * δ ^ b
    have hu_ord : ∀ P : Place k L, P.ord (u : L) = 0 := fun P ↦ by
      rw [Units.val_mul, P.ord_mul (γ ^ a).ne_zero (δ ^ b).ne_zero,
        Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, P.ord_zpow, P.ord_zpow]
      exact hord_all P
    have hu_height : Divisor.globalHeight hL u = 0 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Divisor.natCast_globalHeight_eq_degree_poles hL u,
        show Divisor.poles hL u = 0 from WeilDivisor.ext fun P ↦ by simp [hu_ord P],
        Divisor.degree_zero, Nat.cast_zero]
    obtain ⟨ha0, hb0⟩ := hIndep a b ((height_eq_zero_iff hL u).mp hu_height)
    ext i
    fin_cases i
    · have h0 : (D : ℚ) * v 0 = 0 := by rw [← ha_rat, ha0, Int.cast_zero]
      exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hDpos.ne')
    · have h1 : (D : ℚ) * v 1 = 0 := by rw [← hb_rat, hb0, Int.cast_zero]
      exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hDpos.ne')
  obtain ⟨L_inv, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective T hker
  let K₀ : ℚ := ∑ P : S₀, |L_inv (Pi.single P 1) 0|
  let K₁ : ℚ := ∑ P : S₀, |L_inv (Pi.single P 1) 1|
  refine ⟨Nat.ceil (max K₀ K₁ * (2 * (M : ℚ))), fun m n hle ↦ ?_⟩
  let v : Fin 2 → ℚ := ![(n : ℚ), -(m : ℚ)]
  have hv_eq : L_inv (T v) = v := LinearMap.congr_fun hL_inv v
  have hTv_decomp : T v = ∑ P : S₀, T v P • Pi.single P (1 : ℚ) := by
    ext P
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single P (fun Q _ hQP ↦ by simp [Pi.single_eq_of_ne hQP.symm])
      (fun hnot ↦ absurd (Finset.mem_univ P) hnot), Pi.single_eq_same, mul_one]
  have hnorm_sum : ∑ P : S₀, |T v P| ≤ 2 * (M : ℚ) := by
    have h2H := two_mul_height_zpow_div_zpow hL γ δ S₀ Finset.Subset.rfl n m
    have h2M : ((2 * (Divisor.globalHeight hL (γ ^ n / δ ^ m) : ℤ) : ℤ) : ℚ) ≤
        2 * (M : ℚ) := by
      have hle' : (Divisor.globalHeight hL (γ ^ n / δ ^ m) : ℤ) ≤ M := Int.ofNat_le.mpr hle
      exact_mod_cast (by omega : 2 * (Divisor.globalHeight hL (γ ^ n / δ ^ m) : ℤ) ≤ 2 * (M : ℤ))
    have hsum_eq : ∑ P : S₀, |T v P| =
        ((∑ P ∈ S₀, |(n : ℤ) * P.ord (γ : L) - (m : ℤ) * P.ord (δ : L)| : ℤ) : ℚ) := by
      rw [← Finset.sum_attach S₀ (fun P ↦ |(n : ℤ) * P.ord (γ : L) - (m : ℤ) * P.ord (δ : L)|),
        Int.cast_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring_nf
    rw [hsum_eq, ← h2H]
    exact h2M
  have hcoord_bound : ∀ (i : Fin 2) (K : ℚ), K = ∑ P : S₀, |L_inv (Pi.single P 1) i| →
      |v i| ≤ K * (2 * (M : ℚ)) := fun i K hK ↦ by
    have hvi : v i = ∑ P : S₀, T v P * L_inv (Pi.single P 1) i := by
      have h1 := congrFun hv_eq i
      rw [hTv_decomp, map_sum] at h1
      simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    rw [hvi]
    have hK_nonneg : 0 ≤ K := by
      rw [hK]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc |∑ P : S₀, T v P * L_inv (Pi.single P 1) i|
        ≤ ∑ P : S₀, |T v P * L_inv (Pi.single P 1) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ P : S₀, |T v P| * |L_inv (Pi.single P 1) i| :=
          Finset.sum_congr rfl fun P _ ↦ abs_mul _ _
      _ ≤ ∑ P : S₀, |T v P| * K := Finset.sum_le_sum fun P _ ↦
          mul_le_mul_of_nonneg_left (by
            rw [hK]
            exact Finset.single_le_sum (f := fun Q : S₀ ↦ |L_inv (Pi.single Q 1) i|)
              (fun Q _ ↦ abs_nonneg _) (Finset.mem_univ P))
            (abs_nonneg _)
      _ = (∑ P : S₀, |T v P|) * K := (Finset.sum_mul _ _ _).symm
      _ = K * (∑ P : S₀, |T v P|) := mul_comm _ _
      _ ≤ K * (2 * (M : ℚ)) := mul_le_mul_of_nonneg_left hnorm_sum hK_nonneg
  have hn_le : (n : ℚ) ≤ max K₀ K₁ * (2 * (M : ℚ)) := by
    have h0 := hcoord_bound 0 K₀ rfl
    have hv0 : |v 0| = (n : ℚ) := by simp [v]
    rw [hv0] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hm_le : (m : ℚ) ≤ max K₀ K₁ * (2 * (M : ℚ)) := by
    have h1 := hcoord_bound 1 K₁ rfl
    have hv1 : |v 1| = (m : ℚ) := by simp [v]
    rw [hv1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hn_nat : n ≤ Nat.ceil (max K₀ K₁ * (2 * (M : ℚ))) := by
    exact_mod_cast hn_le.trans (Nat.le_ceil _)
  have hm_nat : m ≤ Nat.ceil (max K₀ K₁ * (2 * (M : ℚ))) := by
    exact_mod_cast hm_le.trans (Nat.le_ceil _)
  exact max_le hn_nat hm_nat

end MultiplicativeIndependence

/-! ### 5. Simple linear recurrences, non-degeneracy, and splitting fields (Section 1) -/

section RecurrencePrelims

/-- Non-degeneracy of a family of characteristic roots `α : Fin d → Lˣ`: no ratio
`α i / α j` (`i ≠ j`) lies in the constant field `k`. -/
def IsNonDegenerate (k L : Type*) [Field k] [Field L] [Algebra k L]
    {d : ℕ} (α : Fin d → Lˣ) : Prop :=
  ∀ i j : Fin d, i ≠ j → ((α i : L) / (α j : L)) ∉ Set.range (algebraMap k L)

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Defining equation for `IsNonDegenerate`. -/
theorem isNonDegenerate_def {d : ℕ} (α : Fin d → Lˣ) :
    IsNonDegenerate k L α ↔
      ∀ i j : Fin d, i ≠ j → ((α i : L) / (α j : L)) ∉ Set.range (algebraMap k L) :=
  Iff.rfl

/-- Distinct-root Binet coefficient recovery for a simple linear recurrence over `L`. -/
theorem existsUnique_binetCoeff_of_simpleRecurrence (E : LinearRecurrence L)
    {α : Fin E.order → Lˣ} (hα : Function.Injective α)
    (hchar : E.charPoly = ∏ i : Fin E.order, (Polynomial.X - Polynomial.C (α i : L)))
    {U : ℕ → L} (hU : E.IsSolution U) :
    ∃! a : Fin E.order → L,
      ∀ n : ℕ, U n = LinearRecurrence.binetSeq a (fun i ↦ (α i : L)) n :=
  LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod
    (Units.val_injective.comp hα) hchar hU

/-- The splitting field of a polynomial over a function field `K / k` is again a function field
over `k`. -/
theorem splittingField_isFunctionField {K : Type*} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (f : K[X]) :
    IsFunctionField k f.SplittingField :=
  hK.finite_extension

end RecurrencePrelims

end Papers.arxiv_2408_09448
