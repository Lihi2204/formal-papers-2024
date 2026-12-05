module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2407_06319.RelativeIdeals

/-!
# Generating Sets, Locally Finite `S`-Orders, and Order Ideals

This module studies generating sets of relative right ideals of a submonoid `S ≤ U(n, ℕ)`,
establishes local finiteness of the three `S`-orders `≤_{S,l}`, `≤_{S,r}`, and `≤_{S,t}` on
`G(ℕ)`, and characterizes right, left, and two-sided ideals of `S` via lower order ideals of
the corresponding `S`-order posets. All results are proved under standard Lean axioms.

## Main declarations

* `IsRightIdealGenSet`, `IsFinitelyGeneratedRightIdeal`, `rightIdealMinGenSet`,
  `minimal_isRightIdealGenSet_iff`, `rightIdealMinGenSet_eq_minimals`:
  generating sets and the unique minimal generating set `I \ (I * S*)` of a relative right
  ideal `I`, together with its order-theoretic characterization via `≤_{S,l}`.
* `finite_Icc_leftOrder`, `finite_Icc_rightOrder`, `finite_Icc_twoSidedOrder`,
  `LeftOrderPoset`, `RightOrderPoset`, `TwoSidedOrderPoset`, `theorem_intro_T4`:
  interval finiteness and `LocallyFiniteOrder` instances for `(G(ℕ), ≤_{S,l})`,
  `(G(ℕ), ≤_{S,r})`, and `(G(ℕ), ≤_{S,t})`.
* `SubmonoidLeftPoset`, `SubmonoidRightPoset`, `SubmonoidTwoSidedPoset`,
  `isLowerSet_sdiff_iff_isRightIdeal`, `isLowerSet_sdiff_iff_isLeftIdeal`,
  `isLowerSet_sdiff_left_and_right_iff_isIdeal`, `isLowerSet_sdiff_twoSided_of_isIdeal`:
  order-ideal characterizations of right, left, and two-sided ideals of `S`.

## Source correspondence

Formalizes Section 4 (`S:Finite`, including Lemmas `L:mingens1`, `L:mingens2`, Theorem
`T:lowerideal`, and the accompanying remark) together with Theorem `intro:T4` of Mahir Bilen
Can and Naufil Sakran, *Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.

## Formalization Notes

Lemmas `L:mingens1` and `L:mingens2` state the unique minimal generating set of a relative
right ideal `I` as `I \ (I* * S*)` and as the `≤_{S,l}`-minimal elements of `I*`. When
`1 ∈ I` (for instance, `I = S` with `S* ≠ ∅`), `{1}` already generates `I`, whereas
`I \ (I* * S*)` additionally retains the atoms `S* \ (S* * S*)`, and `I*` omits `1`.
Replacing `I*` by `I` yields the unconditionally valid formulas `I \ (I * S*)` and
`{A ∈ I | ∀ B ∈ I, leftOrder S B A → B = A}`, which recover `I \ (I* * S*)` and the
`≤_{S,l}`-minimal elements of `I*` whenever `1 ∉ I`.
-/

public section

namespace Papers.arxiv_2407_06319

open TauCeti
open scoped Pointwise

/-! ### Generating sets of relative right ideals -/

section GeneratingSets

variable {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
  {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

/-- A subset `E ⊆ I` is a generating set for a relative right ideal `I` of `S` if `E * S = I`. -/
def IsRightIdealGenSet (I : RelRightIdeal G S)
    (E : Set (upperUnitriangularGroup (Fin n) ℤ)) : Prop :=
  E ⊆ (I : Set _) ∧ E * (S : Set _) = (I : Set _)

@[simp]
theorem isRightIdealGenSet_iff (I : RelRightIdeal G S)
    (E : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    IsRightIdealGenSet I E ↔ E ⊆ (I : Set _) ∧ E * (S : Set _) = (I : Set _) := by
  rfl

/-- A relative right ideal `I` of `S` is finitely generated if it has a finite generating set. -/
def IsFinitelyGeneratedRightIdeal (I : RelRightIdeal G S) : Prop :=
  ∃ E : Set (upperUnitriangularGroup (Fin n) ℤ), E.Finite ∧ IsRightIdealGenSet I E

theorem isFinitelyGeneratedRightIdeal_iff (I : RelRightIdeal G S) :
    IsFinitelyGeneratedRightIdeal I ↔
      ∃ E : Set (upperUnitriangularGroup (Fin n) ℤ), E.Finite ∧ IsRightIdealGenSet I E := by
  rfl

/-- The canonical minimal generating set `I \ (I * S*)` of a relative right ideal `I` of `S`. -/
def rightIdealMinGenSet (I : RelRightIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ) :=
  (I : Set _) \ ((I : Set _) * starSet (S : Set _))

theorem rightIdealMinGenSet_def (I : RelRightIdeal G S) :
    rightIdealMinGenSet I = (I : Set _) \ ((I : Set _) * starSet (S : Set _)) := by
  rfl

@[simp]
theorem mem_rightIdealMinGenSet {I : RelRightIdeal G S}
    {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ rightIdealMinGenSet I ↔ A ∈ I ∧ A ∉ (I : Set _) * starSet (S : Set _) := by
  rfl

/-- The minimal generating set `I \ (I * S*)` is contained in `I`. -/
theorem rightIdealMinGenSet_subset_self (I : RelRightIdeal G S) :
    rightIdealMinGenSet I ⊆ (I : Set _) := fun _ hA ↦ hA.1

/-- Every generating set of a relative right ideal `I` contains `I \ (I * S*)`. -/
theorem rightIdealMinGenSet_subset_of_isRightIdealGenSet {I : RelRightIdeal G S}
    {E : Set (upperUnitriangularGroup (Fin n) ℤ)} (hE : IsRightIdealGenSet I E) :
    rightIdealMinGenSet I ⊆ E := by
  intro A hA
  rcases mem_rightIdealMinGenSet.mp hA with ⟨hAI, hAnot⟩
  have hAE : A ∈ E * (S : Set _) := by rw [hE.2]; exact hAI
  rcases Set.mem_mul.mp hAE with ⟨X, hXE, Y, hYS, rfl⟩
  by_cases hY1 : Y = 1
  · simpa [hY1] using hXE
  · exact absurd (Set.mem_mul.mpr ⟨X, hE.1 hXE, Y, mem_starSet.mpr ⟨hYS, hY1⟩, rfl⟩) hAnot

/-- For `S ≤ U(n, ℕ)`, the set `I \ (I * S*)` generates the relative right ideal `I`. -/
theorem isRightIdealGenSet_rightIdealMinGenSet (hS : S ≤ unipotentNatMonoid n)
    (I : RelRightIdeal G S) :
    IsRightIdealGenSet I (rightIdealMinGenSet I) := by
  refine ⟨rightIdealMinGenSet_subset_self I, Set.Subset.antisymm ?_ ?_⟩
  · exact (Set.mul_subset_mul_right (rightIdealMinGenSet_subset_self I)).trans I.mul_subset_self
  · have hind : ∀ w (X : upperUnitriangularGroup (Fin n) ℤ), X ∈ I → weight X = w →
        X ∈ rightIdealMinGenSet I * (S : Set _) := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro X hX hw
        by_cases hmem : X ∈ (I : Set _) * starSet (S : Set _)
        · rcases Set.mem_mul.mp hmem with ⟨Y, hY, B, hB, rfl⟩
          rcases mem_starSet.mp hB with ⟨hBS, hB1⟩
          have hYU := (mem_natPoints.mp (I.subset_natPoints hY)).2
          have hlt := weight_lt_weight_mul_right hYU (hS hBS) hB1
          rcases Set.mem_mul.mp (ih (weight Y) (hw ▸ hlt) Y hY rfl) with ⟨A, hA, C, hC, rfl⟩
          exact Set.mem_mul.mpr ⟨A, hA, C * B, S.mul_mem hC hBS, (mul_assoc A C B).symm⟩
        · exact Set.mem_mul.mpr ⟨X, ⟨hX, hmem⟩, 1, S.one_mem, mul_one X⟩
    exact fun X hX ↦ hind (weight X) X hX rfl

/-- For `S ≤ U(n, ℕ)`, `I \ (I * S*)` is the unique inclusion-minimal generating set of `I`. -/
theorem minimal_isRightIdealGenSet_iff (hS : S ≤ unipotentNatMonoid n)
    (I : RelRightIdeal G S) {E : Set (upperUnitriangularGroup (Fin n) ℤ)} :
    Minimal (IsRightIdealGenSet I) E ↔ E = rightIdealMinGenSet I :=
  ⟨fun hmin ↦ (hmin.eq_of_le (isRightIdealGenSet_rightIdealMinGenSet hS I)
      (rightIdealMinGenSet_subset_of_isRightIdealGenSet hmin.prop)).symm,
   fun hEq ↦ hEq ▸ ⟨isRightIdealGenSet_rightIdealMinGenSet hS I,
      fun _ hE _ ↦ rightIdealMinGenSet_subset_of_isRightIdealGenSet hE⟩⟩

/-- For `S ≤ U(n, ℕ)`, a relative right ideal `I` is finitely generated if and only if its
minimal generating set `I \ (I * S*)` is finite. -/
theorem isFinitelyGeneratedRightIdeal_iff_finite_minGenSet (hS : S ≤ unipotentNatMonoid n)
    (I : RelRightIdeal G S) :
    IsFinitelyGeneratedRightIdeal I ↔ (rightIdealMinGenSet I).Finite :=
  ⟨fun ⟨_, hfin, hgen⟩ ↦ hfin.subset (rightIdealMinGenSet_subset_of_isRightIdealGenSet hgen),
   fun hfin ↦ ⟨rightIdealMinGenSet I, hfin, isRightIdealGenSet_rightIdealMinGenSet hS I⟩⟩

/-- The unique minimal generating set of `S` viewed as a relative right ideal of itself is
`{1}`. -/
theorem rightIdealMinGenSet_selfRightIdeal (hS : S ≤ natPoints G) :
    rightIdealMinGenSet (selfRightIdeal hS) = {1} := by
  have hSU : S ≤ unipotentNatMonoid n := hS.trans fun _ h ↦ (mem_natPoints.mp h).2
  have h1mem : (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ selfRightIdeal hS := by
    rw [← SetLike.mem_coe, coe_selfRightIdeal]; exact S.one_mem
  ext A
  simp only [mem_rightIdealMinGenSet, coe_selfRightIdeal, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hAS, hnot⟩
    have hAS' : A ∈ (S : Set _) := by rwa [← coe_selfRightIdeal hS]
    by_contra hA1
    exact hnot (Set.mem_mul.mpr ⟨1, S.one_mem, A, mem_starSet.mpr ⟨hAS', hA1⟩, one_mul A⟩)
  · rintro rfl
    refine ⟨h1mem, fun hmem ↦ ?_⟩
    rcases Set.mem_mul.mp hmem with ⟨X, hXS, Y, hYS, hXY⟩
    exact (mem_starSet.mp hYS).2
      ((mul_eq_one_iff (hSU hXS) (hSU (mem_starSet.mp hYS).1)).mp hXY).2

/-- When `1 ∉ I`, the minimal generating set `I \ (I * S*)` coincides with `I \ (I* * S*)`. -/
theorem rightIdealMinGenSet_eq_star_sdiff_of_one_not_mem {I : RelRightIdeal G S}
    (h1 : (1 : upperUnitriangularGroup (Fin n) ℤ) ∉ I) :
    rightIdealMinGenSet I = (I : Set _) \ (starSet (I : Set _) * starSet (S : Set _)) := by
  have hstar : starSet (I : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set (upperUnitriangularGroup (Fin n) ℤ)) := by
    ext A; simp only [mem_starSet, SetLike.mem_coe, and_iff_left_iff_imp]
    rintro hA rfl; exact h1 hA
  rw [rightIdealMinGenSet_def, hstar]

/-- The minimal generating set `I \ (I * S*)` consists precisely of the `≤_{S,l}`-minimal
elements of `I`. -/
theorem rightIdealMinGenSet_eq_minimals (I : RelRightIdeal G S) :
    rightIdealMinGenSet I =
      {A ∈ (I : Set _) | ∀ B ∈ (I : Set _), leftOrder S B A → B = A} := by
  ext A
  simp only [mem_rightIdealMinGenSet, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨hAI, hnot⟩
    refine ⟨hAI, fun B hBI hBA ↦ ?_⟩
    rcases leftOrder_iff_exists_mul.mp hBA with ⟨C, hCS, hEq⟩
    by_cases hC1 : C = 1
    · rw [hEq, hC1, mul_one]
    · exact absurd (Set.mem_mul.mpr ⟨B, hBI, C, mem_starSet.mpr ⟨hCS, hC1⟩, hEq.symm⟩) hnot
  · rintro ⟨hAI, hmin⟩
    refine ⟨hAI, fun hmem ↦ ?_⟩
    rcases Set.mem_mul.mp hmem with ⟨B, hBI, C, hC, hBC⟩
    rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    have hEq : B = A := hmin B hBI (leftOrder_iff_exists_mul.mpr ⟨C, hCS, hBC.symm⟩)
    rw [hEq] at hBC
    exact hC1 (mul_left_cancel (a := A) (by simpa only [mul_one] using hBC))

/-- When `1 ∉ I`, the minimal generating set `I \ (I * S*)` consists precisely of the
`≤_{S,l}`-minimal elements of `I*`. -/
theorem rightIdealMinGenSet_eq_minimals_star_of_one_not_mem {I : RelRightIdeal G S}
    (h1 : (1 : upperUnitriangularGroup (Fin n) ℤ) ∉ I) :
    rightIdealMinGenSet I =
      {A ∈ starSet (I : Set _) | ∀ B ∈ starSet (I : Set _), leftOrder S B A → B = A} := by
  have hstar : starSet (I : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set (upperUnitriangularGroup (Fin n) ℤ)) := by
    ext A; simp only [mem_starSet, SetLike.mem_coe, and_iff_left_iff_imp]
    rintro hA rfl; exact h1 hA
  rw [rightIdealMinGenSet_eq_minimals, hstar]

end GeneratingSets

/-! ### Local finiteness of `S`-orders on `G(ℕ)` -/

section LocalFiniteness

variable {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
  {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

/-- Every closed interval `[A, B]` in `G(ℕ)` for the left `S`-order is finite. -/
theorem finite_Icc_leftOrder (hS : S ≤ unipotentNatMonoid n)
    (A B : upperUnitriangularGroup (Fin n) ℤ) :
    {C ∈ (natPoints G : Set _) | leftOrder S A C ∧ leftOrder S C B}.Finite := by
  by_cases hB : B ∈ unipotentNatMonoid n
  · refine (finite_entrywiseLE hB).subset fun C ⟨hCG, _, hCB⟩ ↦ ?_
    exact ⟨(mem_natPoints.mp hCG).2, entrywiseLE_of_leftOrder hS (mem_natPoints.mp hCG).2 hCB⟩
  · suffices hEmpty : {C ∈ (natPoints G : Set _) | leftOrder S A C ∧ leftOrder S C B} = ∅ by
      rw [hEmpty]; exact Set.finite_empty
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hCG _ hCB
    rcases leftOrder_iff_exists_mul.mp hCB with ⟨D, hDS, rfl⟩
    exact hB (mul_mem (mem_natPoints.mp hCG).2 (hS hDS))

/-- Every closed interval `[A, B]` in `G(ℕ)` for the right `S`-order is finite. -/
theorem finite_Icc_rightOrder (hS : S ≤ unipotentNatMonoid n)
    (A B : upperUnitriangularGroup (Fin n) ℤ) :
    {C ∈ (natPoints G : Set _) | rightOrder S A C ∧ rightOrder S C B}.Finite := by
  by_cases hB : B ∈ unipotentNatMonoid n
  · refine (finite_entrywiseLE hB).subset fun C ⟨hCG, _, hCB⟩ ↦ ?_
    exact ⟨(mem_natPoints.mp hCG).2, entrywiseLE_of_rightOrder hS (mem_natPoints.mp hCG).2 hCB⟩
  · suffices hEmpty : {C ∈ (natPoints G : Set _) | rightOrder S A C ∧ rightOrder S C B} = ∅ by
      rw [hEmpty]; exact Set.finite_empty
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hCG _ hCB
    rcases rightOrder_iff_exists_mul.mp hCB with ⟨D, hDS, rfl⟩
    exact hB (mul_mem (hS hDS) (mem_natPoints.mp hCG).2)

/-- Every closed interval `[A, B]` in `G(ℕ)` for the two-sided `S`-order is finite. -/
theorem finite_Icc_twoSidedOrder (hS : S ≤ unipotentNatMonoid n)
    (A B : upperUnitriangularGroup (Fin n) ℤ) :
    {C ∈ (natPoints G : Set _) | twoSidedOrder S A C ∧ twoSidedOrder S C B}.Finite :=
  (finite_Icc_leftOrder hS A B).subset fun _ ⟨hC, h1, h2⟩ ↦
    ⟨hC, leftOrder_iff.mpr (twoSidedOrder_iff.mp h1).1,
      leftOrder_iff.mpr (twoSidedOrder_iff.mp h2).1⟩

/-- The poset `(G(ℕ), ≤_{S,l})` equipped with the left `S`-order. -/
@[ext]
structure LeftOrderPoset {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) (hS : S ≤ unipotentNatMonoid n) where
  /-- The underlying upper-unitriangular integer matrix. -/
  val : upperUnitriangularGroup (Fin n) ℤ
  /-- Membership of the matrix in `G(ℕ)`. -/
  mem : val ∈ natPoints G

/-- The poset `(G(ℕ), ≤_{S,r})` equipped with the right `S`-order. -/
@[ext]
structure RightOrderPoset {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) (hS : S ≤ unipotentNatMonoid n) where
  /-- The underlying upper-unitriangular integer matrix. -/
  val : upperUnitriangularGroup (Fin n) ℤ
  /-- Membership of the matrix in `G(ℕ)`. -/
  mem : val ∈ natPoints G

/-- The poset `(G(ℕ), ≤_{S,t})` equipped with the two-sided `S`-order. -/
@[ext]
structure TwoSidedOrderPoset {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) (hS : S ≤ unipotentNatMonoid n) where
  /-- The underlying upper-unitriangular integer matrix. -/
  val : upperUnitriangularGroup (Fin n) ℤ
  /-- Membership of the matrix in `G(ℕ)`. -/
  mem : val ∈ natPoints G

instance instPartialOrderLeftOrderPoset {hS : S ≤ unipotentNatMonoid n} :
    PartialOrder (LeftOrderPoset G S hS) where
  le A B := leftOrder S A.val B.val
  le_refl A := leftOrder_refl S A.val
  le_trans _ _ _ := leftOrder_trans
  le_antisymm _ _ h1 h2 := LeftOrderPoset.ext (leftOrder_antisymm hS h1 h2)

instance instPartialOrderRightOrderPoset {hS : S ≤ unipotentNatMonoid n} :
    PartialOrder (RightOrderPoset G S hS) where
  le A B := rightOrder S A.val B.val
  le_refl A := rightOrder_refl S A.val
  le_trans _ _ _ := rightOrder_trans
  le_antisymm _ _ h1 h2 := RightOrderPoset.ext (rightOrder_antisymm hS h1 h2)

instance instPartialOrderTwoSidedOrderPoset {hS : S ≤ unipotentNatMonoid n} :
    PartialOrder (TwoSidedOrderPoset G S hS) where
  le A B := twoSidedOrder S A.val B.val
  le_refl A := twoSidedOrder_refl S A.val
  le_trans _ _ _ := twoSidedOrder_trans
  le_antisymm _ _ h1 h2 := TwoSidedOrderPoset.ext (twoSidedOrder_antisymm hS h1 h2)

theorem LeftOrderPoset.le_iff_leftOrder {hS : S ≤ unipotentNatMonoid n}
    (A B : LeftOrderPoset G S hS) : A ≤ B ↔ leftOrder S A.val B.val := by rfl

@[simp]
theorem LeftOrderPoset.le_iff {hS : S ≤ unipotentNatMonoid n}
    (A B : LeftOrderPoset G S hS) : A ≤ B ↔ A.val⁻¹ * B.val ∈ S :=
  (LeftOrderPoset.le_iff_leftOrder A B).trans leftOrder_iff

theorem RightOrderPoset.le_iff_rightOrder {hS : S ≤ unipotentNatMonoid n}
    (A B : RightOrderPoset G S hS) : A ≤ B ↔ rightOrder S A.val B.val := by rfl

@[simp]
theorem RightOrderPoset.le_iff {hS : S ≤ unipotentNatMonoid n}
    (A B : RightOrderPoset G S hS) : A ≤ B ↔ B.val * A.val⁻¹ ∈ S :=
  (RightOrderPoset.le_iff_rightOrder A B).trans rightOrder_iff

theorem TwoSidedOrderPoset.le_iff_twoSidedOrder {hS : S ≤ unipotentNatMonoid n}
    (A B : TwoSidedOrderPoset G S hS) : A ≤ B ↔ twoSidedOrder S A.val B.val := by rfl

@[simp]
theorem TwoSidedOrderPoset.le_iff {hS : S ≤ unipotentNatMonoid n}
    (A B : TwoSidedOrderPoset G S hS) :
    A ≤ B ↔ A.val⁻¹ * B.val ∈ S ∧ B.val * A.val⁻¹ ∈ S :=
  (TwoSidedOrderPoset.le_iff_twoSidedOrder A B).trans twoSidedOrder_iff

/-- Every closed interval in `LeftOrderPoset G S hS` is finite. -/
theorem LeftOrderPoset.finite_Icc {hS : S ≤ unipotentNatMonoid n}
    (A B : LeftOrderPoset G S hS) : (Set.Icc A B).Finite :=
  ((finite_Icc_leftOrder (G := G) hS A.val B.val).preimage
    (fun _ _ _ _ h ↦ LeftOrderPoset.ext h)).subset fun C ⟨hAC, hCB⟩ ↦ ⟨C.mem, hAC, hCB⟩

/-- Every closed interval in `RightOrderPoset G S hS` is finite. -/
theorem RightOrderPoset.finite_Icc {hS : S ≤ unipotentNatMonoid n}
    (A B : RightOrderPoset G S hS) : (Set.Icc A B).Finite :=
  ((finite_Icc_rightOrder (G := G) hS A.val B.val).preimage
    (fun _ _ _ _ h ↦ RightOrderPoset.ext h)).subset fun C ⟨hAC, hCB⟩ ↦ ⟨C.mem, hAC, hCB⟩

/-- Every closed interval in `TwoSidedOrderPoset G S hS` is finite. -/
theorem TwoSidedOrderPoset.finite_Icc {hS : S ≤ unipotentNatMonoid n}
    (A B : TwoSidedOrderPoset G S hS) : (Set.Icc A B).Finite :=
  ((finite_Icc_twoSidedOrder (G := G) hS A.val B.val).preimage
    (fun _ _ _ _ h ↦ TwoSidedOrderPoset.ext h)).subset fun C ⟨hAC, hCB⟩ ↦ ⟨C.mem, hAC, hCB⟩

noncomputable instance instLocallyFiniteOrderLeftOrderPoset {hS : S ≤ unipotentNatMonoid n} :
    LocallyFiniteOrder (LeftOrderPoset G S hS) :=
  let _ : DecidableEq (LeftOrderPoset G S hS) := Classical.decEq _
  LocallyFiniteOrder.ofIcc (LeftOrderPoset G S hS)
    (fun A B ↦ (LeftOrderPoset.finite_Icc A B).toFinset)
    fun _ _ _ ↦ by rw [Set.Finite.mem_toFinset, Set.mem_Icc]

noncomputable instance instLocallyFiniteOrderRightOrderPoset {hS : S ≤ unipotentNatMonoid n} :
    LocallyFiniteOrder (RightOrderPoset G S hS) :=
  let _ : DecidableEq (RightOrderPoset G S hS) := Classical.decEq _
  LocallyFiniteOrder.ofIcc (RightOrderPoset G S hS)
    (fun A B ↦ (RightOrderPoset.finite_Icc A B).toFinset)
    fun _ _ _ ↦ by rw [Set.Finite.mem_toFinset, Set.mem_Icc]

noncomputable instance instLocallyFiniteOrderTwoSidedOrderPoset {hS : S ≤ unipotentNatMonoid n} :
    LocallyFiniteOrder (TwoSidedOrderPoset G S hS) :=
  let _ : DecidableEq (TwoSidedOrderPoset G S hS) := Classical.decEq _
  LocallyFiniteOrder.ofIcc (TwoSidedOrderPoset G S hS)
    (fun A B ↦ (TwoSidedOrderPoset.finite_Icc A B).toFinset)
    fun _ _ _ ↦ by rw [Set.Finite.mem_toFinset, Set.mem_Icc]

/-- An element `a` of `(G(ℕ), ≤_{S,l})` is minimal in the subset defined by a relative right
ideal `I` if and only if its matrix belongs to `rightIdealMinGenSet I`. -/
theorem minimal_leftOrderPoset_iff_mem_rightIdealMinGenSet {hS : S ≤ unipotentNatMonoid n}
    (I : RelRightIdeal G S) (a : LeftOrderPoset G S hS) :
    Minimal (· ∈ {x : LeftOrderPoset G S hS | x.val ∈ I}) a ↔
      a.val ∈ rightIdealMinGenSet I := by
  rw [rightIdealMinGenSet_eq_minimals]
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hmin
    refine ⟨hmin.prop, fun B hBI hBA ↦ ?_⟩
    exact congrArg LeftOrderPoset.val
      (hmin.eq_of_le (y := ⟨B, I.subset_natPoints hBI⟩) hBI hBA)
  · rintro ⟨haI, hmin⟩
    exact ⟨haI, fun b hbI hba ↦ LeftOrderPoset.ext (hmin b.val hbI hba) ▸ le_rfl⟩

/-- When `1 ∉ I`, minimal elements of `I*` inside `(G(ℕ), ≤_{S,l})` coincide with elements of
`rightIdealMinGenSet I`. -/
theorem minimal_leftOrderPoset_star_iff_mem_rightIdealMinGenSet_of_one_not_mem
    {hS : S ≤ unipotentNatMonoid n} {I : RelRightIdeal G S}
    (h1 : (1 : upperUnitriangularGroup (Fin n) ℤ) ∉ I) (a : LeftOrderPoset G S hS) :
    Minimal (· ∈ {x : LeftOrderPoset G S hS | x.val ∈ starSet (I : Set _)}) a ↔
      a.val ∈ rightIdealMinGenSet I := by
  have hset : {x : LeftOrderPoset G S hS | x.val ∈ starSet (I : Set _)} =
      {x : LeftOrderPoset G S hS | x.val ∈ I} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_starSet, SetLike.mem_coe, and_iff_left_iff_imp]
    intro hx hEq; exact h1 (hEq ▸ hx)
  rw [hset]
  exact minimal_leftOrderPoset_iff_mem_rightIdealMinGenSet I a

/-- For any subgroup `G ≤ U(n, ℤ)` and submonoid `S ≤ U(n, ℕ)`, the posets `(G(ℕ), ≤_{S,l})`,
`(G(ℕ), ≤_{S,r})`, and `(G(ℕ), ≤_{S,t})` are locally finite. -/
theorem theorem_intro_T4 (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) (hS : S ≤ unipotentNatMonoid n) :
    Nonempty (LocallyFiniteOrder (LeftOrderPoset G S hS)) ∧
      Nonempty (LocallyFiniteOrder (RightOrderPoset G S hS)) ∧
      Nonempty (LocallyFiniteOrder (TwoSidedOrderPoset G S hS)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

end LocalFiniteness

/-! ### Characterization of ideals via lower order ideals -/

section OrderIdeals

variable {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
  {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

/-- The poset `(S, ≤_{S,l})` equipped with the left `S`-order. -/
@[ext]
structure SubmonoidLeftPoset {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (hS : S ≤ unipotentNatMonoid n) where
  /-- The underlying upper-unitriangular integer matrix. -/
  val : upperUnitriangularGroup (Fin n) ℤ
  /-- Membership of the matrix in `S`. -/
  mem : val ∈ S

/-- The poset `(S, ≤_{S,r})` equipped with the right `S`-order. -/
@[ext]
structure SubmonoidRightPoset {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (hS : S ≤ unipotentNatMonoid n) where
  /-- The underlying upper-unitriangular integer matrix. -/
  val : upperUnitriangularGroup (Fin n) ℤ
  /-- Membership of the matrix in `S`. -/
  mem : val ∈ S

/-- The poset `(S, ≤_{S,t})` equipped with the two-sided `S`-order. -/
@[ext]
structure SubmonoidTwoSidedPoset {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (hS : S ≤ unipotentNatMonoid n) where
  /-- The underlying upper-unitriangular integer matrix. -/
  val : upperUnitriangularGroup (Fin n) ℤ
  /-- Membership of the matrix in `S`. -/
  mem : val ∈ S

instance instPartialOrderSubmonoidLeftPoset {hS : S ≤ unipotentNatMonoid n} :
    PartialOrder (SubmonoidLeftPoset S hS) where
  le A B := leftOrder S A.val B.val
  le_refl A := leftOrder_refl S A.val
  le_trans _ _ _ := leftOrder_trans
  le_antisymm _ _ h1 h2 := SubmonoidLeftPoset.ext (leftOrder_antisymm hS h1 h2)

instance instPartialOrderSubmonoidRightPoset {hS : S ≤ unipotentNatMonoid n} :
    PartialOrder (SubmonoidRightPoset S hS) where
  le A B := rightOrder S A.val B.val
  le_refl A := rightOrder_refl S A.val
  le_trans _ _ _ := rightOrder_trans
  le_antisymm _ _ h1 h2 := SubmonoidRightPoset.ext (rightOrder_antisymm hS h1 h2)

instance instPartialOrderSubmonoidTwoSidedPoset {hS : S ≤ unipotentNatMonoid n} :
    PartialOrder (SubmonoidTwoSidedPoset S hS) where
  le A B := twoSidedOrder S A.val B.val
  le_refl A := twoSidedOrder_refl S A.val
  le_trans _ _ _ := twoSidedOrder_trans
  le_antisymm _ _ h1 h2 := SubmonoidTwoSidedPoset.ext (twoSidedOrder_antisymm hS h1 h2)

theorem SubmonoidLeftPoset.le_iff_leftOrder {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidLeftPoset S hS) : A ≤ B ↔ leftOrder S A.val B.val := by rfl

@[simp]
theorem SubmonoidLeftPoset.le_iff {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidLeftPoset S hS) : A ≤ B ↔ A.val⁻¹ * B.val ∈ S :=
  (SubmonoidLeftPoset.le_iff_leftOrder A B).trans leftOrder_iff

theorem SubmonoidRightPoset.le_iff_rightOrder {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidRightPoset S hS) : A ≤ B ↔ rightOrder S A.val B.val := by rfl

@[simp]
theorem SubmonoidRightPoset.le_iff {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidRightPoset S hS) : A ≤ B ↔ B.val * A.val⁻¹ ∈ S :=
  (SubmonoidRightPoset.le_iff_rightOrder A B).trans rightOrder_iff

theorem SubmonoidTwoSidedPoset.le_iff_twoSidedOrder {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidTwoSidedPoset S hS) : A ≤ B ↔ twoSidedOrder S A.val B.val := by rfl

@[simp]
theorem SubmonoidTwoSidedPoset.le_iff {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidTwoSidedPoset S hS) :
    A ≤ B ↔ A.val⁻¹ * B.val ∈ S ∧ B.val * A.val⁻¹ ∈ S :=
  (SubmonoidTwoSidedPoset.le_iff_twoSidedOrder A B).trans twoSidedOrder_iff

/-- Every closed interval in `SubmonoidLeftPoset S hS` is finite. -/
theorem SubmonoidLeftPoset.finite_Icc {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidLeftPoset S hS) : (Set.Icc A B).Finite :=
  ((finite_Icc_leftOrder (G := ⊤) hS A.val B.val).preimage
    (fun _ _ _ _ h ↦ SubmonoidLeftPoset.ext h)).subset fun C ⟨hAC, hCB⟩ ↦
      ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _, hS C.mem⟩, hAC, hCB⟩

/-- Every closed interval in `SubmonoidRightPoset S hS` is finite. -/
theorem SubmonoidRightPoset.finite_Icc {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidRightPoset S hS) : (Set.Icc A B).Finite :=
  ((finite_Icc_rightOrder (G := ⊤) hS A.val B.val).preimage
    (fun _ _ _ _ h ↦ SubmonoidRightPoset.ext h)).subset fun C ⟨hAC, hCB⟩ ↦
      ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _, hS C.mem⟩, hAC, hCB⟩

/-- Every closed interval in `SubmonoidTwoSidedPoset S hS` is finite. -/
theorem SubmonoidTwoSidedPoset.finite_Icc {hS : S ≤ unipotentNatMonoid n}
    (A B : SubmonoidTwoSidedPoset S hS) : (Set.Icc A B).Finite :=
  ((finite_Icc_twoSidedOrder (G := ⊤) hS A.val B.val).preimage
    (fun _ _ _ _ h ↦ SubmonoidTwoSidedPoset.ext h)).subset fun C ⟨hAC, hCB⟩ ↦
      ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _, hS C.mem⟩, hAC, hCB⟩

noncomputable instance instLocallyFiniteOrderSubmonoidLeftPoset {hS : S ≤ unipotentNatMonoid n} :
    LocallyFiniteOrder (SubmonoidLeftPoset S hS) :=
  let _ : DecidableEq (SubmonoidLeftPoset S hS) := Classical.decEq _
  LocallyFiniteOrder.ofIcc (SubmonoidLeftPoset S hS)
    (fun A B ↦ (SubmonoidLeftPoset.finite_Icc A B).toFinset)
    fun _ _ _ ↦ by rw [Set.Finite.mem_toFinset, Set.mem_Icc]

noncomputable instance instLocallyFiniteOrderSubmonoidRightPoset {hS : S ≤ unipotentNatMonoid n} :
    LocallyFiniteOrder (SubmonoidRightPoset S hS) :=
  let _ : DecidableEq (SubmonoidRightPoset S hS) := Classical.decEq _
  LocallyFiniteOrder.ofIcc (SubmonoidRightPoset S hS)
    (fun A B ↦ (SubmonoidRightPoset.finite_Icc A B).toFinset)
    fun _ _ _ ↦ by rw [Set.Finite.mem_toFinset, Set.mem_Icc]

noncomputable instance instLocallyFiniteOrderSubmonoidTwoSidedPoset
    {hS : S ≤ unipotentNatMonoid n} :
    LocallyFiniteOrder (SubmonoidTwoSidedPoset S hS) :=
  let _ : DecidableEq (SubmonoidTwoSidedPoset S hS) := Classical.decEq _
  LocallyFiniteOrder.ofIcc (SubmonoidTwoSidedPoset S hS)
    (fun A B ↦ (SubmonoidTwoSidedPoset.finite_Icc A B).toFinset)
    fun _ _ _ ↦ by rw [Set.Finite.mem_toFinset, Set.mem_Icc]

/-- A subset `I ⊆ S` is closed under right multiplication by `S` if and only if `S \ I` is a
lower order ideal of `(S, ≤_{S,l})`. -/
theorem isLowerSet_sdiff_iff_isRightIdeal (hS : S ≤ unipotentNatMonoid n)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (S : Set _)) :
    IsLowerSet {x : SubmonoidLeftPoset S hS | x.val ∉ I} ↔
      ∀ X ∈ I, ∀ Y ∈ S, X * Y ∈ I := by
  constructor
  · intro hlow X hX Y hY
    by_contra hXY
    have hle : (⟨X, hI hX⟩ : SubmonoidLeftPoset S hS) ≤ ⟨X * Y, S.mul_mem (hI hX) hY⟩ :=
      leftOrder_iff_exists_mul.mpr ⟨Y, hY, rfl⟩
    exact hlow hle hXY hX
  · intro hright A B hBA hA hB
    rcases leftOrder_iff_exists_mul.mp hBA with ⟨C, hCS, hEq⟩
    exact hA (hEq ▸ hright B.val hB C hCS)

/-- For `S ≤ G(ℕ)` and `I ⊆ S`, `S \ I` is a lower order ideal of `(S, ≤_{S,l})` if and only if
`I` is the carrier of a right ideal of `S`. -/
theorem isLowerSet_sdiff_iff_exists_relRightIdeal (hS : S ≤ natPoints G)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (S : Set _)) :
    IsLowerSet
        {x : SubmonoidLeftPoset S (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) | x.val ∉ I} ↔
      ∃ J : RelRightIdeal G S, (J : Set _) = I ∧ IsRightIdeal J := by
  rw [isLowerSet_sdiff_iff_isRightIdeal (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) hI]
  constructor
  · exact fun hright ↦ ⟨⟨I, hI.trans hS, fun _ _ hA hB ↦ hright _ hA _ hB⟩, rfl,
      (isRightIdeal_iff _).mpr hI⟩
  · rintro ⟨J, rfl, _⟩ X hX Y hY; exact J.mul_right_mem hX hY

/-- A subset `I ⊆ S` is closed under left multiplication by `S` if and only if `S \ I` is a
lower order ideal of `(S, ≤_{S,r})`. -/
theorem isLowerSet_sdiff_iff_isLeftIdeal (hS : S ≤ unipotentNatMonoid n)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (S : Set _)) :
    IsLowerSet {x : SubmonoidRightPoset S hS | x.val ∉ I} ↔
      ∀ X ∈ S, ∀ Y ∈ I, X * Y ∈ I := by
  constructor
  · intro hlow X hX Y hY
    by_contra hXY
    have hle : (⟨Y, hI hY⟩ : SubmonoidRightPoset S hS) ≤ ⟨X * Y, S.mul_mem hX (hI hY)⟩ :=
      rightOrder_iff_exists_mul.mpr ⟨X, hX, rfl⟩
    exact hlow hle hXY hY
  · intro hleft A B hBA hA hB
    rcases rightOrder_iff_exists_mul.mp hBA with ⟨C, hCS, hEq⟩
    exact hA (hEq ▸ hleft C hCS B.val hB)

/-- For `S ≤ G(ℕ)` and `I ⊆ S`, `S \ I` is a lower order ideal of `(S, ≤_{S,r})` if and only if
`I` is the carrier of a left ideal of `S`. -/
theorem isLowerSet_sdiff_iff_exists_relLeftIdeal (hS : S ≤ natPoints G)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (S : Set _)) :
    IsLowerSet
        {x : SubmonoidRightPoset S (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) | x.val ∉ I} ↔
      ∃ J : RelLeftIdeal G S, (J : Set _) = I ∧ IsLeftIdeal J := by
  rw [isLowerSet_sdiff_iff_isLeftIdeal (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) hI]
  constructor
  · exact fun hleft ↦ ⟨⟨I, hI.trans hS, fun _ _ hA hB ↦ hleft _ hA _ hB⟩, rfl,
      (isLeftIdeal_iff _).mpr hI⟩
  · rintro ⟨J, rfl, _⟩ X hX Y hY; exact J.mul_left_mem hX hY

/-- A subset `I ⊆ S` is a two-sided ideal of `S` if and only if `S \ I` is a lower order ideal
of both `(S, ≤_{S,l})` and `(S, ≤_{S,r})`. -/
theorem isLowerSet_sdiff_left_and_right_iff_isIdeal (hS : S ≤ unipotentNatMonoid n)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (S : Set _)) :
    (IsLowerSet {x : SubmonoidLeftPoset S hS | x.val ∉ I} ∧
        IsLowerSet {x : SubmonoidRightPoset S hS | x.val ∉ I}) ↔
      (∀ X ∈ I, ∀ Y ∈ S, X * Y ∈ I) ∧ (∀ X ∈ S, ∀ Y ∈ I, X * Y ∈ I) :=
  and_congr (isLowerSet_sdiff_iff_isRightIdeal hS hI) (isLowerSet_sdiff_iff_isLeftIdeal hS hI)

/-- For `S ≤ G(ℕ)` and `I ⊆ S`, `S \ I` is a lower order ideal of both `(S, ≤_{S,l})` and
`(S, ≤_{S,r})` if and only if `I` is the carrier of a two-sided ideal of `S`. -/
theorem isLowerSet_sdiff_left_and_right_iff_exists_relTwoSidedIdeal (hS : S ≤ natPoints G)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (S : Set _)) :
    (IsLowerSet
          {x : SubmonoidLeftPoset S (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) | x.val ∉ I} ∧
        IsLowerSet
          {x : SubmonoidRightPoset S (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) | x.val ∉ I}) ↔
      ∃ J : RelTwoSidedIdeal G S, (J : Set _) = I ∧ IsIdeal J := by
  rw [isLowerSet_sdiff_left_and_right_iff_isIdeal
    (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) hI]
  constructor
  · rintro ⟨hright, hleft⟩
    exact ⟨⟨I, hI.trans hS, fun _ _ hA hB ↦ hright _ hA _ hB,
      fun _ _ hA hB ↦ hleft _ hA _ hB⟩, rfl, (isIdeal_iff _).mpr hI⟩
  · rintro ⟨J, rfl, _⟩
    exact ⟨fun _ hX _ hY ↦ J.mul_right_mem hX hY, fun _ hX _ hY ↦ J.mul_left_mem hX hY⟩

/-- If `I` is a two-sided ideal of `S`, then `S \ I` is a lower order ideal of `(S, ≤_{S,t})`. -/
theorem isLowerSet_sdiff_twoSided_of_isIdeal (hS : S ≤ unipotentNatMonoid n)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)}
    (hI : (∀ X ∈ I, ∀ Y ∈ S, X * Y ∈ I) ∧ (∀ X ∈ S, ∀ Y ∈ I, X * Y ∈ I)) :
    IsLowerSet {x : SubmonoidTwoSidedPoset S hS | x.val ∉ I} := by
  intro A B hBA hA hB
  rcases leftOrder_iff_exists_mul.mp (leftOrder_iff.mpr (twoSidedOrder_iff.mp hBA).1) with
    ⟨C, hCS, hEq⟩
  exact hA (hEq ▸ hI.1 B.val hB C hCS)

/-- For any relative two-sided ideal `J` of `S`, `S \ J` is a lower order ideal of
`(S, ≤_{S,t})`. -/
theorem isLowerSet_sdiff_twoSided_of_relTwoSidedIdeal (hS : S ≤ unipotentNatMonoid n)
    (J : RelTwoSidedIdeal G S) :
    IsLowerSet {x : SubmonoidTwoSidedPoset S hS | x.val ∉ J} :=
  isLowerSet_sdiff_twoSided_of_isIdeal hS
    ⟨fun _ hA _ hB ↦ J.mul_right_mem hA hB, fun _ hA _ hB ↦ J.mul_left_mem hA hB⟩

/-- When `S` is commutative, a subset `I ⊆ S` is a two-sided ideal of `S` if and only if
`S \ I` is a lower order ideal of `(S, ≤_{S,t})`. -/
theorem isLowerSet_sdiff_twoSided_iff_isIdeal_of_comm (hS : S ≤ unipotentNatMonoid n)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (S : Set _)) :
    IsLowerSet {x : SubmonoidTwoSidedPoset S hS | x.val ∉ I} ↔
      (∀ X ∈ I, ∀ Y ∈ S, X * Y ∈ I) ∧ (∀ X ∈ S, ∀ Y ∈ I, X * Y ∈ I) := by
  refine ⟨fun hlow ↦ ?_, isLowerSet_sdiff_twoSided_of_isIdeal hS⟩
  have hright : ∀ X ∈ I, ∀ Y ∈ S, X * Y ∈ I := by
    intro X hX Y hY
    by_contra hXY
    have hle : (⟨X, hI hX⟩ : SubmonoidTwoSidedPoset S hS) ≤ ⟨X * Y, S.mul_mem (hI hX) hY⟩ :=
      twoSidedOrder_iff.mpr
        ⟨leftOrder_iff.mp (leftOrder_iff_exists_mul.mpr ⟨Y, hY, rfl⟩),
         rightOrder_iff.mp (rightOrder_iff_exists_mul.mpr ⟨Y, hY, hcomm X (hI hX) Y hY⟩)⟩
    exact hlow hle hXY hX
  exact ⟨hright, fun X hX Y hY ↦ hcomm Y (hI hY) X hX ▸ hright Y hY X hX⟩

/-- A subset `I ⊆ G(ℕ)` is closed under right multiplication by `S` if and only if `G(ℕ) \ I`
is a lower order ideal of `(G(ℕ), ≤_{S,l})`. -/
theorem isLowerSet_sdiff_leftOrderPoset_iff_relRightIdeal (hS : S ≤ natPoints G)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (natPoints G : Set _)) :
    IsLowerSet
        {x : LeftOrderPoset G S (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) | x.val ∉ I} ↔
      ∀ X ∈ I, ∀ Y ∈ S, X * Y ∈ I := by
  constructor
  · intro hlow X hX Y hY
    by_contra hXY
    let hSU : S ≤ unipotentNatMonoid n := hS.trans fun _ h ↦ (mem_natPoints.mp h).2
    have hle : (⟨X, hI hX⟩ : LeftOrderPoset G S hSU) ≤ ⟨X * Y, mul_mem (hI hX) (hS hY)⟩ :=
      leftOrder_iff_exists_mul.mpr ⟨Y, hY, rfl⟩
    exact hlow hle hXY hX
  · intro hright A B hBA hA hB
    rcases leftOrder_iff_exists_mul.mp hBA with ⟨C, hCS, hEq⟩
    exact hA (hEq ▸ hright B.val hB C hCS)

/-- A subset `I ⊆ G(ℕ)` is closed under left multiplication by `S` if and only if `G(ℕ) \ I`
is a lower order ideal of `(G(ℕ), ≤_{S,r})`. -/
theorem isLowerSet_sdiff_rightOrderPoset_iff_relLeftIdeal (hS : S ≤ natPoints G)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ (natPoints G : Set _)) :
    IsLowerSet
        {x : RightOrderPoset G S (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) | x.val ∉ I} ↔
      ∀ X ∈ S, ∀ Y ∈ I, X * Y ∈ I := by
  constructor
  · intro hlow X hX Y hY
    by_contra hXY
    let hSU : S ≤ unipotentNatMonoid n := hS.trans fun _ h ↦ (mem_natPoints.mp h).2
    have hle : (⟨Y, hI hY⟩ : RightOrderPoset G S hSU) ≤ ⟨X * Y, mul_mem (hS hX) (hI hY)⟩ :=
      rightOrder_iff_exists_mul.mpr ⟨X, hX, rfl⟩
    exact hlow hle hXY hY
  · intro hleft A B hBA hA hB
    rcases rightOrder_iff_exists_mul.mp hBA with ⟨C, hCS, hEq⟩
    exact hA (hEq ▸ hleft C hCS B.val hB)

end OrderIdeals

end Papers.arxiv_2407_06319
