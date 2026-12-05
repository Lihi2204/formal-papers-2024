module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Unions of intervals in codes
   based on powers of sets", arXiv:2408.15144, https://arxiv.org/abs/2408.15144, DOI:
   https://doi.org/10.1016/j.ejc.2026.104350. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_15144.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Unions of Several Intervals: Value-Set Spanning, $\mathbb{F}_2$ Independence, and Codes

This module formalizes Section 3 (*"Extending the proof to unions of several intervals"*) of Thomas
Karam, *"Unions of intervals in codes based on powers of sets"* (`arXiv:2408.15144`), in Lean with
standard axioms.

## Main declarations

* **Coordinate-value sets and intermediate value sets**: `coordValues`, `valueSet`,
  `coordSetFamily`, `card_coordSetFamily`, `linearIndependent_setIndicator_valueSet`,
  `setIndicator_setPow_mem_span_valueSet`, `valueBetweenSet`,
  `valueBetweenSet_eq_valueSet_of_card_eq`, `setIndicator_valueBetweenSet_eq_sum`,
  `setIndicator_valueSet_eq_setIndicator_valueBetweenSet_sub_sum`.
* **Toggle-boundary bijection and cardinality equality**: `toggleSet`, `fromToggleSet`,
  `card_toggleSet`, `fromToggleSet_toggleSet`, `toggleSet_fromToggleSet`,
  `card_powerset_consecutiveIntervalCount_eq`, `card_intervalUnionFamily_eq_sum_choose_succ`,
  `card_intervalUnionFamily`, `card_intervalUnionFamily_eq_card_coordSetFamily`,
  `card_setIndicator_setPow_eq_card_setIndicator_valueSet`,
  `ncard_setIndicator_setPow_eq_ncard_setIndicator_valueSet`,
  `ncard_setIndicator_setPow_eq_ncard_setIndicator_valueSet_zmod_two`.
* **Endpoint-perturbation cube identity**: `omegaCube`, `omegaWeight`, `pairedIntervalUnion`,
  `pairedIntervalUnionFin`, `pairedIntervalUnion_eq_sdiff`, `sum_omegaCube_neg_one_pow`,
  `sum_omegaCube_setIndicator_setPow_eq`, `sum_omegaCube_setIndicator_setPow_fin_eq`,
  `setIndicator_valueBetweenSet_mem_span_intervalUnionFamily`.
* **Value-set spanning, subspace equality, and linear independence**:
  `setIndicator_valueSet_mem_span_intervalUnionFamily`,
  `setIndicator_valueSet_mem_span_intervalUnionFamily_zmod_two`,
  `span_setIndicator_intervalUnionFamily_eq_span_valueSet`,
  `linearIndependent_setIndicator_intervalUnionFamily_ring`,
  `linearIndependent_setIndicator_intervalUnionFamily_field`,
  `linearIndependent_setIndicator_intervalUnionFamily`,
  `linearIndepOn_setIndicator_intervalUnionFamily`.
* **Main code existence for unions of at most $\lfloor d / 2 \rfloor$ intervals and sharpness**:
  `intervalUnionPowFamily`, `isBipartite_symmDiffGraph_intervalUnionPowFamily`,
  `exists_gridPowerset_eq_half_avoids_intervalUnion_even`,
  `exists_gridPowerset_eq_half_avoids_intervalUnion`,
  `exists_gridPowerset_density_half_avoids_intervalUnion`,
  `ncard_setIndicator_valueSet_lt_ncard_setIndicator_setPow_of_lt`,
  `consecutiveIntervalCount_le_div_two_add_one`,
  `sum_neg_one_pow_card_setIndicator_setPow_eq_zero`,
  `not_linearIndependent_setIndicator_intervalUnionFamily_of_lt`.

## Source correspondence

* `\label{No powers of unions of intervals as symmetric differences}` (`main.tex` lines 120–124,
  proved in Section 3 lines 213–220 and 273): `isBipartite_symmDiffGraph_intervalUnionPowFamily`,
  `exists_gridPowerset_eq_half_avoids_intervalUnion_even`,
  `exists_gridPowerset_eq_half_avoids_intervalUnion`,
  `exists_gridPowerset_density_half_avoids_intervalUnion`.
* `\label{linear independence in the general case}` (`main.tex` lines 221–230):
  `coordValues`, `valueSet`, `coordSetFamily`, `linearIndependent_setIndicator_valueSet`,
  `span_setIndicator_intervalUnionFamily_le_span_valueSet`,
  `span_setIndicator_intervalUnionFamily_eq_span_valueSet`,
  `linearIndependent_setIndicator_intervalUnionFamily_ring`,
  `linearIndependent_setIndicator_intervalUnionFamily_field`,
  `linearIndependent_setIndicator_intervalUnionFamily`,
  `linearIndepOn_setIndicator_intervalUnionFamily`.
* `\label{equality between cardinalities}` (`main.tex` lines 234–243):
  `toggleSet`, `fromToggleSet`, `card_powerset_consecutiveIntervalCount_eq`,
  `card_intervalUnionFamily_eq_sum_choose_succ`, `card_intervalUnionFamily`,
  `card_intervalUnionFamily_eq_card_coordSetFamily`,
  `card_setIndicator_setPow_eq_card_setIndicator_valueSet`,
  `ncard_setIndicator_setPow_eq_ncard_setIndicator_valueSet`,
  `ncard_setIndicator_setPow_eq_ncard_setIndicator_valueSet_zmod_two`.
* `\label{spanning in the general case}` (`main.tex` lines 249–253 and 275–284):
  `valueBetweenSet`, `valueBetweenSet_eq_valueSet_of_card_eq`,
  `setIndicator_valueBetweenSet_eq_sum`,
  `setIndicator_valueSet_eq_setIndicator_valueBetweenSet_sub_sum`,
  `setIndicator_valueSet_mem_span_intervalUnionFamily`,
  `setIndicator_valueSet_mem_span_intervalUnionFamily_zmod_two`.
* `\label{identity with omega}` and `\label{generating indicators of value sets}` (`main.tex`
  lines 255–268): `omegaCube`, `omegaWeight`, `pairedIntervalUnion`, `pairedIntervalUnionFin`,
  `sum_omegaCube_setIndicator_setPow_eq`, `sum_omegaCube_setIndicator_setPow_fin_eq`,
  `setIndicator_valueBetweenSet_mem_span_intervalUnionFamily`.
* Sharpness obstruction for $k > \lfloor d / 2 \rfloor$ (`main.tex` line 287):
  `ncard_setIndicator_valueSet_lt_ncard_setIndicator_setPow_of_lt`,
  `consecutiveIntervalCount_le_div_two_add_one`,
  `sum_neg_one_pow_card_setIndicator_setPow_eq_zero`,
  `not_linearIndependent_setIndicator_intervalUnionFamily_of_lt`.

## Formalization Notes

None. (In the inductive step on `main.tex` line 281, equations `(2)`–`(3)` write $V(T, T')$ where
$J' = [a_1', a_2'] \cup \dots \cup [a_{d-1}', a_d']$ from the preceding paragraph on line 279 is
intended; decomposing $V(T, J')$ over $\{T'' \subseteq J' \mid T \subsetneq T'',\, |T''| \le d\}$
yields the exact same inductive step.)
-/

public section

namespace Papers.arxiv_2408_15144

/-! ### 1. Coordinate-Value Sets $V(T)$ and Intermediate Value Sets $V(E, J)$ -/

/-- The finite set $\{x_1, \dots, x_d\}$ of coordinate values of `x : Fin d → ℕ`. -/
def coordValues {d : ℕ} (x : Fin d → ℕ) : Finset ℕ := Finset.univ.image x
/-- Definitional expansion of `coordValues`. -/
theorem coordValues_def {d : ℕ} (x : Fin d → ℕ) : coordValues x = Finset.univ.image x := by rfl
/-- Membership in `coordValues x` holds if and only if some coordinate of `x` equals `a`. -/
@[simp, grind =] theorem mem_coordValues {d : ℕ} {x : Fin d → ℕ} {a : ℕ} :
    a ∈ coordValues x ↔ ∃ i : Fin d, x i = a := by simp [coordValues_def]

/-- A tuple `x : Fin d → ℕ` takes at most `d` distinct coordinate values. -/
theorem card_coordValues_le {d : ℕ} (x : Fin d → ℕ) : (coordValues x).card ≤ d := by
  rw [coordValues_def]; exact Finset.card_image_le.trans (by simp)
/-- For `1 ≤ d`, the set of coordinate values `coordValues x` is non-empty. -/
theorem coordValues_nonempty {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℕ) : (coordValues x).Nonempty :=
  ⟨x ⟨0, hd⟩, mem_coordValues.mpr ⟨⟨0, hd⟩, rfl⟩⟩
/-- For `1 ≤ d`, `coordValues x` has cardinality at least `1`. -/
theorem one_le_card_coordValues {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℕ) : 1 ≤ (coordValues x).card :=
  Finset.card_pos.mpr (coordValues_nonempty hd x)

/-- `x ∈ setPow S d` holds if and only if `coordValues x ⊆ S`. -/
theorem coordValues_subset_iff_mem_setPow {d : ℕ} {x : Fin d → ℕ} {S : Finset ℕ} :
    coordValues x ⊆ S ↔ x ∈ setPow S d := by
  rw [Finset.subset_iff, mem_setPow]
  exact ⟨fun h i ↦ h (mem_coordValues.mpr ⟨i, rfl⟩),
    fun h a ha ↦ by obtain ⟨i, rfl⟩ := mem_coordValues.mp ha; exact h i⟩
/-- `coordValues x ⊆ intervalOne n` holds if and only if `x ∈ grid n d`. -/
theorem coordValues_subset_intervalOne_iff {n d : ℕ} {x : Fin d → ℕ} :
    coordValues x ⊆ intervalOne n ↔ x ∈ grid n d := by
  rw [coordValues_subset_iff_mem_setPow, setPow_intervalOne]

/-- Exact coordinate-value set $V(T) = \{x \in [n]^d \mid \{x_1, \dots, x_d\} = T\}$. -/
def valueSet (n d : ℕ) (T : Finset ℕ) : Finset (Fin d → ℕ) :=
  (grid n d).filter fun x ↦ coordValues x = T
/-- Definitional expansion of `valueSet`. -/
theorem valueSet_def (n d : ℕ) (T : Finset ℕ) :
    valueSet n d T = (grid n d).filter fun x ↦ coordValues x = T := by rfl
/-- Membership in `valueSet n d T` holds iff `x ∈ grid n d` and `coordValues x = T`. -/
@[simp, grind =] theorem mem_valueSet {n d : ℕ} {T : Finset ℕ} {x : Fin d → ℕ} :
    x ∈ valueSet n d T ↔ x ∈ grid n d ∧ coordValues x = T := by rw [valueSet_def, Finset.mem_filter]
/-- Every `valueSet n d T` is contained in `grid n d`. -/
theorem valueSet_subset_grid (n d : ℕ) (T : Finset ℕ) : valueSet n d T ⊆ grid n d := by
  rw [valueSet_def]; exact Finset.filter_subset _ _

/-- For `1 ≤ d`, `valueSet n d T` is non-empty iff `T ⊆ intervalOne n` and `1 ≤ T.card ≤ d`. -/
theorem valueSet_nonempty_iff {n d : ℕ} (hd : 1 ≤ d) {T : Finset ℕ} :
    (valueSet n d T).Nonempty ↔ T ⊆ intervalOne n ∧ 1 ≤ T.card ∧ T.card ≤ d := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hT, hT1, hTd⟩ ↦ ?_⟩
  · obtain ⟨hxg, rfl⟩ := mem_valueSet.mp hx
    exact ⟨coordValues_subset_intervalOne_iff.mpr hxg,
      one_le_card_coordValues hd x, card_coordValues_le x⟩
  · let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
    let x : Fin d → ℕ := fun i ↦ if hi : i.1 < T.card then e ⟨i.1, hi⟩ else e ⟨0, hT1⟩
    have hxT : coordValues x ⊆ T := fun a ha ↦ by
      obtain ⟨i, rfl⟩ := mem_coordValues.mp ha; dsimp only [x]
      split_ifs with hi <;> exact Finset.orderEmbOfFin_mem T rfl _
    have hTx : T ⊆ coordValues x := fun b hb ↦ by
      have hb_img : b ∈ Finset.image e Finset.univ := by rwa [Finset.image_orderEmbOfFin_univ T rfl]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_img
      exact mem_coordValues.mpr ⟨⟨j.1, j.2.trans_le hTd⟩, by simp only [x, j.2, ↓reduceDIte]⟩
    exact ⟨x, mem_valueSet.mpr ⟨coordValues_subset_intervalOne_iff.mp (hxT.trans hT),
      Finset.Subset.antisymm hxT hTx⟩⟩

/-- Value sets `valueSet n d T` for distinct subsets `T` are pairwise disjoint. -/
theorem pairwiseDisjoint_valueSet (n d : ℕ) :
    Pairwise fun T₁ T₂ : Finset ℕ ↦ Disjoint (valueSet n d T₁) (valueSet n d T₂) :=
  fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((mem_valueSet.mp hx₁).2.symm.trans (mem_valueSet.mp hx₂).2)

/-- Partition of `setPow S d` (`S ⊆ intervalOne n`, `1 ≤ d`) into disjoint value sets `V(T)`. -/
theorem setPow_eq_biUnion_valueSet {n d : ℕ} (hd : 1 ≤ d) {S : Finset ℕ}
    (hS : S ⊆ intervalOne n) :
    setPow S d =
      ((intervalOne n).powerset.filter fun T ↦ 1 ≤ T.card ∧ T.card ≤ d ∧ T ⊆ S).biUnion
        (valueSet n d) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, mem_valueSet]
  exact ⟨fun hx ↦ ⟨coordValues x, ⟨(coordValues_subset_iff_mem_setPow.mpr hx).trans hS,
      one_le_card_coordValues hd x, card_coordValues_le x,
      coordValues_subset_iff_mem_setPow.mpr hx⟩, setPow_subset_grid hS hx, rfl⟩,
    fun ⟨_, ⟨_, _, _, hTS⟩, _, hTx⟩ ↦ coordValues_subset_iff_mem_setPow.mp (hTx ▸ hTS)⟩

/-- Index family $\{T \subseteq [n] \mid 1 \le |T| \le d\}$ of non-empty coordinate-value sets. -/
def coordSetFamily (n d : ℕ) : Finset (Finset ℕ) :=
  (intervalOne n).powerset.filter fun T ↦ 1 ≤ T.card ∧ T.card ≤ d
/-- Definitional expansion of `coordSetFamily`. -/
theorem coordSetFamily_def (n d : ℕ) :
    coordSetFamily n d = (intervalOne n).powerset.filter fun T ↦ 1 ≤ T.card ∧ T.card ≤ d := by rfl
/-- Membership characterization for `coordSetFamily n d`. -/
@[simp, grind =] theorem mem_coordSetFamily {n d : ℕ} {T : Finset ℕ} :
    T ∈ coordSetFamily n d ↔ T ⊆ intervalOne n ∧ 1 ≤ T.card ∧ T.card ≤ d := by
  rw [coordSetFamily_def, Finset.mem_filter, Finset.mem_powerset]

/-- `(coordSetFamily n d).card = ∑ m ∈ Finset.Icc 1 d, n.choose m`. -/
theorem card_coordSetFamily (n d : ℕ) :
    (coordSetFamily n d).card = ∑ m ∈ Finset.Icc 1 d, n.choose m := by
  have hpart : coordSetFamily n d =
      (Finset.Icc 1 d).biUnion fun m ↦ (intervalOne n).powersetCard m := by
    ext T
    simp only [mem_coordSetFamily, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun ⟨hT, h1, hd'⟩ ↦ ⟨T.card, ⟨h1, hd'⟩, hT, rfl⟩,
      fun ⟨m, ⟨h1, hd'⟩, hT, hm⟩ ↦ ⟨hT, hm ▸ h1, hm ▸ hd'⟩⟩
  have hdj : ((Finset.Icc 1 d : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun m ↦ (intervalOne n).powersetCard m := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [hpart, Finset.card_biUnion hdj]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.card_powersetCard, card_intervalOne]

/-- For `1 ≤ d`, the map `valueSet n d` is injective on `coordSetFamily n d`. -/
theorem injOn_valueSet_coordSetFamily {n d : ℕ} (hd : 1 ≤ d) :
    Set.InjOn (valueSet n d) (coordSetFamily n d) := by
  intro T₁ hT₁ T₂ _ heq
  obtain ⟨x, hx₁⟩ := (valueSet_nonempty_iff hd).mpr (mem_coordSetFamily.mp hT₁)
  have hx₂ : x ∈ valueSet n d T₂ := heq ▸ hx₁
  rw [← (mem_valueSet.mp hx₁).2, ← (mem_valueSet.mp hx₂).2]

/-- For `1 ≤ d` and `(1 : R) ≠ 0`, `T ↦ setIndicator R (valueSet n d T)` is injective on
`coordSetFamily n d`. -/
theorem injOn_setIndicator_valueSet_coordSetFamily (R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    {n d : ℕ} (hd : 1 ≤ d) :
    Set.InjOn (fun T ↦ setIndicator R (valueSet n d T)) (coordSetFamily n d) :=
  (setIndicator_injective R).comp_injOn (injOn_valueSet_coordSetFamily hd)

/-- Because the sets `valueSet n d T` (`T ∈ coordSetFamily n d`) are non-empty and pairwise
disjoint, their indicator functions are linearly independent over any commutative ring. -/
theorem linearIndependent_setIndicator_valueSet (R : Type*) [CommRing R]
    {n d : ℕ} (hd : 1 ≤ d) :
    LinearIndependent R (fun T : coordSetFamily n d ↦ setIndicator R (valueSet n d T.1)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg T₀
  obtain ⟨x, hx₀⟩ := (valueSet_nonempty_iff hd).mpr (mem_coordSetFamily.mp T₀.2)
  have hx_eval := congr_fun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx_eval
  rw [Fintype.sum_eq_single T₀] at hx_eval
  · rwa [setIndicator_of_mem R hx₀, mul_one] at hx_eval
  · intro T hne
    have hnot : x ∉ valueSet n d T.1 := Finset.disjoint_left.mp
      (pairwiseDisjoint_valueSet n d (fun h ↦ hne (Subtype.ext h.symm))) hx₀
    rw [setIndicator_of_notMem R hnot, mul_zero]

/-- Indicator decomposition of `setPow S d` (`S ⊆ intervalOne n`, `1 ≤ d`) over `valueSet`. -/
theorem setIndicator_setPow_eq_sum_valueSet (R : Type*) [AddCommMonoid R] [One R]
    {n d : ℕ} (hd : 1 ≤ d) {S : Finset ℕ} (hS : S ⊆ intervalOne n) :
    setIndicator R (setPow S d) =
      ∑ T ∈ (coordSetFamily n d).filter (· ⊆ S), setIndicator R (valueSet n d T) := by
  have hfilt : ((intervalOne n).powerset.filter fun T ↦ 1 ≤ T.card ∧ T.card ≤ d ∧ T ⊆ S) =
      (coordSetFamily n d).filter (· ⊆ S) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, mem_coordSetFamily]; tauto
  rw [setPow_eq_biUnion_valueSet hd hS, hfilt, setIndicator_biUnion]
  exact fun _ _ _ _ hne ↦ pairwiseDisjoint_valueSet n d hne

/-- For `S ⊆ intervalOne n` and `1 ≤ d`, `setIndicator R (setPow S d)` lies in the `R`-span of
`{setIndicator R (valueSet n d T) | T ∈ coordSetFamily n d}`. -/
theorem setIndicator_setPow_mem_span_valueSet (R : Type*) [CommRing R] {n d : ℕ} (hd : 1 ≤ d)
    {S : Finset ℕ} (hS : S ⊆ intervalOne n) :
    setIndicator R (setPow S d) ∈
      Submodule.span R
        (Set.range fun T : coordSetFamily n d ↦ setIndicator R (valueSet n d T.1)) := by
  rw [setIndicator_setPow_eq_sum_valueSet R hd hS]
  exact Submodule.sum_mem _ fun T hT ↦
    Submodule.subset_span ⟨⟨T, (Finset.mem_filter.mp hT).1⟩, rfl⟩

/-- Subspace inclusion $\langle \mathbb{1}_{S^d} : S \in \mathcal{I}_k \rangle \subseteq
\langle \mathbb{1}_{V(T)} : 1 \le |T| \le d \rangle$ over any commutative ring `R`. -/
theorem span_setIndicator_intervalUnionFamily_le_span_valueSet (R : Type*) [CommRing R]
    {n k d : ℕ} (hd : 1 ≤ d) :
    Submodule.span R
        (Set.range fun S : intervalUnionFamily n k ↦ setIndicator R (setPow S.1 d)) ≤
      Submodule.span R
        (Set.range fun T : coordSetFamily n d ↦ setIndicator R (valueSet n d T.1)) :=
  Submodule.span_le.mpr fun _ ⟨S, hS⟩ ↦
    hS ▸ setIndicator_setPow_mem_span_valueSet R hd (mem_intervalUnionFamily.mp S.2).1

/-- Intermediate value set $V(E, J) = \{x \in [n]^d \mid E \subseteq \mathrm{coordValues}(x)
\subseteq J\}$. -/
def valueBetweenSet (n d : ℕ) (E J : Finset ℕ) : Finset (Fin d → ℕ) :=
  (grid n d).filter fun x ↦ E ⊆ coordValues x ∧ coordValues x ⊆ J
/-- Definitional expansion of `valueBetweenSet`. -/
theorem valueBetweenSet_def (n d : ℕ) (E J : Finset ℕ) :
    valueBetweenSet n d E J =
      (grid n d).filter fun x ↦ E ⊆ coordValues x ∧ coordValues x ⊆ J := by rfl
/-- Membership characterization for `valueBetweenSet n d E J`. -/
@[simp, grind =] theorem mem_valueBetweenSet {n d : ℕ} {E J : Finset ℕ} {x : Fin d → ℕ} :
    x ∈ valueBetweenSet n d E J ↔
      x ∈ grid n d ∧ E ⊆ coordValues x ∧ coordValues x ⊆ J := by
  rw [valueBetweenSet_def, Finset.mem_filter]

/-- Base-case collapse at `E.card = d`: when `E ⊆ J` and `E.card = d`, `V(E, J) = V(E)`. -/
theorem valueBetweenSet_eq_valueSet_of_card_eq {n d : ℕ} {E J : Finset ℕ} (hEJ : E ⊆ J)
    (hcard : E.card = d) :
    valueBetweenSet n d E J = valueSet n d E := by
  ext x; simp only [mem_valueBetweenSet, mem_valueSet]
  exact ⟨fun ⟨hxg, hEx, _⟩ ↦
      ⟨hxg, (Finset.eq_of_subset_of_card_le hEx (hcard ▸ card_coordValues_le x)).symm⟩,
    fun ⟨hxg, hxeq⟩ ↦ ⟨hxg, hxeq ▸ le_rfl, hxeq ▸ hEJ⟩⟩

/-- Partition of `valueBetweenSet n d E J` (`1 ≤ d`) into disjoint value sets `valueSet n d T`. -/
theorem valueBetweenSet_eq_biUnion_valueSet {n d : ℕ} (hd : 1 ≤ d) (E J : Finset ℕ) :
    valueBetweenSet n d E J =
      (J.powerset.filter fun T ↦ E ⊆ T ∧ 1 ≤ T.card ∧ T.card ≤ d).biUnion (valueSet n d) := by
  ext x
  simp only [mem_valueBetweenSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    mem_valueSet]
  exact ⟨fun ⟨hxg, hEx, hxJ⟩ ↦ ⟨coordValues x,
      ⟨hxJ, hEx, one_le_card_coordValues hd x, card_coordValues_le x⟩, hxg, rfl⟩,
    fun ⟨_, ⟨hTJ, hET, _, _⟩, hxg, hTx⟩ ↦ ⟨hxg, hTx ▸ hET, hTx ▸ hTJ⟩⟩

/-- Indicator expansion of `valueBetweenSet n d E J` (`1 ≤ d`) over `valueSet`. -/
theorem setIndicator_valueBetweenSet_eq_sum (R : Type*) [AddCommMonoid R] [One R]
    {n d : ℕ} (hd : 1 ≤ d) (E J : Finset ℕ) :
    setIndicator R (valueBetweenSet n d E J) =
      ∑ T ∈ J.powerset.filter (fun T ↦ E ⊆ T ∧ 1 ≤ T.card ∧ T.card ≤ d),
        setIndicator R (valueSet n d T) := by
  rw [valueBetweenSet_eq_biUnion_valueSet hd E J, setIndicator_biUnion]
  exact fun _ _ _ _ hne ↦ pairwiseDisjoint_valueSet n d hne

/-- Isolating `T'' = E` from `setIndicator R (valueBetweenSet n d E J)` when `E ⊆ J` and
`1 ≤ E.card ≤ d`. -/
theorem setIndicator_valueSet_eq_valueBetweenSet_sub_sum_le (R : Type*) [AddCommGroup R] [One R]
    {n d : ℕ} {E J : Finset ℕ} (hEJ : E ⊆ J) (hE1 : 1 ≤ E.card) (hEd : E.card ≤ d) :
    setIndicator R (valueSet n d E) =
      setIndicator R (valueBetweenSet n d E J) -
        ∑ T'' ∈ J.powerset.filter (fun T'' ↦ E ⊆ T'' ∧ T'' ≠ E ∧ 1 ≤ T''.card ∧ T''.card ≤ d),
          setIndicator R (valueSet n d T'') := by
  let S_all := J.powerset.filter fun T ↦ E ⊆ T ∧ 1 ≤ T.card ∧ T.card ≤ d
  let S_rest := J.powerset.filter fun T'' ↦ E ⊆ T'' ∧ T'' ≠ E ∧ 1 ≤ T''.card ∧ T''.card ≤ d
  have hE_mem : E ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEJ, le_rfl, hE1, hEd⟩
  have herase : S_all.erase E = S_rest := by
    ext T''; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset, S_all, S_rest]
    tauto
  rw [setIndicator_valueBetweenSet_eq_sum R (hE1.trans hEd) E J,
    ← Finset.add_sum_erase S_all _ hE_mem, herase, add_sub_cancel_right]

/-- When `E ⊆ J`, `1 ≤ E.card`, and `J.card ≤ d`,
$\mathbb{1}_{V(E)} = \mathbb{1}_{V(E, J)} - \sum_{E \subseteq T'' \subseteq J,\, T'' \ne E}
\mathbb{1}_{V(T'')}$. -/
theorem setIndicator_valueSet_eq_setIndicator_valueBetweenSet_sub_sum (R : Type*) [AddCommGroup R]
    [One R] {n d : ℕ} {E J : Finset ℕ} (hEJ : E ⊆ J) (hE1 : 1 ≤ E.card) (hJd : J.card ≤ d) :
    setIndicator R (valueSet n d E) =
      setIndicator R (valueBetweenSet n d E J) -
        ∑ T'' ∈ J.powerset.filter (fun T'' ↦ E ⊆ T'' ∧ T'' ≠ E),
          setIndicator R (valueSet n d T'') := by
  rw [setIndicator_valueSet_eq_valueBetweenSet_sub_sum_le R hEJ hE1
    ((Finset.card_le_card hEJ).trans hJd)]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T''; simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨hTJ, hET, hne, _, _⟩ ↦ ⟨hTJ, hET, hne⟩, fun ⟨hTJ, hET, hne⟩ ↦
    ⟨hTJ, hET, hne, hE1.trans (Finset.card_le_card hET), (Finset.card_le_card hTJ).trans hJd⟩⟩

/-! ### 2. Toggle-Boundary Bijection, Pascal Identity, and Cardinality Equality -/

/-- Toggle-boundary set in `{0, ..., n}` of `S : Finset ℕ`, consisting of all `x ∈ {0, ..., n}`
where membership flips between `x` and `x + 1`. -/
def toggleSet (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter fun x ↦ ¬ ((x ∈ S) ↔ (x + 1 ∈ S))
/-- Definitional expansion of `toggleSet`. -/
theorem toggleSet_def (n : ℕ) (S : Finset ℕ) :
    toggleSet n S = (Finset.Icc 0 n).filter fun x ↦ ¬ ((x ∈ S) ↔ (x + 1 ∈ S)) := by rfl
/-- Membership characterization for `toggleSet n S`. -/
@[simp, grind =] theorem mem_toggleSet {n x : ℕ} {S : Finset ℕ} :
    x ∈ toggleSet n S ↔ x ≤ n ∧ ¬ ((x ∈ S) ↔ (x + 1 ∈ S)) := by simp [toggleSet_def]
/-- Every `toggleSet n S` is a subset of `Finset.Icc 0 n`. -/
theorem toggleSet_subset_Icc (n : ℕ) (S : Finset ℕ) : toggleSet n S ⊆ Finset.Icc 0 n := by
  rw [toggleSet_def]; exact Finset.filter_subset _ _

/-- Inverse reconstruction of `S ⊆ intervalOne n` from its toggle-boundary set `B`, consisting of
all `y ∈ intervalOne n` preceded by an odd number of elements of `B`. -/
def fromToggleSet (n : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (intervalOne n).filter fun y ↦ Odd (B.filter (· < y)).card
/-- Definitional expansion of `fromToggleSet`. -/
theorem fromToggleSet_def (n : ℕ) (B : Finset ℕ) :
    fromToggleSet n B = (intervalOne n).filter fun y ↦ Odd (B.filter (· < y)).card := by rfl
/-- Membership characterization for `fromToggleSet n B`. -/
@[simp, grind =] theorem mem_fromToggleSet {n y : ℕ} {B : Finset ℕ} :
    y ∈ fromToggleSet n B ↔ y ∈ intervalOne n ∧ Odd (B.filter (· < y)).card := by
  rw [fromToggleSet_def, Finset.mem_filter]
/-- Every `fromToggleSet n B` is contained in `intervalOne n`. -/
theorem fromToggleSet_subset_intervalOne (n : ℕ) (B : Finset ℕ) :
    fromToggleSet n B ⊆ intervalOne n := by rw [fromToggleSet_def]; exact Finset.filter_subset _ _

/-- For `S ⊆ intervalOne n`, `(toggleSet n S).card = 2 * S.consecutiveIntervalCount`. -/
theorem card_toggleSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ intervalOne n) :
    (toggleSet n S).card = 2 * S.consecutiveIntervalCount := by
  let L_tog : Finset ℕ := (Finset.Icc 0 n).filter fun x ↦ x ∉ S ∧ x + 1 ∈ S
  let R_tog : Finset ℕ := (Finset.Icc 0 n).filter fun x ↦ x ∈ S ∧ x + 1 ∉ S
  have hunion : toggleSet n S = L_tog ∪ R_tog := by
    ext x; simp only [mem_toggleSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, zero_le,
      true_and, L_tog, R_tog]
    by_cases hx : x ∈ S <;> by_cases hx1 : x + 1 ∈ S <;> simp [hx, hx1]
  have hdisj : Disjoint L_tog R_tog := Finset.disjoint_left.mpr fun _ hxL hxR ↦
    (Finset.mem_filter.mp hxL).2.1 (Finset.mem_filter.mp hxR).2.1
  have hL_card : L_tog.card = S.consecutiveIntervalCount := by
    rw [Finset.consecutiveIntervalCount_eq_card_leftEndpoints]
    refine Finset.card_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2.2,
        Or.inr (by simpa using (Finset.mem_filter.mp hx).2.1)⟩)
      (fun _ _ _ _ h ↦ by omega) fun y hy ↦ ?_
    obtain ⟨hyS, hy_left⟩ := Finset.mem_filter.mp hy
    have hy_mem := mem_intervalOne.mp (hS hyS)
    rcases hy_left with rfl | hpred
    · omega
    · refine ⟨y - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
        hpred, ?_⟩, by omega⟩
      have hy_eq : y - 1 + 1 = y := by omega
      rwa [hy_eq]
  have hR_eq : R_tog = S.filter fun x ↦ x + 1 ∉ S := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, R_tog]
    exact ⟨fun ⟨_, hxS, hx1⟩ ↦ ⟨hxS, hx1⟩, fun ⟨hxS, hx1⟩ ↦ ⟨(mem_intervalOne.mp (hS hxS)).2,
      hxS, hx1⟩⟩
  have hR_card : R_tog.card = S.consecutiveIntervalCount := by
    have h1 := Finset.card_eq_consecutiveIntervalCount_add_adjacentPairs S
    have h2 := Finset.card_filter_add_card_filter_not (fun x ↦ x + 1 ∈ S) (s := S)
    rw [hR_eq]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hL_card, hR_card, Nat.two_mul]

private lemma filter_lt_succ_eq {B : Finset ℕ} {x : ℕ} :
    B.filter (· < x + 1) = if x ∈ B then insert x (B.filter (· < x)) else B.filter (· < x) := by
  ext z; by_cases hxB : x ∈ B
  · simp only [hxB, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨hzB, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨hzB, h⟩
    · rcases h with rfl | ⟨hzB, hlt⟩ <;> exact ⟨‹_›, by omega⟩
  · simp only [hxB, ↓reduceIte, Finset.mem_filter]
    exact ⟨fun ⟨hzB, hlt⟩ ↦ ⟨hzB, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
        (fun hzx ↦ hxB (hzx ▸ hzB))⟩, fun ⟨hzB, hlt⟩ ↦ ⟨hzB, by omega⟩⟩

private lemma not_odd_filter_lt_iff_odd_filter_lt_succ {B : Finset ℕ} {x : ℕ} :
    ¬ (Odd (B.filter (· < x)).card ↔ Odd (B.filter (· < x + 1)).card) ↔ x ∈ B := by
  rw [filter_lt_succ_eq]; by_cases hxB : x ∈ B
  · have hx_not : x ∉ B.filter (· < x) := fun h ↦ (lt_irrefl x) (Finset.mem_filter.mp h).2
    simp only [hxB, ↓reduceIte, Finset.card_insert_of_notMem hx_not, Nat.odd_add_one, iff_true]
    tauto
  · simp [hxB]

/-- Left-inverse property: every `S ⊆ intervalOne n` is recovered from `toggleSet n S`. -/
theorem fromToggleSet_toggleSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ intervalOne n) :
    fromToggleSet n (toggleSet n S) = S := by
  have hparity : ∀ y : ℕ, y ≤ n + 1 →
      (y ∈ S ↔ Odd ((toggleSet n S).filter (· < y)).card) := by
    intro y; induction y with
    | zero =>
      intro _
      have h0S : 0 ∉ S := fun h0 ↦ by have := mem_intervalOne.mp (hS h0); omega
      simp [h0S]
    | succ y ih =>
      intro hy1; have hy : y ≤ n := by omega
      have hih := ih (by omega)
      have hflip : ¬ (Odd ((toggleSet n S).filter (· < y)).card ↔
          Odd ((toggleSet n S).filter (· < y + 1)).card) ↔ ¬ ((y ∈ S) ↔ (y + 1 ∈ S)) := by
        rw [not_odd_filter_lt_iff_odd_filter_lt_succ, mem_toggleSet, and_iff_right hy]
      tauto
  ext y; by_cases hy : y ∈ intervalOne n
  · rw [mem_fromToggleSet, and_iff_right hy, ← hparity y (by have := mem_intervalOne.mp hy; omega)]
  · simp only [mem_fromToggleSet, hy, false_and, false_iff]; exact fun hyS ↦ hy (hS hyS)

/-- Right-inverse property: every subset `B ⊆ Finset.Icc 0 n` of even cardinality is the
toggle-boundary set of `fromToggleSet n B`. -/
theorem toggleSet_fromToggleSet {n : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 0 n)
    (heven : Even B.card) :
    toggleSet n (fromToggleSet n B) = B := by
  have hmem_le : ∀ y : ℕ, y ≤ n + 1 →
      (y ∈ fromToggleSet n B ↔ Odd (B.filter (· < y)).card) := by
    intro y hy; by_cases hy0 : y = 0
    · subst hy0; simp
    · by_cases hyn : y ≤ n
      · rw [mem_fromToggleSet, and_iff_right (mem_intervalOne.mpr ⟨by omega, hyn⟩)]
      · have hy_eq : y = n + 1 := by omega
        subst hy_eq
        have hn1_not : n + 1 ∉ fromToggleSet n B := fun h ↦ by
          have := mem_intervalOne.mp (mem_fromToggleSet.mp h).1; omega
        have hfilt_all : B.filter (· < n + 1) = B := Finset.filter_eq_self.mpr fun b hb ↦ by
          have := Finset.mem_Icc.mp (hB hb); omega
        rw [hfilt_all]
        exact ⟨fun h ↦ absurd h hn1_not, fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr heven)⟩
  ext x; by_cases hx : x ≤ n
  · rw [mem_toggleSet, and_iff_right hx, hmem_le x (by omega), hmem_le (x + 1) (by omega),
      not_odd_filter_lt_iff_odd_filter_lt_succ]
  · have hxB : x ∉ B := fun h ↦ hx (Finset.mem_Icc.mp (hB h)).2
    simp [hx, hxB]

/-- There are $\binom{n + 1}{2 m}$ subsets $S \subseteq [n]$ with
`S.consecutiveIntervalCount = m`. -/
theorem card_powerset_consecutiveIntervalCount_eq (n m : ℕ) :
    ((intervalOne n).powerset.filter fun S ↦ S.consecutiveIntervalCount = m).card =
      (n + 1).choose (2 * m) := by
  have hcard_Icc : ((Finset.Icc 0 n).powersetCard (2 * m)).card = (n + 1).choose (2 * m) := by
    rw [Finset.card_powersetCard, Nat.card_Icc, Nat.sub_zero]
  rw [← hcard_Icc]; refine Finset.card_bij (fun S _ ↦ toggleSet n S) ?_ ?_ ?_
  · intro S hS; obtain ⟨hS_sub, hm⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hS_sub
    exact Finset.mem_powersetCard.mpr ⟨toggleSet_subset_Icc n S, by rw [card_toggleSet hS_sub, hm]⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [← fromToggleSet_toggleSet (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1),
      ← fromToggleSet_toggleSet (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1), heq]
  · intro B hB; obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
    let S := fromToggleSet n B
    have hS_sub : S ⊆ intervalOne n := fromToggleSet_subset_intervalOne n B
    have htog : toggleSet n S = B := toggleSet_fromToggleSet hB_sub ⟨m, by omega⟩
    have hm : S.consecutiveIntervalCount = m := by
      have hc := card_toggleSet hS_sub; rw [htog, hB_card] at hc; omega
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hm⟩, htog⟩

/-- `(intervalUnionFamily n k).card = ∑ m ∈ Finset.Icc 1 k, (n + 1).choose (2 * m)`. -/
theorem card_intervalUnionFamily_eq_sum_choose_succ (n k : ℕ) :
    (intervalUnionFamily n k).card = ∑ m ∈ Finset.Icc 1 k, (n + 1).choose (2 * m) := by
  have hpart : intervalUnionFamily n k =
      (Finset.Icc 1 k).biUnion fun m ↦
        (intervalOne n).powerset.filter fun S ↦ S.consecutiveIntervalCount = m := by
    ext S; simp only [mem_intervalUnionFamily_iff_consecutiveIntervalCount, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨hS, hne, hle⟩ ↦ ⟨S.consecutiveIntervalCount,
        ⟨Finset.one_le_consecutiveIntervalCount hne, hle⟩, hS, rfl⟩, ?_⟩
    rintro ⟨m, ⟨h1, hle⟩, hS, hm⟩
    refine ⟨hS, Finset.nonempty_iff_ne_empty.mpr ?_, hm ▸ hle⟩
    rintro rfl; rw [Finset.consecutiveIntervalCount_empty] at hm; omega
  have hdj : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun m ↦ (intervalOne n).powerset.filter fun S ↦ S.consecutiveIntervalCount = m :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart, Finset.card_biUnion hdj]
  exact Finset.sum_congr rfl fun m _ ↦ card_powerset_consecutiveIntervalCount_eq n m

private lemma sum_Icc_choose_succ_two_mul (n k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (n + 1).choose (2 * m) = ∑ j ∈ Finset.Icc 1 (2 * k), n.choose j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hL : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hR : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hpascal : (n + 1).choose (2 * (k + 1)) =
        n.choose (2 * k + 1) + n.choose (2 * k + 2) := Nat.choose_succ_succ n (2 * k + 1)
    rw [hL, Finset.sum_insert (by simp), ih, hR, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), hpascal]; omega

/-- By Pascal's identity,
`(intervalUnionFamily n k).card = ∑ j ∈ Finset.Icc 1 (2 * k), n.choose j`. -/
theorem card_intervalUnionFamily (n k : ℕ) :
    (intervalUnionFamily n k).card = ∑ j ∈ Finset.Icc 1 (2 * k), n.choose j := by
  rw [card_intervalUnionFamily_eq_sum_choose_succ, sum_Icc_choose_succ_two_mul]

/-- When `2 * k = d`, `intervalUnionFamily n k` and `coordSetFamily n d` have equal size. -/
theorem card_intervalUnionFamily_eq_card_coordSetFamily {k d n : ℕ} (hkd : 2 * k = d) :
    (intervalUnionFamily n k).card = (coordSetFamily n d).card := by
  rw [card_intervalUnionFamily, card_coordSetFamily, hkd]

/-- For `1 ≤ d` and `(1 : R) ≠ 0`, `S ↦ setIndicator R (setPow S d)` is injective on `Finset ℕ`. -/
theorem setIndicator_setPow_injective (R : Type*) [Zero R] [One R] [NeZero (1 : R)] {d : ℕ}
    (hd : 1 ≤ d) :
    Function.Injective fun S : Finset ℕ ↦ setIndicator R (setPow S d) :=
  (setIndicator_injective R).comp (setPow_injective hd)

/-- Equality between the cardinality of the set-power indicator family
$\{\mathbb{1}_{S^d} : S \in \mathcal{I}_k\}$ and the cardinality of the value-set indicator family
$\{\mathbb{1}_{V(T)} : 1 \le |T| \le d\}$ whenever `2 * k = d` (`Finset.image` form). -/
theorem card_setIndicator_setPow_eq_card_setIndicator_valueSet (R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] {k d n : ℕ} [DecidableEq ((Fin d → ℕ) → R)] (hkd : 2 * k = d) :
    ((intervalUnionFamily n k).image fun S ↦ setIndicator R (setPow S d)).card =
      ((coordSetFamily n d).image fun T ↦ setIndicator R (valueSet n d T)).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · subst hkd
    have hempty_coord : coordSetFamily n 0 = ∅ := by
      ext T; simp only [mem_coordSetFamily, Finset.notMem_empty, iff_false, not_and]; omega
    rw [intervalUnionFamily_zero, hempty_coord]; simp
  · have hd : 1 ≤ d := by omega
    rw [Finset.card_image_of_injective _ (setIndicator_setPow_injective R hd),
      Finset.card_image_of_injOn (injOn_setIndicator_valueSet_coordSetFamily R hd),
      card_intervalUnionFamily_eq_card_coordSetFamily hkd]

/-- Decidability-free `Set.ncard` form of the indicator-set cardinality equality when
`2 * k = d`. -/
theorem ncard_setIndicator_setPow_eq_ncard_setIndicator_valueSet (R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] {k d n : ℕ} (hkd : 2 * k = d) :
    ((fun S ↦ setIndicator R (setPow S d)) '' (intervalUnionFamily n k : Set (Finset ℕ))).ncard =
      ((fun T ↦ setIndicator R (valueSet n d T)) ''
        (coordSetFamily n d : Set (Finset ℕ))).ncard := by
  classical
  simpa only [← Finset.coe_image, Set.ncard_coe_finset] using
    card_setIndicator_setPow_eq_card_setIndicator_valueSet R hkd

/-- Specialization over `ZMod 2`: when `2 * k = d`, the `ZMod 2` indicator sets
$\{\mathbb{1}_{S^d} : S \in \mathcal{I}_k\}$ and $\{\mathbb{1}_{V(T)} : 1 \le |T| \le d\}$ have
equal cardinality. -/
theorem ncard_setIndicator_setPow_eq_ncard_setIndicator_valueSet_zmod_two {k d n : ℕ}
    (hkd : 2 * k = d) :
    ((fun S ↦ setIndicator (ZMod 2) (setPow S d)) ''
        (intervalUnionFamily n k : Set (Finset ℕ))).ncard =
      ((fun T ↦ setIndicator (ZMod 2) (valueSet n d T)) ''
        (coordSetFamily n d : Set (Finset ℕ))).ncard :=
  ncard_setIndicator_setPow_eq_ncard_setIndicator_valueSet (ZMod 2) hkd

/-! ### 3. Endpoint-Perturbation Cube $\{0, 1\}^L$ and Alternating Value-Set Identity -/

/-- Subcube $\{0, 1\}^L \subseteq \{0, 1\}^d$ of vectors `ω : Fin d → ℕ` taking values in `{0, 1}`
on `L` and `0` outside `L`. -/
def omegaCube {d : ℕ} (L : Finset (Fin d)) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d ↦ if i ∈ L then ({0, 1} : Finset ℕ) else ({0} : Finset ℕ)
/-- Definitional expansion of `omegaCube`. -/
theorem omegaCube_def {d : ℕ} (L : Finset (Fin d)) :
    omegaCube L = Fintype.piFinset fun i : Fin d ↦
      if i ∈ L then ({0, 1} : Finset ℕ) else ({0} : Finset ℕ) := by rfl
/-- Membership characterization for `omegaCube L`. -/
@[simp, grind =] theorem mem_omegaCube {d : ℕ} {L : Finset (Fin d)} {ω : Fin d → ℕ} :
    ω ∈ omegaCube L ↔
      (∀ i : Fin d, ω i = 0 ∨ ω i = 1) ∧ ∀ i : Fin d, i ∉ L → ω i = 0 := by
  rw [omegaCube_def, Fintype.mem_piFinset]; constructor
  · intro h; refine ⟨fun i ↦ ?_, fun i hi ↦ by simpa [hi] using h i⟩
    specialize h i
    by_cases hiL : i ∈ L <;>
      simp only [hiL, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at h
    · exact h
    · exact Or.inl h
  · rintro ⟨h01, hout⟩ i
    by_cases hiL : i ∈ L
    · simp only [hiL, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact h01 i
    · simp only [hiL, ↓reduceIte, Finset.mem_singleton]; exact hout i hiL
/-- Monotonicity of `omegaCube` with respect to `L`. -/
theorem omegaCube_mono {d : ℕ} {L₁ L₂ : Finset (Fin d)} (hL : L₁ ⊆ L₂) :
    omegaCube L₁ ⊆ omegaCube L₂ := fun _ hω ↦
  mem_omegaCube.mpr ⟨(mem_omegaCube.mp hω).1,
    fun i hi ↦ (mem_omegaCube.mp hω).2 i (fun h ↦ hi (hL h))⟩

/-- Hamming weight $|\omega| = |\{i \in \mathrm{Fin}\,d \mid \omega_i = 1\}|$ of `ω : Fin d → ℕ`. -/
def omegaWeight {d : ℕ} (ω : Fin d → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ ω i = 1).card
/-- Definitional expansion of `omegaWeight`. -/
theorem omegaWeight_def {d : ℕ} (ω : Fin d → ℕ) :
    omegaWeight ω = (Finset.univ.filter fun i : Fin d ↦ ω i = 1).card := by rfl

/-- Alternating sum over `omegaCube M`: $\sum_{\omega \in \{0, 1\}^M} (-1)^{|\omega|}$ equals `1`
when `M = ∅` and `0` otherwise. -/
theorem sum_omegaCube_neg_one_pow (R : Type*) [CommRing R] {d : ℕ} (M : Finset (Fin d)) :
    ∑ ω ∈ omegaCube M, (-1 : R) ^ omegaWeight ω = if M = ∅ then 1 else 0 := by
  by_cases hM : M = ∅
  · subst hM
    have hcube0 : omegaCube (∅ : Finset (Fin d)) = {0} := by
      ext ω; simp only [mem_omegaCube, Finset.notMem_empty, not_false_eq_true, forall_const,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h0⟩ ↦ funext h0, fun h ↦ ⟨fun _ ↦ Or.inl (by simp [h]), fun _ ↦ by simp [h]⟩⟩
    have hw0 : omegaWeight (0 : Fin d → ℕ) = 0 := by simp [omegaWeight_def]
    simp [hcube0, hw0]
  · simp only [hM, ↓reduceIte]
    obtain ⟨j, hjM⟩ := Finset.nonempty_iff_ne_empty.mpr hM
    let M' : Finset (Fin d) := M.erase j
    let C₀ : Finset (Fin d → ℕ) := (omegaCube M).filter fun ω ↦ ω j = 0
    let C₁ : Finset (Fin d → ℕ) := (omegaCube M).filter fun ω ↦ ω j = 1
    have hunion : omegaCube M = C₀ ∪ C₁ := by
      ext ω; simp only [Finset.mem_union, Finset.mem_filter, C₀, C₁]
      exact ⟨fun hω ↦ ((mem_omegaCube.mp hω).1 j).imp (fun h0 ↦ ⟨hω, h0⟩) (fun h1 ↦ ⟨hω, h1⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint C₀ C₁ := Finset.disjoint_left.mpr fun ω h0 h1 ↦ by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hC₀_eq : C₀ = omegaCube M' := by
      ext ω; simp only [Finset.mem_filter, mem_omegaCube, Finset.mem_erase, not_and, C₀, M']
      refine ⟨fun ⟨⟨h01, hout⟩, hωj⟩ ↦ ⟨h01, fun i hij ↦ ?_⟩,
        fun ⟨h01, hout⟩ ↦ ⟨⟨h01, fun i hiM ↦ hout i (fun _ ↦ hiM)⟩,
          hout j (fun h ↦ absurd rfl h)⟩⟩
      by_cases hi : i = j
      · exact hi ▸ hωj
      · exact hout i (hij hi)
    have hbij : ∑ ω ∈ C₁, (-1 : R) ^ omegaWeight ω =
        ∑ ω ∈ omegaCube M', -((-1 : R) ^ omegaWeight ω) := by
      symm; refine Finset.sum_bij (fun ω _ ↦ Function.update ω j 1) ?_ ?_ ?_ ?_
      · intro ω hω; obtain ⟨h01, hout⟩ := mem_omegaCube.mp hω
        refine Finset.mem_filter.mpr ⟨mem_omegaCube.mpr ⟨fun i ↦ ?_, fun i hiM ↦ ?_⟩,
          Function.update_self j 1 ω⟩
        · by_cases hij : i = j
          · subst hij; simp
          · simpa [hij] using h01 i
        · have hij : i ≠ j := fun h ↦ hiM (h ▸ hjM)
          simpa [hij] using hout i (fun h ↦ hiM (Finset.erase_subset j M h))
      · intro ω₁ hω₁ ω₂ hω₂ heq; ext i
        by_cases hij : i = j
        · subst hij; rw [(mem_omegaCube.mp hω₁).2 i (Finset.notMem_erase i M),
            (mem_omegaCube.mp hω₂).2 i (Finset.notMem_erase i M)]
        · simpa [hij] using congr_fun heq i
      · intro ω' hω'; obtain ⟨hω'M, hω'j⟩ := Finset.mem_filter.mp hω'
        obtain ⟨h01, hout⟩ := mem_omegaCube.mp hω'M
        let ω := Function.update ω' j 0
        have hωM' : ω ∈ omegaCube M' := mem_omegaCube.mpr ⟨fun i ↦ by
            by_cases hij : i = j
            · subst hij; simp [ω]
            · simpa [ω, hij] using h01 i,
          fun i hiM' ↦ by
            by_cases hij : i = j
            · subst hij; simp [ω]
            · simpa [ω, hij] using hout i (fun h ↦ hiM' (Finset.mem_erase.mpr ⟨hij, h⟩))⟩
        refine ⟨ω, hωM', ?_⟩; ext i
        by_cases hij : i = j
        · subst hij; simp [ω, hω'j]
        · simp [ω, hij]
      · intro ω hω
        have hωj : ω j = 0 := (mem_omegaCube.mp hω).2 j (Finset.notMem_erase j M)
        have hfilt : (Finset.univ.filter fun i : Fin d ↦ Function.update ω j 1 i = 1) =
            insert j (Finset.univ.filter fun i : Fin d ↦ ω i = 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        have hj_not : j ∉ Finset.univ.filter (fun i : Fin d ↦ ω i = 1) := by simp [hωj]
        have hw : omegaWeight (Function.update ω j 1) = omegaWeight ω + 1 := by
          rw [omegaWeight_def, omegaWeight_def, hfilt, Finset.card_insert_of_notMem hj_not]
        rw [hw, pow_succ, mul_neg_one]
    rw [hunion, Finset.sum_union hdisj, hC₀_eq, hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Perturbed paired-interval union
$\bigcup_{t < \lfloor d / 2 \rfloor} [a_{2 t} + \omega_{2 t},\, a_{2 t + 1} - \omega_{2 t + 1}]$. -/
def pairedIntervalUnion {d : ℕ} (a ω : Fin d → ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin (d / 2))).biUnion fun t ↦
    Finset.Icc (a ⟨2 * t.1, by omega⟩ + ω ⟨2 * t.1, by omega⟩)
      (a ⟨2 * t.1 + 1, by omega⟩ - ω ⟨2 * t.1 + 1, by omega⟩)
/-- Definitional expansion of `pairedIntervalUnion`. -/
theorem pairedIntervalUnion_def {d : ℕ} (a ω : Fin d → ℕ) :
    pairedIntervalUnion a ω = (Finset.univ : Finset (Fin (d / 2))).biUnion fun t ↦
      Finset.Icc (a ⟨2 * t.1, by omega⟩ + ω ⟨2 * t.1, by omega⟩)
        (a ⟨2 * t.1 + 1, by omega⟩ - ω ⟨2 * t.1 + 1, by omega⟩) := by rfl

/-- Explicit `2 * k`-indexed form of the perturbed paired-interval union. -/
def pairedIntervalUnionFin {k : ℕ} (a ω : Fin (2 * k) → ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun t : Fin k ↦
    Finset.Icc (a ⟨2 * t.1, by omega⟩ + ω ⟨2 * t.1, by omega⟩)
      (a ⟨2 * t.1 + 1, by omega⟩ - ω ⟨2 * t.1 + 1, by omega⟩)
/-- Definitional expansion of `pairedIntervalUnionFin`. -/
theorem pairedIntervalUnionFin_def {k : ℕ} (a ω : Fin (2 * k) → ℕ) :
    pairedIntervalUnionFin a ω = Finset.univ.biUnion fun t : Fin k ↦
      Finset.Icc (a ⟨2 * t.1, by omega⟩ + ω ⟨2 * t.1, by omega⟩)
        (a ⟨2 * t.1 + 1, by omega⟩ - ω ⟨2 * t.1 + 1, by omega⟩) := by rfl
/-- `pairedIntervalUnionFin a ω` coincides with `pairedIntervalUnion a ω` at `d = 2 * k`. -/
theorem pairedIntervalUnionFin_eq {k : ℕ} (a ω : Fin (2 * k) → ℕ) :
    pairedIntervalUnionFin a ω = pairedIntervalUnion a ω := by
  ext m; simp only [pairedIntervalUnionFin_def, pairedIntervalUnion_def, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨⟨t.1, by omega⟩, ht⟩, fun ⟨t, ht⟩ ↦ ⟨⟨t.1, by omega⟩, ht⟩⟩

/-- When all endpoints `a i` lie in `intervalOne n`, `pairedIntervalUnion a ω ⊆ intervalOne n`. -/
theorem pairedIntervalUnion_subset_intervalOne {n d : ℕ} {a : Fin d → ℕ}
    (ha_mem : ∀ i : Fin d, a i ∈ intervalOne n) (ω : Fin d → ℕ) :
    pairedIntervalUnion a ω ⊆ intervalOne n := by
  intro m hm; rw [pairedIntervalUnion_def, Finset.mem_biUnion] at hm
  obtain ⟨t, _, hmt⟩ := hm; rw [Finset.mem_Icc] at hmt
  have h0 := mem_intervalOne.mp (ha_mem ⟨2 * t.1, by omega⟩)
  have h1 := mem_intervalOne.mp (ha_mem ⟨2 * t.1 + 1, by omega⟩)
  exact mem_intervalOne.mpr ⟨by omega, by omega⟩

/-- When `Even d` and `a : Fin d → ℕ` is monotone, every `a i` lies in `pairedIntervalUnion a 0`. -/
theorem mem_pairedIntervalUnion_zero_of_even {d : ℕ} (hd : Even d) {a : Fin d → ℕ}
    (ha : Monotone a) (i : Fin d) :
    a i ∈ pairedIntervalUnion a 0 := by
  rw [pairedIntervalUnion_def, Finset.mem_biUnion]; obtain ⟨k, hk⟩ := hd
  let t : Fin (d / 2) := ⟨i.1 / 2, by omega⟩
  refine ⟨t, Finset.mem_univ t, ?_⟩
  have hle : a ⟨2 * t.1, by omega⟩ ≤ a ⟨2 * t.1 + 1, by omega⟩ :=
    ha (Fin.mk_le_mk.mpr (by omega))
  simp only [Pi.zero_apply, add_zero, Nat.sub_zero, Finset.mem_Icc]
  rcases Nat.mod_two_eq_zero_or_one i.1 with hmod | hmod
  · have hi_eq : i = ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
    rw [hi_eq]; exact ⟨le_rfl, hle⟩
  · have hi_eq : i = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
    rw [hi_eq]; exact ⟨hle, le_rfl⟩

/-- For strictly increasing endpoints `a : Fin d → ℕ` and any perturbation `ω` valued in `{0, 1}`,
`pairedIntervalUnion a ω` removes from `pairedIntervalUnion a 0` precisely `{a i | ω i = 1}`. -/
theorem pairedIntervalUnion_eq_sdiff {d : ℕ} {a ω : Fin d → ℕ} (ha_mono : StrictMono a)
    (hω : ∀ i : Fin d, ω i = 0 ∨ ω i = 1) :
    pairedIntervalUnion a ω =
      pairedIntervalUnion a 0 \ ((Finset.univ.filter fun i : Fin d ↦ ω i = 1).image a) := by
  have hblock : ∀ (t : Fin (d / 2)) (m : ℕ),
      m ∈ Finset.Icc (a ⟨2 * t.1, by omega⟩ + ω ⟨2 * t.1, by omega⟩)
          (a ⟨2 * t.1 + 1, by omega⟩ - ω ⟨2 * t.1 + 1, by omega⟩) ↔
        m ∈ Finset.Icc (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) ∧
          (ω ⟨2 * t.1, by omega⟩ = 1 → m ≠ a ⟨2 * t.1, by omega⟩) ∧
          (ω ⟨2 * t.1 + 1, by omega⟩ = 1 → m ≠ a ⟨2 * t.1 + 1, by omega⟩) := by
    intro t m
    let i₀ : Fin d := ⟨2 * t.1, by omega⟩
    let i₁ : Fin d := ⟨2 * t.1 + 1, by omega⟩
    have hlt : a i₀ < a i₁ := ha_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (2 * t.1)))
    change m ∈ Finset.Icc (a i₀ + ω i₀) (a i₁ - ω i₁) ↔
      m ∈ Finset.Icc (a i₀) (a i₁) ∧ (ω i₀ = 1 → m ≠ a i₀) ∧ (ω i₁ = 1 → m ≠ a i₁)
    simp only [Finset.mem_Icc]
    rcases hω i₀ with h0 | h0 <;> rcases hω i₁ with h1 | h1 <;> rw [h0, h1] <;> omega
  have honly_pair : ∀ (t : Fin (d / 2)) (j : Fin d),
      a j ∈ Finset.Icc (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) →
      j = ⟨2 * t.1, by omega⟩ ∨ j = ⟨2 * t.1 + 1, by omega⟩ := by
    intro t j hj; rw [Finset.mem_Icc] at hj; by_contra hnot; push Not at hnot
    rcases lt_trichotomy j.1 (2 * t.1) with hlt | heq | hgt
    · have hlt_a : a j < a ⟨2 * t.1, by omega⟩ := ha_mono (Fin.mk_lt_mk.mpr hlt)
      omega
    · exact hnot.1 (Fin.ext heq)
    · have hne1 : j.1 ≠ 2 * t.1 + 1 := fun h ↦ hnot.2 (Fin.ext h)
      have hgt_a : a ⟨2 * t.1 + 1, by omega⟩ < a j := ha_mono (Fin.mk_lt_mk.mpr (by omega))
      omega
  ext m
  simp only [pairedIntervalUnion_def, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.mem_filter, Pi.zero_apply, add_zero, Nat.sub_zero]
  refine ⟨fun ⟨t, hmt⟩ ↦ ?_, fun ⟨⟨t, hm0⟩, hnot⟩ ↦ ?_⟩
  · obtain ⟨hm0, hnot0, hnot1⟩ := (hblock t m).mp hmt
    refine ⟨⟨t, hm0⟩, fun ⟨j, hωj, haj⟩ ↦ ?_⟩; subst haj
    rcases honly_pair t j hm0 with rfl | rfl <;> [exact hnot0 hωj rfl; exact hnot1 hωj rfl]
  · exact ⟨t, (hblock t m).mpr ⟨hm0, fun hω0 hm_eq ↦ hnot ⟨⟨2 * t.1, by omega⟩, hω0, hm_eq.symm⟩,
      fun hω1 hm_eq ↦ hnot ⟨⟨2 * t.1 + 1, by omega⟩, hω1, hm_eq.symm⟩⟩⟩

/-- Alternating cube decomposition for `valueBetweenSet`: for strictly increasing endpoints
`a : Fin d → ℕ` in `intervalOne n` and any index subset `L : Finset (Fin d)`,
$$\sum_{\omega \in \{0, 1\}^L} (-1)^{|\omega|}
  \mathbb{1}_{(\mathrm{pairedIntervalUnion}\,a\,\omega)^d}
= \mathbb{1}_{V(L.\mathrm{image}\,a,\, \mathrm{pairedIntervalUnion}\,a\,0)}$$
over any commutative ring `R`. -/
theorem sum_omegaCube_setIndicator_setPow_eq (R : Type*) [CommRing R] {n d : ℕ}
    {a : Fin d → ℕ} (ha_mono : StrictMono a) (ha_mem : ∀ i : Fin d, a i ∈ intervalOne n)
    (L : Finset (Fin d)) :
    ∑ ω ∈ omegaCube L,
        (-1 : R) ^ omegaWeight ω • setIndicator R (setPow (pairedIntervalUnion a ω) d) =
      setIndicator R (valueBetweenSet n d (L.image a) (pairedIntervalUnion a 0)) := by
  ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let J := pairedIntervalUnion a 0
  by_cases hxJ_grid : x ∈ grid n d ∧ coordValues x ⊆ J
  · obtain ⟨hx_grid, hxJ⟩ := hxJ_grid
    let Lx : Finset (Fin d) := L.filter fun i ↦ a i ∉ coordValues x
    have hmem_iff : ∀ ω ∈ omegaCube L,
        x ∈ setPow (pairedIntervalUnion a ω) d ↔ ω ∈ omegaCube Lx := by
      intro ω hω; obtain ⟨h01, hout⟩ := mem_omegaCube.mp hω
      rw [← coordValues_subset_iff_mem_setPow, pairedIntervalUnion_eq_sdiff ha_mono h01,
        Finset.subset_sdiff, and_iff_right hxJ, Finset.disjoint_right, mem_omegaCube,
        and_iff_right h01]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Lx]
      refine ⟨fun hdisj i hi_not ↦ ?_, fun hωLx _ ⟨i, hω1, hai_eq⟩ hai ↦ ?_⟩
      · by_cases hiL : i ∈ L
        · have hai : a i ∈ coordValues x := by by_contra hnot; exact hi_not ⟨hiL, hnot⟩
          exact (h01 i).resolve_right fun h1 ↦ hdisj ⟨i, h1, rfl⟩ hai
        · exact hout i hiL
      · subst hai_eq
        have hiLx : i ∈ L.filter (fun i ↦ a i ∉ coordValues x) := by
          by_contra hnot; have := hωLx i (by simpa [Finset.mem_filter] using hnot); omega
        exact (Finset.mem_filter.mp hiLx).2 hai
    have hsub : omegaCube Lx ⊆ omegaCube L := omegaCube_mono (Finset.filter_subset _ _)
    have hsum_eq : (∑ ω ∈ omegaCube L,
        (-1 : R) ^ omegaWeight ω * setIndicator R (setPow (pairedIntervalUnion a ω) d) x) =
        ∑ ω ∈ omegaCube Lx, (-1 : R) ^ omegaWeight ω := by
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun ω hωLx ↦ by
          rw [setIndicator_of_mem R ((hmem_iff ω (hsub hωLx)).mpr hωLx), mul_one]
      · intro ω hωL hω_not
        rw [setIndicator_of_notMem R (fun hx_in ↦ hω_not ((hmem_iff ω hωL).mp hx_in)), mul_zero]
    have hLx_empty_iff : Lx = ∅ ↔ x ∈ valueBetweenSet n d (L.image a) J := by
      rw [Finset.filter_eq_empty_iff, mem_valueBetweenSet, and_iff_right hx_grid,
        and_iff_left hxJ, Finset.image_subset_iff]; simp
    rw [hsum_eq, sum_omegaCube_neg_one_pow R Lx]
    split_ifs with hLx0
    · rw [setIndicator_of_mem R (hLx_empty_iff.mp hLx0)]
    · rw [setIndicator_of_notMem R (fun hxV ↦ hLx0 (hLx_empty_iff.mpr hxV))]
  · rw [setIndicator_of_notMem R
      (fun h ↦ hxJ_grid ⟨(mem_valueBetweenSet.mp h).1, (mem_valueBetweenSet.mp h).2.2⟩)]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have hx_not_pow : x ∉ setPow (pairedIntervalUnion a ω) d := fun hx_pow ↦ by
      have hsubJ : pairedIntervalUnion a ω ⊆ J := by
        rw [pairedIntervalUnion_eq_sdiff ha_mono (mem_omegaCube.mp hω).1]; exact Finset.sdiff_subset
      exact hxJ_grid ⟨setPow_subset_grid (pairedIntervalUnion_subset_intervalOne ha_mem ω) hx_pow,
        (coordValues_subset_iff_mem_setPow.mpr hx_pow).trans hsubJ⟩
    rw [setIndicator_of_notMem R hx_not_pow, mul_zero]

/-- Explicit `2 * k`-indexed version of the alternating cube decomposition for
`pairedIntervalUnionFin`. -/
theorem sum_omegaCube_setIndicator_setPow_fin_eq (R : Type*) [CommRing R] {n k : ℕ}
    {a : Fin (2 * k) → ℕ} (ha_mono : StrictMono a)
    (ha_mem : ∀ i : Fin (2 * k), a i ∈ intervalOne n) (L : Finset (Fin (2 * k))) :
    ∑ ω ∈ omegaCube L,
        (-1 : R) ^ omegaWeight ω •
          setIndicator R (setPow (pairedIntervalUnionFin a ω) (2 * k)) =
      setIndicator R (valueBetweenSet n (2 * k) (L.image a) (pairedIntervalUnionFin a 0)) := by
  simp only [pairedIntervalUnionFin_eq]
  exact sum_omegaCube_setIndicator_setPow_eq R ha_mono ha_mem L

/-- Every perturbed union `pairedIntervalUnion a ω` with `d = 2 * k` is a union of at most `k`
consecutive intervals. -/
theorem isUnionAtMostIntervals_pairedIntervalUnion {k d : ℕ} (hkd : d = 2 * k)
    (a ω : Fin d → ℕ) :
    IsUnionAtMostIntervals k (pairedIntervalUnion a ω) := by
  rw [pairedIntervalUnion_def]
  exact isUnionAtMostIntervals_biUnion_Icc (by omega : d / 2 ≤ k)
    (fun t ↦ a ⟨2 * t.1, by omega⟩ + ω ⟨2 * t.1, by omega⟩)
    (fun t ↦ a ⟨2 * t.1 + 1, by omega⟩ - ω ⟨2 * t.1 + 1, by omega⟩)

/-- For `1 ≤ k`, `d = 2 * k`, and strictly increasing endpoints `a : Fin d → ℕ` in
`intervalOne n`, `setIndicator R (valueBetweenSet n d (L.image a) (pairedIntervalUnion a 0))` lies
in the `R`-span of `{setIndicator R (setPow S d) | S ∈ intervalUnionFamily n k}`. -/
theorem setIndicator_valueBetweenSet_mem_span_intervalUnionFamily (R : Type*) [CommRing R]
    {k d n : ℕ} (hk : 1 ≤ k) (hkd : d = 2 * k) {a : Fin d → ℕ} (ha_mono : StrictMono a)
    (ha_mem : ∀ i : Fin d, a i ∈ intervalOne n) (L : Finset (Fin d)) :
    setIndicator R (valueBetweenSet n d (L.image a) (pairedIntervalUnion a 0)) ∈
      Submodule.span R
        (Set.range fun S : intervalUnionFamily n k ↦ setIndicator R (setPow S.1 d)) := by
  have hd : 1 ≤ d := by omega
  rw [← sum_omegaCube_setIndicator_setPow_eq R ha_mono ha_mem L]
  refine Submodule.sum_mem _ fun ω _ ↦ ?_
  let S := pairedIntervalUnion a ω
  by_cases hS_ne : S.Nonempty
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨S, mem_intervalUnionFamily.mpr ⟨pairedIntervalUnion_subset_intervalOne ha_mem ω, hS_ne,
        isUnionAtMostIntervals_pairedIntervalUnion hkd a ω⟩⟩, rfl⟩)
  · change (-1 : R) ^ omegaWeight ω • setIndicator R (setPow S d) ∈ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, setPow_empty_of_pos hd, setIndicator_empty,
      smul_zero]
    exact Submodule.zero_mem _

/-! ### 4. Decreasing-Size Induction: Spanning, Subspace Equality, and Linear Independence -/

/-- When `1 ≤ k` and `n ≥ d = 2 * k`, for every subset `T ⊆ intervalOne n` with
`1 ≤ T.card ≤ d`, `setIndicator R (valueSet n d T)` lies in the `R`-linear span of
`{setIndicator R (setPow S d) | S ∈ intervalUnionFamily n k}`. -/
theorem setIndicator_valueSet_mem_span_intervalUnionFamily (R : Type*) [CommRing R]
    {k d n : ℕ} (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) {T : Finset ℕ}
    (hT : T ⊆ intervalOne n) (hT1 : 1 ≤ T.card) (hTd : T.card ≤ d) :
    setIndicator R (valueSet n d T) ∈
      Submodule.span R
        (Set.range fun S : intervalUnionFamily n k ↦ setIndicator R (setPow S.1 d)) := by
  let W : Submodule R ((Fin d → ℕ) → R) :=
    Submodule.span R (Set.range fun S : intervalUnionFamily n k ↦ setIndicator R (setPow S.1 d))
  suffices hmain : ∀ m : ℕ, ∀ U : Finset ℕ, U ⊆ intervalOne n → 1 ≤ U.card → U.card ≤ d →
      d - U.card = m → setIndicator R (valueSet n d U) ∈ W from
    hmain (d - T.card) T hT hT1 hTd rfl
  intro m; refine Nat.strongRecOn m fun m ih U hU hU1 hUd hm ↦ ?_; subst hm
  have hdiff_le : d - U.card ≤ (intervalOne n \ U).card := by
    rw [Finset.card_sdiff_of_subset hU, card_intervalOne]; omega
  obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hdiff_le
  let U' : Finset ℕ := U ∪ C
  have hU'_sub : U' ⊆ intervalOne n := Finset.union_subset hU (hC_sub.trans Finset.sdiff_subset)
  have hdisj : Disjoint U C :=
    Finset.disjoint_left.mpr fun _ hxU hxC ↦ (Finset.mem_sdiff.mp (hC_sub hxC)).2 hxU
  have hU'_card : U'.card = d := by rw [Finset.card_union_of_disjoint hdisj, hC_card]; omega
  let a : Fin d → ℕ := U'.orderEmbOfFin hU'_card
  have ha_mono : StrictMono a := (U'.orderEmbOfFin hU'_card).strictMono
  have ha_mem : ∀ i : Fin d, a i ∈ intervalOne n :=
    fun i ↦ hU'_sub (Finset.orderEmbOfFin_mem U' hU'_card i)
  let L : Finset (Fin d) := Finset.univ.filter fun i ↦ a i ∈ U
  have hL_img : L.image a = U := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, L]
    refine ⟨fun ⟨_, hiU, hax⟩ ↦ hax ▸ hiU, fun hxU ↦ ?_⟩
    have hx_img : x ∈ Finset.image a Finset.univ := by
      simpa only [a, Finset.image_orderEmbOfFin_univ U' hU'_card] using
        Finset.subset_union_left hxU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_img
    exact ⟨i, hxU, rfl⟩
  let J : Finset ℕ := pairedIntervalUnion a 0
  have hU'J : U' ⊆ J := fun x hxU' ↦ by
    have hx_img : x ∈ Finset.image a Finset.univ := by
      rwa [Finset.image_orderEmbOfFin_univ U' hU'_card]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_img
    exact mem_pairedIntervalUnion_zero_of_even ⟨k, by omega⟩ ha_mono.monotone i
  have hV_mem : setIndicator R (valueBetweenSet n d U J) ∈ W := by
    rw [← hL_img]
    exact setIndicator_valueBetweenSet_mem_span_intervalUnionFamily R hk hkd ha_mono ha_mem L
  rw [setIndicator_valueSet_eq_valueBetweenSet_sub_sum_le R
    (Finset.subset_union_left.trans hU'J) hU1 hUd]
  refine Submodule.sub_mem W hV_mem (Submodule.sum_mem W fun T'' hT'' ↦ ?_)
  obtain ⟨hT''J, hUT'', hne, hT''1, hT''d⟩ := Finset.mem_filter.mp hT''
  have hlt_card : U.card < T''.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUT'', hne.symm⟩)
  exact ih (d - T''.card) (by omega) T''
    ((Finset.mem_powerset.mp hT''J).trans (pairedIntervalUnion_subset_intervalOne ha_mem 0))
    hT''1 hT''d rfl

/-- Specialization over `ZMod 2` of value-set indicator spanning for `1 ≤ k` and
`n ≥ d = 2 * k`. -/
theorem setIndicator_valueSet_mem_span_intervalUnionFamily_zmod_two
    {k d n : ℕ} (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) {T : Finset ℕ}
    (hT : T ⊆ intervalOne n) (hT1 : 1 ≤ T.card) (hTd : T.card ≤ d) :
    setIndicator (ZMod 2) (valueSet n d T) ∈
      Submodule.span (ZMod 2)
        (Set.range fun S : intervalUnionFamily n k ↦ setIndicator (ZMod 2) (setPow S.1 d)) :=
  setIndicator_valueSet_mem_span_intervalUnionFamily (ZMod 2) hk hnd hkd hT hT1 hTd

/-- Equality of linear spans $\langle \mathbb{1}_{S^d} : S \in \mathcal{I}_k \rangle =
\langle \mathbb{1}_{V(T)} : 1 \le |T| \le d \rangle$ over any commutative ring `R` whenever
`1 ≤ k` and `n ≥ d = 2 * k`. -/
theorem span_setIndicator_intervalUnionFamily_eq_span_valueSet (R : Type*) [CommRing R]
    {k d n : ℕ} (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    Submodule.span R
        (Set.range fun S : intervalUnionFamily n k ↦ setIndicator R (setPow S.1 d)) =
      Submodule.span R
        (Set.range fun T : coordSetFamily n d ↦ setIndicator R (valueSet n d T.1)) :=
  le_antisymm (span_setIndicator_intervalUnionFamily_le_span_valueSet R (by omega))
    (Submodule.span_le.mpr fun _ ⟨T, hT_eq⟩ ↦ by
      obtain ⟨hT, hT1, hTd⟩ := mem_coordSetFamily.mp T.2
      exact hT_eq ▸ setIndicator_valueSet_mem_span_intervalUnionFamily R hk hnd hkd hT hT1 hTd)

/-- Over any non-trivial commutative ring `R`, when `1 ≤ k` and `n ≥ d = 2 * k`, the indexed family
`S ↦ setIndicator R (setPow S.1 d)` (`S : intervalUnionFamily n k`) is linearly independent over
`R`. -/
theorem linearIndependent_setIndicator_intervalUnionFamily_ring (R : Type*) [CommRing R]
    [Nontrivial R] {k d n : ℕ} (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    LinearIndependent R
      (fun S : intervalUnionFamily n k ↦ setIndicator R (setPow S.1 d)) := by
  have hd : 1 ≤ d := by omega
  have hspan := span_setIndicator_intervalUnionFamily_eq_span_valueSet R hk hnd hkd
  have hli_val := linearIndependent_setIndicator_valueSet R (n := n) hd
  have hcard : Fintype.card (intervalUnionFamily n k) = Fintype.card (coordSetFamily n d) := by
    simp only [Fintype.card_coe]
    exact card_intervalUnionFamily_eq_card_coordSetFamily hkd.symm
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, ← Set.finrank,
    ← linearIndependent_iff_card_eq_finrank_span.mp hli_val, hcard]

/-- Over any field `K`, when `1 ≤ k` and `n ≥ d = 2 * k`, the indexed family
`S ↦ setIndicator K (setPow S.1 d)` (`S : intervalUnionFamily n k`) is linearly independent over
`K`. -/
theorem linearIndependent_setIndicator_intervalUnionFamily_field (K : Type*) [Field K]
    {k d n : ℕ} (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    LinearIndependent K
      (fun S : intervalUnionFamily n k ↦ setIndicator K (setPow S.1 d)) :=
  linearIndependent_setIndicator_intervalUnionFamily_ring K hk hnd hkd

/-- Linear independence over `ZMod 2` ($\mathbb{F}_2$) of the indexed family
`S ↦ setIndicator (ZMod 2) (setPow S.1 d)` for `S : intervalUnionFamily n k` when `1 ≤ k` and
`n ≥ d = 2 * k`. -/
theorem linearIndependent_setIndicator_intervalUnionFamily {k d n : ℕ}
    (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    LinearIndependent (ZMod 2)
      (fun S : intervalUnionFamily n k ↦ setIndicator (ZMod 2) (setPow S.1 d)) :=
  linearIndependent_setIndicator_intervalUnionFamily_ring (ZMod 2) hk hnd hkd

/-- Set-indexed $\mathbb{F}_2$-linear independence of the set of indicator functions
$\{\mathbb{1}_{S^d} : S \in \mathcal{I}_k\}$ when `1 ≤ k` and `n ≥ d = 2 * k`. -/
theorem linearIndepOn_setIndicator_intervalUnionFamily {k d n : ℕ}
    (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    LinearIndepOn (ZMod 2) id
      ((fun S ↦ setIndicator (ZMod 2) (setPow S d)) ''
        (intervalUnionFamily n k : Set (Finset ℕ))) := by
  classical
  have hd : 1 ≤ d := by omega
  have hli := linearIndependent_setIndicator_intervalUnionFamily hk hnd hkd
  let f : Finset ℕ → (Fin d → ℕ) → ZMod 2 := fun S ↦ setIndicator (ZMod 2) (setPow S d)
  let Img : Set ((Fin d → ℕ) → ZMod 2) := f '' (intervalUnionFamily n k : Set (Finset ℕ))
  have hinj : Function.Injective f := setIndicator_setPow_injective (ZMod 2) hd
  let e : intervalUnionFamily n k ≃ Img := Equiv.ofBijective
    (fun S ↦ ⟨f S.1, ⟨S.1, S.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
     fun y ↦ let ⟨S, hS, hfy⟩ := y.2; ⟨⟨S, hS⟩, Subtype.ext hfy⟩⟩
  change LinearIndependent (ZMod 2) (fun y : Img ↦ y.1)
  have hcomp : (fun y : Img ↦ y.1) = (fun S : intervalUnionFamily n k ↦ f S.1) ∘ e.symm := by
    ext y x
    exact (congr_fun (congrArg Subtype.val (e.apply_symm_apply y)) x).symm
  rw [hcomp]; exact hli.comp e.symm e.symm.injective

/-! ### 5. Bipartiteness, Set-Power-Free Codes, and Threshold Sharpness -/

/-- Family $\{S^d : S \in \mathcal{I}_k\} \subseteq \mathcal{P}([n]^d)$ of `d`-th powers of
non-empty subsets of `[n]` expressible as unions of at most `k` intervals. -/
def intervalUnionPowFamily (n d k : ℕ) : Finset (Finset (Fin d → ℕ)) :=
  (intervalUnionFamily n k).image fun S ↦ setPow S d
/-- Definitional expansion of `intervalUnionPowFamily`. -/
theorem intervalUnionPowFamily_def (n d k : ℕ) :
    intervalUnionPowFamily n d k = (intervalUnionFamily n k).image fun S ↦ setPow S d := by rfl
/-- Membership characterization for `intervalUnionPowFamily n d k`. -/
@[simp, grind =] theorem mem_intervalUnionPowFamily {n d k : ℕ} {F : Finset (Fin d → ℕ)} :
    F ∈ intervalUnionPowFamily n d k ↔
      ∃ S ∈ intervalUnionFamily n k, setPow S d = F := by
  rw [intervalUnionPowFamily_def, Finset.mem_image]

/-- When `1 ≤ k` and `n ≥ d = 2 * k`, the indicator family over `intervalUnionPowFamily n d k` is
linearly independent over `ZMod 2`. -/
theorem linearIndependent_setIndicator_intervalUnionPowFamily {k d n : ℕ}
    (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    LinearIndependent (ZMod 2)
      (fun F : intervalUnionPowFamily n d k ↦ setIndicator (ZMod 2) F.1) := by
  have hd : 1 ≤ d := by omega
  have hli := linearIndependent_setIndicator_intervalUnionFamily hk hnd hkd
  let e : intervalUnionFamily n k ≃ intervalUnionPowFamily n d k := Equiv.ofBijective
    (fun S ↦ ⟨setPow S.1 d, mem_intervalUnionPowFamily.mpr ⟨S.1, S.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (setPow_injective hd (congrArg Subtype.val h)), fun F ↦ by
      obtain ⟨S, hS, hSF⟩ := mem_intervalUnionPowFamily.mp F.2
      exact ⟨⟨S, hS⟩, Subtype.ext hSF⟩⟩
  have hcomp : (fun F : intervalUnionPowFamily n d k ↦ setIndicator (ZMod 2) F.1) =
      (fun S : intervalUnionFamily n k ↦ setIndicator (ZMod 2) (setPow S.1 d)) ∘ e.symm := by
    ext F x
    have hval : setPow (e.symm F).1 d = F.1 := congrArg Subtype.val (e.apply_symm_apply F)
    simp only [Function.comp_apply, hval]
  rw [hcomp]; exact hli.comp e.symm e.symm.injective

/-- When `1 ≤ k` and `n ≥ d = 2 * k`, the symmetric-difference graph on `(grid n d).powerset`
with edge differences in `intervalUnionPowFamily n d k` is bipartite. -/
theorem isBipartite_symmDiffGraph_intervalUnionPowFamily {k d n : ℕ}
    (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    (symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)).IsBipartite :=
  isBipartite_symmDiffGraph_of_linearIndependent (grid n d)
    (linearIndependent_setIndicator_intervalUnionPowFamily hk hnd hkd)

/-- Even-dimension code existence: when `1 ≤ k` and `n ≥ d = 2 * k`, there exists
`𝒜 ⊆ gridPowerset n d` with `2 * 𝒜.card = (gridPowerset n d).card` avoiding all symmetric
differences `setPow S d` (`S ∈ intervalUnionFamily n k`). -/
theorem exists_gridPowerset_eq_half_avoids_intervalUnion_even {k d n : ℕ}
    (hk : 1 ≤ k) (hnd : d ≤ n) (hkd : d = 2 * k) :
    ∃ 𝒜 : Finset (Finset (Fin d → ℕ)),
      𝒜 ⊆ gridPowerset n d ∧ 2 * 𝒜.card = (gridPowerset n d).card ∧
        ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S ∈ intervalUnionFamily n k, symmDiff A B ≠ setPow S d := by
  have hn : 1 ≤ n := by omega
  have hli := linearIndependent_setIndicator_intervalUnionPowFamily hk hnd hkd
  have hFU : ∃ F ∈ intervalUnionPowFamily n d k, F ⊆ grid n d :=
    ⟨setPow {1} d,
      mem_intervalUnionPowFamily.mpr ⟨{1}, singleton_mem_intervalUnionFamily hk le_rfl hn, rfl⟩,
      setPow_subset_grid (Finset.singleton_subset_iff.mpr (mem_intervalOne.mpr ⟨le_rfl, hn⟩))⟩
  obtain ⟨𝒜, hsub, hhalf, havoid⟩ :=
    exists_powerset_code_eq_half_of_linearIndependent (grid n d) hli hFU
  rw [← gridPowerset_def] at hsub hhalf
  exact ⟨𝒜, hsub, hhalf, fun A hA B hB S hS heq ↦
    havoid A hA B hB (heq ▸ mem_intervalUnionPowFamily.mpr ⟨S, hS, rfl⟩)⟩

/-- For all integers `2 ≤ d ≤ n`, there exists `𝒜 ⊆ gridPowerset n d` of size
`𝒜.card = (gridPowerset n d).card / 2` (equivalently `2 * 𝒜.card = (gridPowerset n d).card`) such
that no pair `(A, B) ∈ 𝒜 × 𝒜` satisfies `symmDiff A B = setPow S d` for any non-empty subset
`S ⊆ intervalOne n` expressible as a union of at most `d / 2` intervals. -/
theorem exists_gridPowerset_eq_half_avoids_intervalUnion {d n : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∃ 𝒜 : Finset (Finset (Fin d → ℕ)),
      𝒜 ⊆ gridPowerset n d ∧ 𝒜.card = (gridPowerset n d).card / 2 ∧
        2 * 𝒜.card = (gridPowerset n d).card ∧
        ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S ∈ intervalUnionFamily n (d / 2),
          symmDiff A B ≠ setPow S d := by
  let k : ℕ := d / 2; let d₀ : ℕ := 2 * k
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hd₀ : 1 ≤ d₀ := by dsimp [d₀, k]; omega
  have hd₀d : d₀ ≤ d := by dsimp [d₀, k]; omega
  obtain ⟨𝒜₀, hsub₀, hhalf₀, havoid₀⟩ :=
    exists_gridPowerset_eq_half_avoids_intervalUnion_even hk (hd₀d.trans hdn) rfl
  let 𝒜 := liftCodeRepeatCoord n hd₀ hd₀d 𝒜₀
  have hhalf : 2 * 𝒜.card = (gridPowerset n d).card :=
    (two_mul_card_liftCodeRepeatCoord_eq_iff hd₀ hd₀d hsub₀).mpr hhalf₀
  exact ⟨𝒜, liftCodeRepeatCoord_subset n hd₀ hd₀d 𝒜₀,
    (card_eq_half_card_gridPowerset_iff (by omega)).mpr hhalf, hhalf,
    avoids_setPow_liftCodeRepeatCoord hd₀ hd₀d (fun _ hS ↦ (mem_intervalUnionFamily.mp hS).1)
      havoid₀⟩

/-- Relative-density formulation: for `2 ≤ d ≤ n`, there exists `𝒜 ⊆ gridPowerset n d` of exact
relative density `1 / 2` avoiding all `d`-th powers of non-empty unions of at most `d / 2`
intervals in `[n]`. -/
theorem exists_gridPowerset_density_half_avoids_intervalUnion {d n : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∃ 𝒜 : Finset (Finset (Fin d → ℕ)),
      𝒜 ⊆ gridPowerset n d ∧ density 𝒜 (gridPowerset n d) = 1 / 2 ∧
        ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S ∈ intervalUnionFamily n (d / 2),
          symmDiff A B ≠ setPow S d := by
  obtain ⟨𝒜, hsub, _, hhalf, havoid⟩ := exists_gridPowerset_eq_half_avoids_intervalUnion hd hdn
  exact ⟨𝒜, hsub, (density_eq_one_half_iff (gridPowerset_nonempty n d)).mpr hhalf, havoid⟩

/-- Strict cardinality inequality above the threshold $k > \lfloor d / 2 \rfloor$: when `1 ≤ d`,
`d + 1 ≤ n`, and `d / 2 < k`, the indicator set over `intervalUnionFamily n k` has strictly larger
cardinality than the value-set indicator set over `coordSetFamily n d`. -/
theorem ncard_setIndicator_valueSet_lt_ncard_setIndicator_setPow_of_lt (R : Type*) [Zero R]
    [One R] [NeZero (1 : R)] {k d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (hk : d / 2 < k) :
    ((fun T ↦ setIndicator R (valueSet n d T)) ''
        (coordSetFamily n d : Set (Finset ℕ))).ncard <
      ((fun S ↦ setIndicator R (setPow S d)) ''
        (intervalUnionFamily n k : Set (Finset ℕ))).ncard := by
  classical
  simp only [← Finset.coe_image, Set.ncard_coe_finset]
  rw [Finset.card_image_of_injOn (injOn_setIndicator_valueSet_coordSetFamily R hd),
    Finset.card_image_of_injective _ (setIndicator_setPow_injective R hd),
    card_coordSetFamily, card_intervalUnionFamily]
  have hsub : Finset.Icc 1 d ⊆ Finset.Icc 1 (2 * k) := Finset.Icc_subset_Icc_right (by omega)
  have hmem : d + 1 ∈ Finset.Icc 1 (2 * k) \ Finset.Icc 1 d := by
    simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hpos : 0 < n.choose (d + 1) := Nat.choose_pos hdn
  have hdiff := Finset.sum_le_sum_of_subset (f := fun j ↦ n.choose j)
    (Finset.singleton_subset_iff.mpr hmem)
  simp only [Finset.sum_singleton] at hdiff
  have hsplit := Finset.sum_sdiff (f := fun j ↦ n.choose j) hsub
  omega

/-- Every subset `S ⊆ intervalOne (d + 1)` has at most `d / 2 + 1` maximal consecutive
intervals. -/
theorem consecutiveIntervalCount_le_div_two_add_one {d : ℕ} {S : Finset ℕ}
    (hS : S ⊆ intervalOne (d + 1)) :
    S.consecutiveIntervalCount ≤ d / 2 + 1 := by
  have hcard : (toggleSet (d + 1) S).card ≤ (Finset.Icc 0 (d + 1)).card :=
    Finset.card_le_card (toggleSet_subset_Icc (d + 1) S)
  rw [card_toggleSet hS, Nat.card_Icc] at hcard; omega

/-- Alternating set-power cancellation identity: for `1 ≤ d` and any commutative ring `R`,
$\sum_{\emptyset \ne S \subseteq [d + 1]} (-1)^{|S|} \mathbb{1}_{S^d} = 0$. -/
theorem sum_neg_one_pow_card_setIndicator_setPow_eq_zero (R : Type*) [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) :
    ∑ S ∈ (intervalOne (d + 1)).powerset.filter Finset.Nonempty,
        (-1 : R) ^ S.card • setIndicator R (setPow S d) = 0 := by
  classical
  ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let U := intervalOne (d + 1); let T := coordValues x
  by_cases hTU : T ⊆ U
  · have hM_ne : (U \ T).Nonempty := by
      have hT_le : T.card ≤ d := card_coordValues_le x
      have hU_eq : U.card = d + 1 := card_intervalOne (d + 1)
      exact Finset.nonempty_of_ne_empty fun hempty ↦ by
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty); omega
    obtain ⟨m₀, hm₀⟩ := hM_ne
    let 𝒮_all := U.powerset.filter Finset.Nonempty
    let 𝒮_in := 𝒮_all.filter fun S ↦ x ∈ setPow S d
    have hsub_in : 𝒮_in ⊆ 𝒮_all := Finset.filter_subset _ _
    have hsum_in : (∑ S ∈ 𝒮_all, (-1 : R) ^ S.card * setIndicator R (setPow S d) x) =
        ∑ S ∈ 𝒮_in, (-1 : R) ^ S.card := by
      rw [← Finset.sum_subset hsub_in]
      · exact Finset.sum_congr rfl fun S hS ↦ by
          rw [setIndicator_of_mem R (Finset.mem_filter.mp hS).2, mul_one]
      · intro S hS hnot
        rw [setIndicator_of_notMem R (fun hx_in ↦ hnot (Finset.mem_filter.mpr ⟨hS, hx_in⟩)),
          mul_zero]
    have h𝒮_char : ∀ S : Finset ℕ, S ∈ 𝒮_in ↔ S ⊆ U ∧ T ⊆ S := fun S ↦ by
      simp only [Finset.mem_filter, Finset.mem_powerset, ← coordValues_subset_iff_mem_setPow,
        𝒮_in, 𝒮_all, T]
      exact ⟨fun ⟨⟨hSU, _⟩, hTS⟩ ↦ ⟨hSU, hTS⟩,
        fun ⟨hSU, hTS⟩ ↦ ⟨⟨hSU, (coordValues_nonempty hd x).mono hTS⟩, hTS⟩⟩
    have hm₀T : m₀ ∉ T := (Finset.mem_sdiff.mp hm₀).2
    have hm₀U : m₀ ∈ U := (Finset.mem_sdiff.mp hm₀).1
    let 𝒮₀ := 𝒮_in.filter fun S ↦ m₀ ∉ S; let 𝒮₁ := 𝒮_in.filter fun S ↦ m₀ ∈ S
    have hunion : 𝒮_in = 𝒮₀ ∪ 𝒮₁ := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, 𝒮₀, 𝒮₁]
      by_cases hm : m₀ ∈ S <;> simp [hm]
    have hdisj : Disjoint 𝒮₀ 𝒮₁ := Finset.disjoint_left.mpr fun _ h0 h1 ↦
      (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have hbij : ∑ S ∈ 𝒮₁, (-1 : R) ^ S.card = ∑ S ∈ 𝒮₀, -((-1 : R) ^ S.card) := by
      symm; refine Finset.sum_bij (fun S _ ↦ insert m₀ S) ?_ ?_ ?_ ?_
      · intro S hS; obtain ⟨hSU, hTS⟩ := (h𝒮_char S).mp (Finset.mem_filter.mp hS).1
        exact Finset.mem_filter.mpr
          ⟨(h𝒮_char _).mpr ⟨Finset.insert_subset hm₀U hSU,
            hTS.trans (Finset.subset_insert m₀ S)⟩, Finset.mem_insert_self m₀ S⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.erase_insert (Finset.mem_filter.mp hS₁).2,
          ← Finset.erase_insert (Finset.mem_filter.mp hS₂).2, heq]
      · intro S' hS'; obtain ⟨hS'_in, hm₀S'⟩ := Finset.mem_filter.mp hS'
        obtain ⟨hS'U, hTS'⟩ := (h𝒮_char S').mp hS'_in
        have hT_erase : T ⊆ S'.erase m₀ := fun y hyT ↦
          Finset.mem_erase.mpr ⟨fun hy ↦ hm₀T (hy ▸ hyT), hTS' hyT⟩
        exact ⟨S'.erase m₀, Finset.mem_filter.mpr
          ⟨(h𝒮_char _).mpr ⟨(Finset.erase_subset m₀ S').trans hS'U, hT_erase⟩,
            Finset.notMem_erase m₀ S'⟩, Finset.insert_erase hm₀S'⟩
      · intro S hS
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hS).2, pow_succ, mul_neg_one]
    change (∑ S ∈ 𝒮_all, (-1 : R) ^ S.card * setIndicator R (setPow S d) x) = 0
    rw [hsum_in, hunion, Finset.sum_union hdisj, hbij, Finset.sum_neg_distrib, add_neg_cancel]
  · refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    rw [setIndicator_of_notMem R (fun hx_in ↦
      hTU ((coordValues_subset_iff_mem_setPow.mpr hx_in).trans hSU)), mul_zero]

/-- Sharpness of the threshold `k ≤ d / 2` over `ZMod 2`: whenever `1 ≤ d`, `d + 1 ≤ n`, and
`d / 2 < k`, the indicator family over `intervalUnionFamily n k` is linearly dependent over
`ZMod 2`. -/
theorem not_linearIndependent_setIndicator_intervalUnionFamily_of_lt {k d n : ℕ}
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (hk : d / 2 < k) :
    ¬ LinearIndependent (ZMod 2)
      (fun S : intervalUnionFamily n k ↦ setIndicator (ZMod 2) (setPow S.1 d)) := by
  intro hli
  let 𝒲 := (intervalOne (d + 1)).powerset.filter Finset.Nonempty
  have h𝒲_sub : 𝒲 ⊆ intervalUnionFamily n k := fun S hS ↦ by
    obtain ⟨hS_sub, hS_ne⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hS_sub
    exact mem_intervalUnionFamily_iff_consecutiveIntervalCount.mpr
      ⟨hS_sub.trans (intervalOne_mono hdn), hS_ne,
        (consecutiveIntervalCount_le_div_two_add_one hS_sub).trans hk⟩
  let 𝒲' : Finset (intervalUnionFamily n k) :=
    Finset.univ.filter fun S : intervalUnionFamily n k ↦ S.1 ∈ 𝒲
  have hrel0 := sum_neg_one_pow_card_setIndicator_setPow_eq_zero (ZMod 2) hd
  have hbij : ∑ S ∈ 𝒲', (-1 : ZMod 2) ^ S.1.card • setIndicator (ZMod 2) (setPow S.1 d) =
      ∑ S ∈ 𝒲, (-1 : ZMod 2) ^ S.card • setIndicator (ZMod 2) (setPow S d) := by
    symm
    exact Finset.sum_bij (fun S hS ↦ ⟨S, h𝒲_sub hS⟩)
      (fun _ hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun S hS ↦ ⟨S.1, (Finset.mem_filter.mp hS).2, rfl⟩) (fun _ _ ↦ rfl)
  have hrel : ∑ S : intervalUnionFamily n k,
      (if S.1 ∈ 𝒲 then (-1 : ZMod 2) ^ S.1.card else 0) •
        setIndicator (ZMod 2) (setPow S.1 d) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ 𝒲')]
    · have hcongr : ∑ S ∈ 𝒲',
          (if S.1 ∈ 𝒲 then (-1 : ZMod 2) ^ S.1.card else 0) •
            setIndicator (ZMod 2) (setPow S.1 d) =
          ∑ S ∈ 𝒲', (-1 : ZMod 2) ^ S.1.card • setIndicator (ZMod 2) (setPow S.1 d) :=
        Finset.sum_congr rfl fun S hS ↦ by simp [(Finset.mem_filter.mp hS).2]
      rw [hcongr, hbij, hrel0]
    · intro S _ hnot
      have hSW : S.1 ∉ 𝒲 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hSW]
  have h1W : ({1} : Finset ℕ) ∈ 𝒲 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
      (mem_intervalOne.mpr ⟨le_rfl, by omega⟩)), Finset.singleton_nonempty 1⟩
  have hc0 := Fintype.linearIndependent_iff.mp hli
    (fun S ↦ if S.1 ∈ 𝒲 then (-1 : ZMod 2) ^ S.1.card else 0) hrel ⟨{1}, h𝒲_sub h1W⟩
  simp only [h1W, ↓reduceIte, Finset.card_singleton, pow_one] at hc0
  exact neg_ne_zero.mpr (one_ne_zero (α := ZMod 2)) hc0

end Papers.arxiv_2408_15144
