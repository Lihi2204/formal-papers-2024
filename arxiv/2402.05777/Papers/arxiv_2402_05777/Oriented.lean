module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v2, https://arxiv.org/abs/2402.05777v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.OrderTransformation
public import Papers.arxiv_2402_05777.CyclicSeq

/-!
# Oriented Partial Mappings and Classical Transformation Monoids

This module formalizes under standard Lean axioms oriented partial mappings and the classical
transformation monoids $O_n, M_n, OP_n, OR_n \le \mathrm{End}(\mathrm{Fin}\,n)$ from Sections 1
and 6 of Fernandes and Vernitski, *Groups of permutations preserving orientation (parity) of
subsets of a fixed size, and related monoids* (`arXiv:2402.05777v2`).

## Main declarations

* `Papers.arxiv_2402_05777.partialImageSeq`,
  `Papers.arxiv_2402_05777.IsOrientationPreservingPartial`,
  `Papers.arxiv_2402_05777.IsOrientationReversingPartial`,
  `Papers.arxiv_2402_05777.IsOrientedPartial`: ordered image sequences and oriented partial
  mappings on finite chains.
* `Papers.arxiv_2402_05777.orderPreservingMonoid`,
  `Papers.arxiv_2402_05777.monotoneMonoid`,
  `Papers.arxiv_2402_05777.orientationPreservingMonoid`,
  `Papers.arxiv_2402_05777.orientedMonoid`: the monoids $O_n, M_n, OP_n, OR_n$, with $O_n$
  reusing the canonical `Semigroup.orderPreservingFun (Fin n)` carrier.
* `Papers.arxiv_2402_05777.perm_mem_orderPreservingMonoid_iff`,
  `Papers.arxiv_2402_05777.perm_mem_orientationPreservingMonoid_iff`: unit characterizations
  for $O_n$ and $OP_n$.

## Source correspondence

* Section 1 (`sec:intro`, lines 68–80) and Section 6 (line 278): oriented partial mappings,
  the four classical monoids $O_n, M_n, OP_n, OR_n$, and their permutation subgroups.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

/-- Ordered image sequence of `α : Fin n →. Fin m` along its increasing domain enumeration. -/
noncomputable def partialImageSeq {n m : ℕ} (α : Fin n →. Fin m) : List (Fin m) :=
  (partialDomFinset α).sort.filterMap fun x => @Part.toOption _ (α x) (Classical.dec _)

/-- Unfolding lemma for `partialImageSeq`. -/
theorem partialImageSeq_def {n m : ℕ} (α : Fin n →. Fin m) :
    partialImageSeq α =
      (partialDomFinset α).sort.filterMap
        (fun x => @Part.toOption _ (α x) (Classical.dec _)) := by rfl

private theorem filterMap_eq_map_of_forall_mem {α β : Type*} {l : List α} {g : α → Option β}
    {f : α → β} (h : ∀ x ∈ l, g x = some (f x)) : l.filterMap g = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self, List.map_cons,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem length_filterMap_of_forall_isSome {α β : Type*} {l : List α} {g : α → Option β}
    (h : ∀ x ∈ l, (g x).isSome) : (l.filterMap g).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    simp only [List.filterMap_cons, hb, List.length_cons,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Length of `partialImageSeq α` equals `(partialDomFinset α).card`. -/
@[simp, grind =] theorem length_partialImageSeq {n m : ℕ} (α : Fin n →. Fin m) :
    (partialImageSeq α).length = (partialDomFinset α).card := by
  rw [partialImageSeq_def]
  refine (length_filterMap_of_forall_isSome fun x hx => ?_).trans (Finset.length_sort _)
  have hdom : (α x).Dom := mem_partialDomFinset_iff.mp ((Finset.mem_sort _).mp hx)
  exact Option.isSome_iff_exists.mpr
    ⟨(α x).get hdom, (@Part.toOption_eq_some_iff _ (α x) (Classical.dec _) _).mpr ⟨hdom, rfl⟩⟩

/-- `partialImageSeq` of `PFun.res f S` is `S.sort.map f`. -/
@[simp, grind =] theorem partialImageSeq_res {n m : ℕ} (f : Fin n → Fin m) (S : Finset (Fin n)) :
    partialImageSeq (PFun.res f (S : Set (Fin n))) = S.sort.map f := by
  rw [partialImageSeq_def, partialDomFinset_res]
  refine filterMap_eq_map_of_forall_mem fun x hx => ?_
  exact (@Part.mem_toOption _ _ (Classical.dec _) _).mpr
    ((PFun.mem_res f S x (f x)).mpr ⟨(Finset.mem_sort _).mp hx, rfl⟩)

/-- `partialImageSeq` of a total function `f` is `(List.finRange n).map f`. -/
@[simp, grind =] theorem partialImageSeq_coe {n m : ℕ} (f : Fin n → Fin m) :
    partialImageSeq (f : Fin n →. Fin m) = (List.finRange n).map f := by
  simpa [PFun.res_univ, Fin.sort_univ] using partialImageSeq_res f (Finset.univ : Finset (Fin n))

/-- Orientation-preserving partial mappings `α : Fin n →. Fin m` (cyclic image sequence). -/
def IsOrientationPreservingPartial {n m : ℕ} (α : Fin n →. Fin m) : Prop :=
  IsCyclicSeq (partialImageSeq α)

/-- Unfolding lemma for `IsOrientationPreservingPartial`. -/
theorem isOrientationPreservingPartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsOrientationPreservingPartial α ↔ IsCyclicSeq (partialImageSeq α) := by rfl

/-- Orientation-reversing partial mappings `α : Fin n →. Fin m` (anti-cyclic image sequence). -/
def IsOrientationReversingPartial {n m : ℕ} (α : Fin n →. Fin m) : Prop :=
  IsAntiCyclicSeq (partialImageSeq α)

/-- Unfolding lemma for `IsOrientationReversingPartial`. -/
theorem isOrientationReversingPartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsOrientationReversingPartial α ↔ IsAntiCyclicSeq (partialImageSeq α) := by rfl

/-- Oriented partial mappings `α : Fin n →. Fin m` (oriented image sequence). -/
def IsOrientedPartial {n m : ℕ} (α : Fin n →. Fin m) : Prop := IsOrientedSeq (partialImageSeq α)

/-- Unfolding lemma for `IsOrientedPartial`. -/
theorem isOrientedPartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsOrientedPartial α ↔ IsOrientedSeq (partialImageSeq α) := by rfl

/-- `IsOrientedPartial` holds iff orientation-preserving or orientation-reversing. -/
theorem isOrientedPartial_iff {n m : ℕ} {α : Fin n →. Fin m} :
    IsOrientedPartial α ↔
      IsOrientationPreservingPartial α ∨ IsOrientationReversingPartial α := by
  rw [isOrientedPartial_def, isOrientedSeq_def, isOrientationPreservingPartial_def,
    isOrientationReversingPartial_def]

/-- Orientation-preserving property on `PFun.res f S`. -/
@[simp, grind =] theorem isOrientationPreservingPartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Finset (Fin n)} :
    IsOrientationPreservingPartial (PFun.res f (S : Set (Fin n))) ↔ IsCyclicSeq (S.sort.map f) := by
  rw [isOrientationPreservingPartial_def, partialImageSeq_res]

/-- Orientation-reversing property on `PFun.res f S`. -/
@[simp, grind =] theorem isOrientationReversingPartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Finset (Fin n)} :
    IsOrientationReversingPartial (PFun.res f (S : Set (Fin n))) ↔
      IsAntiCyclicSeq (S.sort.map f) := by
  rw [isOrientationReversingPartial_def, partialImageSeq_res]

/-- Oriented property on `PFun.res f S`. -/
@[simp, grind =] theorem isOrientedPartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Finset (Fin n)} :
    IsOrientedPartial (PFun.res f (S : Set (Fin n))) ↔ IsOrientedSeq (S.sort.map f) := by
  rw [isOrientedPartial_def, partialImageSeq_res]

private theorem sorted_filterMap_of_sortedLT {n m : ℕ} {l : List (Fin n)} (hl : l.SortedLT)
    {g : Fin n → Option (Fin m)} {r : Fin m → Fin m → Prop}
    (hg : ∀ ⦃x y a b⦄, x < y → g x = some a → g y = some b → r a b) :
    (l.filterMap g).Pairwise r := by
  rw [List.sortedLT_iff_pairwise] at hl
  induction hl with
  | nil => exact List.Pairwise.nil
  | @cons x xs hrel _ ih =>
    simp only [List.filterMap_cons]
    cases hgx : g x with
    | none => exact ih
    | some a =>
      exact List.Pairwise.cons (fun b hb =>
        let ⟨y, hy, hgy⟩ := List.mem_filterMap.mp hb; hg (hrel y hy) hgx hgy) ih

/-- Every order-preserving partial mapping is orientation-preserving. -/
theorem IsOrderPreservingPartial.isOrientationPreservingPartial {n m : ℕ}
    {α : Fin n →. Fin m} (hα : IsOrderPreservingPartial α) :
    IsOrientationPreservingPartial α := by
  rw [isOrientationPreservingPartial_def]
  apply sortedLE_implies_isCyclicSeq
  rw [List.sortedLE_iff_pairwise, partialImageSeq_def]
  exact sorted_filterMap_of_sortedLT (Finset.sortedLT_sort _) fun x y a b hxy ha hb =>
    (isOrderPreservingPartial_def α).mp hα ((@Part.mem_toOption _ _ (Classical.dec _) _).mp ha)
      ((@Part.mem_toOption _ _ (Classical.dec _) _).mp hb) hxy

/-- Every order-reversing partial mapping is orientation-reversing. -/
theorem IsOrderReversingPartial.isOrientationReversingPartial {n m : ℕ}
    {α : Fin n →. Fin m} (hα : IsOrderReversingPartial α) :
    IsOrientationReversingPartial α := by
  rw [isOrientationReversingPartial_def, isAntiCyclicSeq_iff_isCyclicSeq_map_rhoPerm]
  apply sortedLE_implies_isCyclicSeq
  rw [(rhoPerm_strictAnti m).sortedLE_listMap, List.sortedGE_iff_pairwise, partialImageSeq_def]
  exact sorted_filterMap_of_sortedLT (r := (· ≥ ·)) (Finset.sortedLT_sort _)
    fun x y a b hxy ha hb =>
      (isOrderReversingPartial_def α).mp hα ((@Part.mem_toOption _ _ (Classical.dec _) _).mp ha)
        ((@Part.mem_toOption _ _ (Classical.dec _) _).mp hb) hxy

/-- Every monotone partial mapping is oriented. -/
theorem IsMonotonePartial.isOrientedPartial {n m : ℕ} {α : Fin n →. Fin m}
    (hα : IsMonotonePartial α) : IsOrientedPartial α :=
  isOrientedPartial_iff.mpr <| ((isMonotonePartial_def α).mp hα).elim
    (fun h => Or.inl h.isOrientationPreservingPartial)
    (fun h => Or.inr h.isOrientationReversingPartial)

private theorem map_finRange_rotate_eq_ofFn {n m : ℕ} (hn : 0 < n) (f : Fin n → Fin m) (k : ℕ) :
    (((List.finRange n).map f).rotate k) = List.ofFn (f ∘ ⇑(sigmaPerm n ^ k)) := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  have hj : j < n := by simpa using hj2
  rw [List.getElem_rotate, List.getElem_ofFn, Function.comp_apply]
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
  exact congrArg f (Fin.ext (val_sigmaPerm_pow hn k ⟨j, hj⟩).symm)

private theorem isOrientationPreservingPartial_coe_iff_exists_pow {n m : ℕ} (hn : 0 < n)
    {f : Fin n → Fin m} :
    IsOrientationPreservingPartial (PFun.lift f) ↔
      ∃ k : ℕ, Monotone (f ∘ ⇑(sigmaPerm n ^ k)) := by
  rw [isOrientationPreservingPartial_def, partialImageSeq_coe,
    isCyclicSeq_iff_exists_rotate_sortedLE]
  have hne : (List.finRange n).map f ≠ [] := fun h => by
    have := congrArg List.length h; simp [hn.ne'] at this
  simp only [hne, false_or, List.length_map, List.length_finRange]
  refine ⟨fun ⟨i, _, hsort⟩ => ⟨i, by rwa [map_finRange_rotate_eq_ofFn hn, List.sortedLE_ofFn_iff]
    at hsort⟩, fun ⟨k, hmono⟩ => ⟨k % n, Nat.mod_lt _ hn, ?_⟩⟩
  have hpow : sigmaPerm n ^ (k % n) = sigmaPerm n ^ k := by
    have hpow_n : sigmaPerm n ^ n = 1 := by
      simpa only [orderOf_sigmaPerm hn] using pow_orderOf_eq_one (sigmaPerm n)
    conv_rhs => rw [← Nat.div_add_mod k n]
    rw [pow_add, pow_mul, hpow_n, one_pow, one_mul]
  rwa [map_finRange_rotate_eq_ofFn hn, hpow, List.sortedLE_ofFn_iff]

private theorem isOrientationPreservingPartial_comp_monotone {n : ℕ}
    {g f : Fin n → Fin n} (hg : IsOrientationPreservingPartial (PFun.lift g)) (hf : Monotone f) :
    IsOrientationPreservingPartial (PFun.lift (g ∘ f)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [isOrientationPreservingPartial_def]
  rw [isOrientationPreservingPartial_def, partialImageSeq_coe] at hg ⊢
  have hne : (List.finRange n).map g ≠ [] := fun h => by
    have := congrArg List.length h; simp [hn.ne'] at this
  obtain ⟨i, hi_lt, hsort⟩ := (isCyclicSeq_iff_exists_rotate_sortedLE.mp hg).resolve_left hne
  rw [List.length_map, List.length_finRange] at hi_lt
  rw [List.rotate_eq_drop_append_take (by simp [hi_lt.le]), List.sortedLE_append] at hsort
  obtain ⟨hdrop, htake, hcross⟩ := hsort
  let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (f x : ℕ) < i
  let j : ℕ := S.card
  have hj_le : j ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hcut : ∀ x : Fin n, (x : ℕ) < j ↔ (f x : ℕ) < i := by
    let I : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (x : ℕ) < j
    have hcardI : I.card = j := by
      simp only [I, Fin.card_filter_val_lt]; exact Nat.min_eq_right hj_le
    have hsub : S ⊆ I := fun x hx => by
      have hx' : (f x : ℕ) < i := (Finset.mem_filter.mp hx).2
      have hlow : (Finset.univ.filter fun z : Fin n => (z : ℕ) < x.1 + 1) ⊆ S := fun z hz => by
        have hzx : z ≤ x := Fin.le_def.mpr (by have := (Finset.mem_filter.mp hz).2; omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Fin.le_def.mp (hf hzx)) hx'⟩
      have hc : (Finset.univ.filter fun z : Fin n => (z : ℕ) < x.1 + 1).card = x.1 + 1 := by
        rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
      have hle : x.1 + 1 ≤ j := hc ▸ Finset.card_le_card hlow
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hSI : S = I := Finset.eq_of_subset_of_card_le hsub (by rw [hcardI])
    exact fun x => by simpa [S, I] using (Finset.ext_iff.mp hSI x).symm
  have hhigh : ∀ a b : Fin n, i ≤ a.1 → a ≤ b → g a ≤ g b := fun a b ha hab => by
    have h1 := hdrop.getElem_le_getElem_of_le (i := a.1 - i) (j := b.1 - i)
      (hi := by simp; omega) (hj := by simp; omega)
      (by have : a.1 ≤ b.1 := Fin.le_def.mp hab; omega)
    simpa [List.getElem_drop, Nat.add_sub_of_le ha,
      Nat.add_sub_of_le (ha.trans (Fin.le_def.mp hab))] using h1
  have hlow : ∀ a b : Fin n, b.1 < i → a ≤ b → g a ≤ g b := fun a b hb hab => by
    have h1 := htake.getElem_le_getElem_of_le (i := a.1) (j := b.1)
      (hi := by simp [hi_lt.le]; have : a.1 ≤ b.1 := Fin.le_def.mp hab; omega)
      (hj := by simp [hi_lt.le]; omega) (Fin.le_def.mp hab)
    simpa [List.getElem_take] using h1
  have hmid : ∀ a b : Fin n, i ≤ a.1 → b.1 < i → g a ≤ g b := fun a b ha hb => by
    have hga : (((List.finRange n).map g).drop i)[a.1 - i]'(by simp; omega) = g a := by
      simp [List.getElem_drop, Nat.add_sub_of_le ha]
    have hgb : (((List.finRange n).map g).take i)[b.1]'(by simp [hi_lt.le]; omega) = g b := by
      simp [List.getElem_take]
    exact hcross _ (hga ▸ List.getElem_mem _) _ (hgb ▸ List.getElem_mem _)
  rw [← isCyclicSeq_rotate_iff (k := j), List.rotate_eq_drop_append_take (by simp [hj_le])]
  apply sortedLE_implies_isCyclicSeq; rw [List.sortedLE_append]
  refine ⟨List.sortedLE_iff_getElem_le_getElem_of_le.mpr fun p q hp hq hpq => ?_,
    List.sortedLE_iff_getElem_le_getElem_of_le.mpr fun p q hp hq hpq => ?_, fun u hu v hv => ?_⟩
  · simp only [List.length_drop, List.length_map, List.length_finRange] at hp hq
    simp only [List.getElem_drop, List.getElem_map, List.getElem_finRange, Function.comp_apply]
    exact hhigh _ _ (not_lt.mp (mt (hcut ⟨j + p, by omega⟩).mpr (by simp)))
      (hf (Fin.le_def.mpr (by dsimp; omega)))
  · simp only [List.length_take, List.length_map, List.length_finRange,
      Nat.min_eq_left hj_le] at hp hq
    simp only [List.getElem_take, List.getElem_map, List.getElem_finRange, Function.comp_apply]
    exact hlow _ _ ((hcut ⟨q, by omega⟩).mp hq) (hf (Fin.le_def.mpr hpq))
  · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_drop, List.length_map, List.length_finRange] at hp
    simp only [List.length_take, List.length_map, List.length_finRange,
      Nat.min_eq_left hj_le] at hq
    simp only [List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_finRange,
      Function.comp_apply]
    exact hmid _ _ (not_lt.mp (mt (hcut ⟨j + p, by omega⟩).mpr (by simp)))
      ((hcut ⟨q, by omega⟩).mp hq)

private theorem isOrientationPreservingPartial_comp {n : ℕ} {g f : Fin n → Fin n}
    (hg : IsOrientationPreservingPartial (PFun.lift g))
    (hf : IsOrientationPreservingPartial (PFun.lift f)) :
    IsOrientationPreservingPartial (PFun.lift (g ∘ f)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [isOrientationPreservingPartial_def]
  obtain ⟨k, hk⟩ := (isOrientationPreservingPartial_coe_iff_exists_pow hn).mp hf
  obtain ⟨m, hm⟩ := (isOrientationPreservingPartial_coe_iff_exists_pow hn).mp
    (isOrientationPreservingPartial_comp_monotone hg hk)
  exact (isOrientationPreservingPartial_coe_iff_exists_pow hn).mpr
    ⟨k + m, by rwa [pow_add, Equiv.Perm.coe_mul]⟩

/-- The submonoid $O_n$ of order-preserving transformations on `Fin n`, reusing the canonical
`Semigroup.orderPreservingFun (Fin n)` carrier. -/
def orderPreservingMonoid (n : ℕ) : Submonoid (Function.End (Fin n)) :=
  Semigroup.orderPreservingFun (Fin n)

/-- Unfolding lemma identifying `orderPreservingMonoid n` with
`Semigroup.orderPreservingFun (Fin n)`. -/
theorem orderPreservingMonoid_def (n : ℕ) :
    orderPreservingMonoid n = Semigroup.orderPreservingFun (Fin n) := by rfl

/-- Membership in `orderPreservingMonoid n` holds if and only if the mapping is monotone. -/
@[simp, grind =] theorem mem_orderPreservingMonoid_iff {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ orderPreservingMonoid n ↔ Monotone f :=
  Semigroup.mem_orderPreservingFun_iff

/-- Membership in `orderPreservingMonoid n` via `IsOrderPreservingPartial`. -/
theorem mem_orderPreservingMonoid_iff_isOrderPreservingPartial {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ orderPreservingMonoid n ↔ IsOrderPreservingPartial (PFun.lift f) :=
  isOrderPreservingPartial_coe_iff.symm

/-- The submonoid $M_n$ of monotone transformations on `Fin n`. -/
def monotoneMonoid (n : ℕ) : Submonoid (Function.End (Fin n)) where
  carrier := {f | Monotone f ∨ Antitone f}
  one_mem' := Or.inl monotone_id
  mul_mem' := by
    rintro g f (hg | hg) (hf | hf)
    · exact Or.inl (hg.comp hf)
    · exact Or.inr (hg.comp_antitone hf)
    · exact Or.inr (hg.comp_monotone hf)
    · exact Or.inl (hg.comp hf)

/-- Membership in `monotoneMonoid n` holds if and only if the mapping is monotone or antitone. -/
@[simp, grind =] theorem mem_monotoneMonoid_iff {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ monotoneMonoid n ↔ Monotone f ∨ Antitone f := by rfl

/-- Membership in `monotoneMonoid n` via `IsMonotonePartial`. -/
theorem mem_monotoneMonoid_iff_isMonotonePartial {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ monotoneMonoid n ↔ IsMonotonePartial (PFun.lift f) := isMonotonePartial_coe_iff.symm

/-- The submonoid $OP_n$ of orientation-preserving transformations on `Fin n`. -/
def orientationPreservingMonoid (n : ℕ) : Submonoid (Function.End (Fin n)) where
  carrier := {f | IsOrientationPreservingPartial (PFun.lift f)}
  one_mem' := (isOrderPreservingPartial_coe_iff.mpr monotone_id).isOrientationPreservingPartial
  mul_mem' hg hf := isOrientationPreservingPartial_comp hg hf

/-- Membership in `orientationPreservingMonoid n` via `IsOrientationPreservingPartial`. -/
@[simp, grind =] theorem mem_orientationPreservingMonoid_iff {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ orientationPreservingMonoid n ↔ IsOrientationPreservingPartial (PFun.lift f) := by rfl

/-- Precomposition characterization of `orientationPreservingMonoid n` via powers of
`sigmaPerm n`. -/
theorem mem_orientationPreservingMonoid_iff_exists_pow {n : ℕ} (hn : 0 < n)
    {f : Function.End (Fin n)} :
    f ∈ orientationPreservingMonoid n ↔ ∃ k : ℕ, Monotone (f ∘ ⇑(sigmaPerm n ^ k)) :=
  isOrientationPreservingPartial_coe_iff_exists_pow hn

/-- Precomposition characterization of `orientationPreservingMonoid n` via `cyclicShiftGroup n`. -/
theorem mem_orientationPreservingMonoid_iff_exists_cyclicShiftGroup {n : ℕ} (hn : 0 < n)
    {f : Function.End (Fin n)} :
    f ∈ orientationPreservingMonoid n ↔ ∃ g ∈ cyclicShiftGroup n, Monotone (f ∘ ⇑g) := by
  rw [mem_orientationPreservingMonoid_iff_exists_pow hn]
  refine ⟨fun ⟨k, hk⟩ => ⟨sigmaPerm n ^ k, mem_cyclicShiftGroup_iff.mpr ⟨k, zpow_natCast _ _⟩, hk⟩,
    fun ⟨g, hg, hmono⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := mem_cyclicShiftGroup_iff_exists_fin.mp hg; exact ⟨k, hmono⟩

private theorem isOrientedPartial_coe_iff_or_rhoPerm {n : ℕ} {f : Fin n → Fin n} :
    IsOrientedPartial (PFun.lift f) ↔
      IsOrientationPreservingPartial (PFun.lift f) ∨
        IsOrientationPreservingPartial (PFun.lift (rhoPerm n ∘ f)) := by
  rw [isOrientedPartial_iff, isOrientationReversingPartial_def, partialImageSeq_coe,
    isAntiCyclicSeq_iff_isCyclicSeq_map_rhoPerm, List.map_map,
    ← partialImageSeq_coe (rhoPerm n ∘ f), ← isOrientationPreservingPartial_def]

private theorem finRange_map_rhoPerm (n : ℕ) :
    (List.finRange n).map (rhoPerm n) = (List.finRange n).reverse := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.length_map, List.length_finRange] at hi1
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_reverse, List.length_finRange]
  ext; simp

private theorem conj_rhoPerm_orientationPreserving {n : ℕ} {f : Fin n → Fin n}
    (hf : IsOrientationPreservingPartial (PFun.lift f)) :
    IsOrientationPreservingPartial (PFun.lift (rhoPerm n ∘ f ∘ rhoPerm n)) := by
  rw [isOrientationPreservingPartial_def, partialImageSeq_coe] at hf ⊢
  have hseq : (List.finRange n).map (rhoPerm n ∘ f ∘ rhoPerm n) =
      (((List.finRange n).map f).reverse).map (rhoPerm n) := by
    rw [show (List.finRange n).map (rhoPerm n ∘ f ∘ rhoPerm n) =
        (((List.finRange n).map (rhoPerm n)).map f).map (rhoPerm n) by
      simp [List.map_map, Function.comp_def], finRange_map_rhoPerm, List.map_reverse]
  rwa [hseq, isCyclicSeq_map_rhoPerm_iff, isAntiCyclicSeq_iff_isCyclicSeq_reverse,
    List.reverse_reverse]

/-- The submonoid $OR_n$ of oriented transformations on `Fin n`. -/
def orientedMonoid (n : ℕ) : Submonoid (Function.End (Fin n)) where
  carrier := {f | IsOrientedPartial (PFun.lift f)}
  one_mem' := (isMonotonePartial_coe_iff.mpr (Or.inl monotone_id)).isOrientedPartial
  mul_mem' := by
    intro g f hg hf
    have hg' := (isOrientedPartial_coe_iff_or_rhoPerm (f := g)).mp hg
    have hf' := (isOrientedPartial_coe_iff_or_rhoPerm (f := f)).mp hf
    refine (isOrientedPartial_coe_iff_or_rhoPerm (f := g ∘ f)).mpr ?_
    have hrho_id : ∀ x : Fin n, rhoPerm n (rhoPerm n x) = x := fun x => by
      change (rhoPerm n * rhoPerm n) x = x; rw [rhoPerm_mul_self]; rfl
    rcases hg' with hg' | hg' <;> rcases hf' with hf' | hf'
    · exact Or.inl (isOrientationPreservingPartial_comp hg' hf')
    · have hcomp := isOrientationPreservingPartial_comp (conj_rhoPerm_orientationPreserving hg') hf'
      have hfun : (rhoPerm n ∘ g ∘ rhoPerm n) ∘ (rhoPerm n ∘ f) = rhoPerm n ∘ (g ∘ f) :=
        funext fun x => congrArg (rhoPerm n) (congrArg g (hrho_id (f x)))
      exact Or.inr (hfun ▸ hcomp)
    · exact Or.inr (isOrientationPreservingPartial_comp (g := rhoPerm n ∘ g) (f := f) hg' hf')
    · have hcomp := isOrientationPreservingPartial_comp
        (conj_rhoPerm_orientationPreserving (f := rhoPerm n ∘ g) hg') hf'
      have hfun : (rhoPerm n ∘ (rhoPerm n ∘ g) ∘ rhoPerm n) ∘ (rhoPerm n ∘ f) = g ∘ f :=
        funext fun x => (congrArg (rhoPerm n)
          (congrArg (rhoPerm n ∘ g) (hrho_id (f x)))).trans (hrho_id (g (f x)))
      exact Or.inl (hfun ▸ hcomp)

/-- Membership in `orientedMonoid n` via `IsOrientedPartial`. -/
@[simp, grind =] theorem mem_orientedMonoid_iff {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ orientedMonoid n ↔ IsOrientedPartial (PFun.lift f) := by rfl

/-- Coset-like decomposition of membership in `orientedMonoid n` via `rhoPerm n`. -/
theorem mem_orientedMonoid_iff_or_rhoPerm {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ orientedMonoid n ↔
      f ∈ orientationPreservingMonoid n ∨
        (rhoPerm n ∘ f : Function.End (Fin n)) ∈ orientationPreservingMonoid n :=
  isOrientedPartial_coe_iff_or_rhoPerm

/-- A permutation `σ` of `Fin n` belongs to `orderPreservingMonoid n` if and only if `σ = 1`. -/
@[simp, grind =] theorem perm_mem_orderPreservingMonoid_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (⇑σ : Function.End (Fin n)) ∈ orderPreservingMonoid n ↔ σ = 1 :=
  (mem_orderPreservingMonoid_iff (f := (⇑σ : Function.End (Fin n)))).trans (perm_monotone_iff σ)

/-- A permutation `σ` of `Fin n` belongs to `orientationPreservingMonoid n` iff
`σ ∈ cyclicShiftGroup n`. -/
@[simp, grind =] theorem perm_mem_orientationPreservingMonoid_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (⇑σ : Function.End (Fin n)) ∈ orientationPreservingMonoid n ↔ σ ∈ cyclicShiftGroup n := by
  let f : Function.End (Fin n) := ⇑σ
  change f ∈ orientationPreservingMonoid n ↔ σ ∈ cyclicShiftGroup n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : σ = 1 := Subsingleton.elim _ _
    exact ⟨fun _ => Subgroup.one_mem _, fun _ => (orientationPreservingMonoid 0).one_mem⟩
  rw [mem_orientationPreservingMonoid_iff_exists_cyclicShiftGroup hn]
  exact ⟨fun ⟨g, hg, hmono⟩ =>
    eq_inv_of_mul_eq_one_left ((perm_mem_orderPreservingMonoid_iff (σ * g)).mp hmono) ▸ inv_mem hg,
    fun hσ => ⟨σ⁻¹, inv_mem hσ, (perm_mem_orderPreservingMonoid_iff (σ * σ⁻¹)).mpr
      (mul_inv_cancel σ)⟩⟩


end Papers.arxiv_2402_05777
