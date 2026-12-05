module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Generalized Hu Theorem and Subset Determination

Formalization of Section 2.2 (generalized Hu theorem and `F`-diagrams) and Section 4.1 (subset
determination) of Leon Lang, Clélia de Mulatier, Rick Quax, and Patrick Forré,
*Abstract Markov Random Fields* (`arXiv:2407.02134v1`, DOI `10.46298/compositionality-8-1`).

## Main declarations

- `IsChainRule`, `IsChainRule.map_one`, `IsChainRule.smul_self_eq_zero`,
  `IsChainRule.smul_eq_zero_of_mul_eq`, `isChainRule_zero`, `IsChainRule.add`,
  `IsChainRule.neg`, `IsChainRule.sub`.
- `finsetProd`, `finsetProd_union`, `finsetProd_biUnion`, `finsetProd_univ_eq_mul_sdiff`.
- `iterCR`, `iterCR_one`, `iterCR_two`, `iterCR_snoc`, `iterCR_two_of_isChainRule`,
  `finsetIterCR`, `finsetIterCR_singleton`.
- `Atom`, `disk`, `unionDisk`, `iInter_sdiff_iUnion_disk_eq_singleton`.
- `IsGroupValuedMeasure`, `IsGroupValuedMeasure.empty`, `IsGroupValuedMeasure.sdiff`,
  `IsGroupValuedMeasure.finset_biUnion`, `IsGroupValuedMeasure.eq_sum_singletons`.
- `huAtomVal`, `huMeasure`, `huMeasure_isGroupValuedMeasure`, `huMeasure_eq_sum_atoms`,
  `huMeasure_eq_iterCR`, `hu_kuo_ting_generalized`, `huMeasure_unique`.
- `huMeasure_singleton_atom`, `smul_huMeasure_singleton_atom`, `sum_neg_one_pow_card_Icc`,
  `huMeasure_atom_eq_sum_sub`, `subset_determination`, `subset_determination_eq_zero`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `def:group-valued_measure_new`: `IsGroupValuedMeasure`, `IsGroupValuedMeasure.empty`,
  `IsGroupValuedMeasure.finset_biUnion`.
- `eq:Sigma_definition`, `eq:general_position`: `Atom`, `disk`, `unionDisk`,
  `iInter_sdiff_iUnion_disk_eq_singleton`.
- `eq:cocycle_equationn`, `eq:inductive_definition`: `IsChainRule`, `iterCR`.
- `thm:hu_kuo_ting_generalized`: `huMeasure`, `huMeasure_isGroupValuedMeasure`,
  `huMeasure_eq_iterCR`, `hu_kuo_ting_generalized`, `huMeasure_unique`.
- `not:interaction_notation`: `finsetIterCR`.
- `lem:how_atoms_look_like`: `huMeasure_singleton_atom`.
- `lem:atoms_annihilated`: `smul_huMeasure_singleton_atom`.
- `lem:pure_combinatorics`: `sum_neg_one_pow_card_Icc`.
- `thm:subset_determination`: `huMeasure_atom_eq_sum_sub`, `subset_determination`,
  `subset_determination_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators

section ChainRule

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Chain rule (1-cocycle condition) `F (X * Y) = F X + X • F Y` for `F : M → G`. -/
def IsChainRule (F : M → G) : Prop :=
  ∀ X Y : M, F (X * Y) = F X + X • F Y

/-- Definitional equality for `IsChainRule`. -/
lemma isChainRule_def (F : M → G) :
    IsChainRule F = ∀ X Y : M, F (X * Y) = F X + X • F Y := rfl

/-- Characterization of `IsChainRule`. -/
@[simp, grind =] lemma isChainRule_iff {F : M → G} :
    IsChainRule F ↔ ∀ X Y : M, F (X * Y) = F X + X • F Y := Iff.rfl

/-- Applying `IsChainRule` to a pair `X, Y : M`. -/
lemma IsChainRule.apply {F : M → G} (hF : IsChainRule F) (X Y : M) :
    F (X * Y) = F X + X • F Y := hF X Y

/-- Any function satisfying `IsChainRule` maps `1` to `0`. -/
theorem IsChainRule.map_one {F : M → G} (hF : IsChainRule F) : F 1 = 0 := by
  have h := hF 1 1
  rw [mul_one, one_smul] at h
  exact (add_left_cancel (a := F 1) (by rw [add_zero]; exact h)).symm

/-- If `X * Y = X` and `F` satisfies the chain rule, then `X • F Y = 0`. -/
theorem IsChainRule.smul_eq_zero_of_mul_eq {F : M → G} (hF : IsChainRule F)
    {X Y : M} (hXY : X * Y = X) : X • F Y = 0 := by
  have h := hF X Y
  rw [hXY] at h
  exact (add_left_cancel (a := F X) (by rw [add_zero]; exact h)).symm

/-- In an idempotent commutative monoid, `X • F X = 0` whenever `IsChainRule F`. -/
theorem IsChainRule.smul_self_eq_zero {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : M) : X • F X = 0 :=
  hF.smul_eq_zero_of_mul_eq (hidem X).eq

/-- The zero function satisfies `IsChainRule`. -/
theorem isChainRule_zero : IsChainRule (0 : M → G) := fun X Y ↦ by
  simp only [Pi.zero_apply, smul_zero, add_zero]

/-- Pointwise sum of two chain-rule functions satisfies `IsChainRule`. -/
theorem IsChainRule.add {F₁ F₂ : M → G} (hF₁ : IsChainRule F₁) (hF₂ : IsChainRule F₂) :
    IsChainRule (F₁ + F₂) := fun X Y ↦ by
  simp only [Pi.add_apply, smul_add, hF₁ X Y, hF₂ X Y]
  abel

/-- Pointwise negation of a chain-rule function satisfies `IsChainRule`. -/
theorem IsChainRule.neg {F : M → G} (hF : IsChainRule F) : IsChainRule (-F) := fun X Y ↦ by
  simp only [Pi.neg_apply, smul_neg, hF X Y, neg_add]

/-- Pointwise difference of two chain-rule functions satisfies `IsChainRule`. -/
theorem IsChainRule.sub {F₁ F₂ : M → G} (hF₁ : IsChainRule F₁) (hF₂ : IsChainRule F₂) :
    IsChainRule (F₁ - F₂) := by
  rw [sub_eq_add_neg]
  exact hF₁.add hF₂.neg

end ChainRule

section FinsetProd

variable {n : ℕ} {M : Type*} [CommMonoid M]

/-- Product `∏ i ∈ I, X i` over a subset `I : Finset (Fin n)` of indices. -/
def finsetProd (X : Fin n → M) (I : Finset (Fin n)) : M :=
  ∏ i ∈ I, X i

/-- Definitional equality for `finsetProd`. -/
lemma finsetProd_def (X : Fin n → M) (I : Finset (Fin n)) :
    finsetProd X I = ∏ i ∈ I, X i := rfl

/-- Product over the empty index set is `1`. -/
@[simp] lemma finsetProd_empty (X : Fin n → M) : finsetProd X ∅ = 1 :=
  Finset.prod_empty

/-- Product over a singleton index set `{i}` is `X i`. -/
@[simp] lemma finsetProd_singleton (X : Fin n → M) (i : Fin n) :
    finsetProd X {i} = X i :=
  Finset.prod_singleton X i

/-- Product over `insert i I` when `i ∉ I`. -/
lemma finsetProd_insert (X : Fin n → M) {i : Fin n} {I : Finset (Fin n)} (hi : i ∉ I) :
    finsetProd X (insert i I) = X i * finsetProd X I :=
  Finset.prod_insert hi

/-- If `K ⊆ I` and `M` is idempotent, `finsetProd X I * finsetProd X K = finsetProd X I`. -/
lemma finsetProd_mul_eq_self_of_subset (hidem : ∀ m : M, IsIdempotentElem m)
    (X : Fin n → M) {K I : Finset (Fin n)} (hKI : K ⊆ I) :
    finsetProd X I * finsetProd X K = finsetProd X I := by
  rw [finsetProd_def, finsetProd_def, ← Finset.prod_sdiff hKI, mul_assoc, (hidem _).eq]

/-- In a commutative idempotent monoid, `finsetProd X (I ∪ J) = finsetProd X I * finsetProd X J`. -/
theorem finsetProd_union (hidem : ∀ m : M, IsIdempotentElem m)
    (X : Fin n → M) (I J : Finset (Fin n)) :
    finsetProd X (I ∪ J) = finsetProd X I * finsetProd X J := by
  rw [← finsetProd_mul_eq_self_of_subset hidem X (K := I ∩ J)
    (Finset.inter_subset_left.trans Finset.subset_union_left)]
  simp only [finsetProd_def, Finset.prod_union_inter]

/-- Product over an indexed `biUnion` in a commutative idempotent monoid. -/
theorem finsetProd_biUnion (hidem : ∀ m : M, IsIdempotentElem m) {ι : Type*}
    (X : Fin n → M) (s : Finset ι) (f : ι → Finset (Fin n)) :
    finsetProd X (s.biUnion f) = ∏ k ∈ s, finsetProd X (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, finsetProd_empty, Finset.prod_empty]
  | @insert k s hk ih =>
    rw [Finset.biUnion_insert, finsetProd_union hidem, ih, Finset.prod_insert hk]

/-- Decomposition of the full product `finsetProd X univ` into `univ \ K` and `K`. -/
theorem finsetProd_univ_eq_mul_sdiff (X : Fin n → M) (K : Finset (Fin n)) :
    finsetProd X Finset.univ = finsetProd X (Finset.univ \ K) * finsetProd X K := by
  simpa only [finsetProd_def] using (Finset.prod_sdiff (Finset.subset_univ K)).symm

end FinsetProd

section IterCR

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Higher-order iterated chain-rule functional `CR_q` on `(q + 1)`-tuples in `M`. -/
def iterCR (F : M → G) : ∀ {q : ℕ}, (Fin (q + 1) → M) → G
  | 0, Y => F (Y 0)
  | q + 1, Y => iterCR F (Fin.init Y) - Y (Fin.last (q + 1)) • iterCR F (Fin.init Y)

/-- Base case of `iterCR` on length-1 tuples. -/
@[simp] lemma iterCR_zero (F : M → G) (Y : Fin 1 → M) : iterCR F Y = F (Y 0) := rfl

/-- Recursive step of `iterCR` on length-`(q + 2)` tuples. -/
@[simp] lemma iterCR_succ (F : M → G) {q : ℕ} (Y : Fin (q + 2) → M) :
    iterCR F Y = iterCR F (Fin.init Y) - Y (Fin.last (q + 1)) • iterCR F (Fin.init Y) := rfl

/-- Evaluation of `iterCR` on a 1-tuple `![X]`. -/
lemma iterCR_one (F : M → G) (X : M) : iterCR F ![X] = F X := rfl

/-- Evaluation of `iterCR` on a 2-tuple `![X, Y]`. -/
lemma iterCR_two (F : M → G) (X Y : M) : iterCR F ![X, Y] = F X - Y • F X := rfl

/-- Evaluation of `iterCR` on `Fin.snoc Y Z`. -/
lemma iterCR_snoc (F : M → G) {q : ℕ} (Y : Fin (q + 1) → M) (Z : M) :
    iterCR F (Fin.snoc Y Z) = iterCR F Y - Z • iterCR F Y := by
  rw [iterCR_succ, Fin.init_snoc, Fin.snoc_last]

/-- Mutual-information identity `iterCR F ![X, Y] = F X + F Y - F (X * Y)` under `IsChainRule`. -/
theorem iterCR_two_of_isChainRule {F : M → G} (hF : IsChainRule F) (X Y : M) :
    iterCR F ![X, Y] = F X + F Y - F (X * Y) := by
  have h := hF Y X
  rw [mul_comm Y X] at h
  rw [iterCR_two, eq_sub_of_add_eq' h.symm]
  abel

/-- Ordered finset-indexed interaction functional `F (;_{i ∈ I} X_i)` for nonempty `I`. -/
def finsetIterCR {n : ℕ} (F : M → G) (X : Fin n → M) (I : Finset (Fin n)) (hI : I.Nonempty) : G :=
  iterCR F (fun j ↦ X (I.orderIsoOfFin (Nat.sub_add_cancel hI.card_pos).symm j))

/-- Definitional equality for `finsetIterCR`. -/
lemma finsetIterCR_def {n : ℕ} (F : M → G) (X : Fin n → M)
    (I : Finset (Fin n)) (hI : I.Nonempty) :
    finsetIterCR F X I hI =
      iterCR F (fun j ↦ X (I.orderIsoOfFin (Nat.sub_add_cancel hI.card_pos).symm j)) := rfl

private lemma iterCR_const_of_zero (F : M → G) (x : M) {m : ℕ} (hm : m = 0) :
    iterCR F (fun _ : Fin (m + 1) ↦ x) = F x := by
  subst hm; rfl

/-- On a singleton `{i}`, `finsetIterCR F X {i}` reduces to `F (X i)`. -/
lemma finsetIterCR_singleton {n : ℕ} (F : M → G) (X : Fin n → M) (i : Fin n) :
    finsetIterCR F X {i} (Finset.singleton_nonempty i) = F (X i) := by
  rw [finsetIterCR_def]
  have hmem : ∀ j : Fin (({i} : Finset (Fin n)).card - 1 + 1),
      (({i} : Finset (Fin n)).orderIsoOfFin
        (Nat.sub_add_cancel (Finset.singleton_nonempty i).card_pos).symm j).1 = i :=
    fun j ↦ Finset.mem_singleton.mp
      ((({i} : Finset (Fin n)).orderIsoOfFin
        (Nat.sub_add_cancel (Finset.singleton_nonempty i).card_pos).symm j).prop)
  simp_rw [hmem]
  exact iterCR_const_of_zero F (X i) (by simp)

end IterCR

section Atoms

/-- An atom `p_I` of the `CR`-diagram is a nonempty subset `I ⊆ Fin n`. -/
@[ext] structure Atom (n : ℕ) where
  /-- Underlying nonempty index subset of `Fin n`. -/
  supp : Finset (Fin n)
  /-- Nonemptiness witness for `supp`. -/
  nonempty : supp.Nonempty

/-- Decidable equality on `Atom n`. -/
instance instDecidableEqAtom (n : ℕ) : DecidableEq (Atom n) :=
  fun a b ↦ decidable_of_iff (a.supp = b.supp) Atom.ext_iff.symm

/-- Finiteness instance on `Atom n`. -/
instance instFintypeAtom (n : ℕ) : Fintype (Atom n) :=
  let e : Atom n ≃ { I : Finset (Fin n) // I ≠ ∅ } :=
    { toFun := fun p ↦ ⟨p.supp, Finset.nonempty_iff_ne_empty.mp p.nonempty⟩
      invFun := fun I ↦ ⟨I.1, Finset.nonempty_iff_ne_empty.mpr I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  Fintype.ofEquiv { I : Finset (Fin n) // I ≠ ∅ } e.symm

/-- Disk `X~_i` corresponding to index `i : Fin n`. -/
def disk {n : ℕ} (i : Fin n) : Set (Atom n) := { p | i ∈ p.supp }

/-- Union of disks `X~_I = ⋃ i ∈ I, X~_i`. -/
def unionDisk {n : ℕ} (I : Finset (Fin n)) : Set (Atom n) := ⋃ i ∈ I, disk i

/-- Definitional equality for `disk`. -/
lemma disk_def {n : ℕ} (i : Fin n) : disk i = { p | i ∈ p.supp } := rfl

/-- Definitional equality for `unionDisk`. -/
lemma unionDisk_def {n : ℕ} (I : Finset (Fin n)) : unionDisk I = ⋃ i ∈ I, disk i := rfl

/-- Membership characterization for `disk`. -/
@[simp, grind =] lemma mem_disk_iff {n : ℕ} {i : Fin n} {p : Atom n} :
    p ∈ disk i ↔ i ∈ p.supp := Iff.rfl

/-- Membership characterization for `unionDisk`. -/
@[simp, grind =] lemma mem_unionDisk_iff {n : ℕ} {I : Finset (Fin n)} {p : Atom n} :
    p ∈ unionDisk I ↔ ∃ i ∈ I, i ∈ p.supp := by
  simp only [unionDisk, Set.mem_iUnion, mem_disk_iff, exists_prop]

/-- Empty union of disks is empty. -/
@[simp] lemma unionDisk_empty {n : ℕ} : unionDisk (∅ : Finset (Fin n)) = ∅ := by
  ext p; simp only [mem_unionDisk_iff, Finset.notMem_empty, false_and, exists_false,
    Set.mem_empty_iff_false]

/-- Singleton union of disks `unionDisk {i}` is `disk i`. -/
@[simp] lemma unionDisk_singleton {n : ℕ} (i : Fin n) :
    unionDisk ({i} : Finset (Fin n)) = disk i := by
  ext p; simp only [mem_unionDisk_iff, Finset.mem_singleton, exists_eq_left, mem_disk_iff]

/-- Union of disks distributes over `Finset` union. -/
lemma unionDisk_union {n : ℕ} (I J : Finset (Fin n)) :
    unionDisk (I ∪ J) = unionDisk I ∪ unionDisk J := by
  ext p
  simp only [mem_unionDisk_iff, Finset.mem_union, Set.mem_union]
  exact ⟨fun ⟨i, hi, hip⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hip⟩) (fun h ↦ Or.inr ⟨i, h, hip⟩),
    fun h ↦ h.elim (fun ⟨i, h, hip⟩ ↦ ⟨i, Or.inl h, hip⟩) (fun ⟨i, h, hip⟩ ↦ ⟨i, Or.inr h, hip⟩)⟩

/-- The union of all disks covers `Set.univ : Set (Atom n)`. -/
lemma unionDisk_univ {n : ℕ} : unionDisk (Finset.univ : Finset (Fin n)) = Set.univ := by
  ext p
  simp only [mem_unionDisk_iff, Finset.mem_univ, true_and, Set.mem_univ, iff_true]
  exact p.nonempty

/-- General-position characterization of an atom `p_I` by intersecting disks `i ∈ I` and
excluding disks `j ∈ univ \ I`. -/
theorem iInter_sdiff_iUnion_disk_eq_singleton {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) :
    (⋂ i ∈ I, disk i) \ (⋃ j ∈ Finset.univ \ I, disk j) = {⟨I, hI⟩} := by
  ext p
  simp only [Set.mem_sdiff, Set.mem_iInter, mem_disk_iff, Set.mem_iUnion, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_exists, Set.mem_singleton_iff]
  refine ⟨fun ⟨hsub, hnot⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun i hi ↦ hi, fun j hj h ↦ hj h⟩⟩
  ext i
  exact ⟨fun hi ↦ Classical.byContradiction fun hni ↦ hnot i hni hi, hsub i⟩

end Atoms

section GroupValuedMeasure

variable {Ω G : Type*}

/-- A `G`-valued finitely additive set function on `Set Ω`. -/
def IsGroupValuedMeasure [AddCommMonoid G] (μ : Set Ω → G) : Prop :=
  ∀ ⦃A B : Set Ω⦄, Disjoint A B → μ (A ∪ B) = μ A + μ B

/-- Definitional equality for `IsGroupValuedMeasure`. -/
lemma isGroupValuedMeasure_def [AddCommMonoid G] (μ : Set Ω → G) :
    IsGroupValuedMeasure μ = ∀ ⦃A B : Set Ω⦄, Disjoint A B → μ (A ∪ B) = μ A + μ B := rfl

/-- Characterization of `IsGroupValuedMeasure`. -/
@[simp, grind =] lemma isGroupValuedMeasure_iff [AddCommMonoid G] {μ : Set Ω → G} :
    IsGroupValuedMeasure μ ↔ ∀ ⦃A B : Set Ω⦄, Disjoint A B → μ (A ∪ B) = μ A + μ B := Iff.rfl

/-- Any group-valued measure assigns `0` to `∅`. -/
theorem IsGroupValuedMeasure.empty [AddCommGroup G] {μ : Set Ω → G}
    (hμ : IsGroupValuedMeasure μ) : μ ∅ = 0 := by
  have h := hμ (Set.empty_disjoint (∅ : Set Ω))
  rw [Set.empty_union] at h
  exact (add_left_cancel (a := μ ∅) (by rw [add_zero]; exact h)).symm

/-- Set-difference additivity `μ (A \ B) = μ A - μ B` when `B ⊆ A`. -/
theorem IsGroupValuedMeasure.sdiff [AddCommGroup G] {μ : Set Ω → G}
    (hμ : IsGroupValuedMeasure μ) {A B : Set Ω} (hBA : B ⊆ A) :
    μ (A \ B) = μ A - μ B := by
  have h := hμ (disjoint_sdiff_self_right : Disjoint B (A \ B))
  rw [Set.union_sdiff_cancel hBA] at h
  exact eq_sub_of_add_eq' h.symm

/-- Finite disjoint union additivity of a group-valued measure. -/
theorem IsGroupValuedMeasure.finset_biUnion {ι : Type*} [AddCommGroup G] {μ : Set Ω → G}
    (hμ : IsGroupValuedMeasure μ) (s : Finset ι) (f : ι → Set Ω)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Finset.sum_empty, hμ.empty]
  | @insert i s hi ih =>
    have hdisj_i : Disjoint (f i) (⋃ j ∈ s, f j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (ne_of_mem_of_not_mem hj hi).symm
    have hsub : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i s))
    rw [Finset.set_biUnion_insert, hμ hdisj_i, ih hsub, Finset.sum_insert hi]

/-- On a finite carrier `Ω`, every group-valued measure is the sum of its singleton values. -/
theorem IsGroupValuedMeasure.eq_sum_singletons [Finite Ω] [AddCommGroup G]
    {μ : Set Ω → G} (hμ : IsGroupValuedMeasure μ) (A : Set Ω) :
    μ A = ∑ p ∈ (Set.toFinite A).toFinset, μ {p} := by
  have hA : (⋃ p ∈ (Set.toFinite A).toFinset, ({p} : Set Ω)) = A := by
    ext q
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_singleton_iff, exists_prop,
      exists_eq_right']
  have hdisj : ((Set.toFinite A).toFinset : Set Ω).PairwiseDisjoint (fun p ↦ ({p} : Set Ω)) :=
    fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq
  conv_lhs => rw [← hA]
  exact hμ.finset_biUnion _ _ hdisj

/-- Two group-valued measures on a finite carrier `Ω` agreeing on singletons are equal. -/
theorem IsGroupValuedMeasure.eq_of_singleton_eq [Finite Ω] [AddCommGroup G]
    {μ₁ μ₂ : Set Ω → G} (h₁ : IsGroupValuedMeasure μ₁) (h₂ : IsGroupValuedMeasure μ₂)
    (hsing : ∀ p : Ω, μ₁ {p} = μ₂ {p}) : μ₁ = μ₂ := by
  ext A
  rw [h₁.eq_sum_singletons A, h₂.eq_sum_singletons A]
  exact Finset.sum_congr rfl fun p _ ↦ hsing p

end GroupValuedMeasure

section Combinatorics

private lemma neg_one_pow_sub_eq_mul {a b : ℕ} (hab : a ≤ b) :
    (-1 : ℤ) ^ (b - a) = (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by
  have hsq : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ (b - a)
      = (-1 : ℤ) ^ (b - a) * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) := by rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ (b - a) * (-1 : ℤ) ^ a) * (-1 : ℤ) ^ a := by ring
    _ = (-1 : ℤ) ^ ((b - a) + a) * (-1 : ℤ) ^ a := by rw [pow_add]
    _ = (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by rw [Nat.sub_add_cancel hab]

/-- Alternating sum over the interval `[L, I]` of subsets `L ⊆ K ⊆ I`:
`∑_{L ⊆ K ⊆ I} (-1)^{|K|} = (-1)^{|L|} · 1_{I = L}`. -/
theorem sum_neg_one_pow_card_Icc {α : Type*} [DecidableEq α] {L I : Finset α} (hLI : L ⊆ I) :
    ∑ K ∈ I.powerset.filter (L ⊆ ·), (-1 : ℤ) ^ K.card =
      if I = L then (-1 : ℤ) ^ L.card else 0 := by
  have hbij :
      ∑ K ∈ I.powerset.filter (L ⊆ ·), (-1 : ℤ) ^ K.card =
        ∑ S ∈ (I \ L).powerset, (-1 : ℤ) ^ (L.card + S.card) := by
    refine (Finset.sum_bij (fun S _ ↦ L ∪ S) ?_ ?_ ?_ ?_).symm
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hLI ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset),
        Finset.subset_union_left⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hD₁ : Disjoint L S₁ :=
        disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hS₁)
      have hD₂ : Disjoint L S₂ :=
        disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hS₂)
      rw [← Finset.union_sdiff_cancel_left hD₁, hEq, Finset.union_sdiff_cancel_left hD₂]
    · intro K hK
      rw [Finset.mem_filter, Finset.mem_powerset] at hK
      exact ⟨K \ L, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hK.1 Finset.Subset.rfl),
        Finset.union_sdiff_of_subset hK.2⟩
    · intro S hS
      rw [Finset.card_union_of_disjoint
        (disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hS))]
  have hmul :
      ∑ S ∈ (I \ L).powerset, (-1 : ℤ) ^ (L.card + S.card) =
        (-1 : ℤ) ^ L.card * ∑ S ∈ (I \ L).powerset, (-1 : ℤ) ^ S.card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ pow_add (-1 : ℤ) L.card S.card
  rw [hbij, hmul, Finset.sum_powerset_neg_one_pow_card]
  have heq : (I \ L = ∅) ↔ I = L := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm h hLI, fun h ↦ h ▸ Finset.Subset.rfl⟩
  by_cases h : I = L
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h, mul_zero]

private lemma sum_neg_one_pow_card_sub_Icc {α : Type*} [DecidableEq α] {K M₀ : Finset α}
    (hKM : K ⊆ M₀) :
    ∑ I ∈ M₀.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card) =
      if K = M₀ then 1 else 0 := by
  have hcongr :
      ∑ I ∈ M₀.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card) =
        (-1 : ℤ) ^ K.card * ∑ I ∈ M₀.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ I.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [neg_one_pow_sub_eq_mul (Finset.card_le_card (Finset.mem_filter.mp hI).2), mul_comm]
  rw [hcongr, sum_neg_one_pow_card_Icc hKM]
  by_cases h : M₀ = K
  · rw [ite_eq_left h, ite_eq_left h.symm, ← pow_add, ← two_mul, pow_mul]; norm_num
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

end Combinatorics

section HuMeasureBase

variable {n : ℕ} {M G : Type*} [CommMonoid M] [AddCommGroup G]

/-- Möbius-inversion atom weight on `I : Finset (Fin n)` used to construct `huMeasure`. -/
def huAtomVal (F : M → G) (X : Fin n → M) (I : Finset (Fin n)) : G :=
  ∑ K ∈ I.powerset,
    (-1 : ℤ) ^ (I.card - K.card) •
      (F (finsetProd X Finset.univ) - F (finsetProd X (Finset.univ \ K)))

/-- Definitional equality for `huAtomVal`. -/
lemma huAtomVal_def (F : M → G) (X : Fin n → M) (I : Finset (Fin n)) :
    huAtomVal F X I = ∑ K ∈ I.powerset,
      (-1 : ℤ) ^ (I.card - K.card) •
        (F (finsetProd X Finset.univ) - F (finsetProd X (Finset.univ \ K))) := rfl

/-- Constructive `G`-valued Hu measure on `Set (Atom n)`. -/
noncomputable def huMeasure (F : M → G) (X : Fin n → M) (A : Set (Atom n)) : G :=
  ∑ p ∈ (Set.toFinite A).toFinset, huAtomVal F X p.supp

/-- Definitional equality for `huMeasure`. -/
lemma huMeasure_def (F : M → G) (X : Fin n → M) (A : Set (Atom n)) :
    huMeasure F X A = ∑ p ∈ (Set.toFinite A).toFinset, huAtomVal F X p.supp := rfl

/-- `huMeasure F X` evaluates to `0` on `∅`. -/
@[simp] lemma huMeasure_empty (F : M → G) (X : Fin n → M) : huMeasure F X ∅ = 0 := by
  rw [huMeasure_def, Set.Finite.toFinset_empty, Finset.sum_empty]

/-- `huMeasure F X` on a singleton `{p}` equals `huAtomVal F X p.supp`. -/
@[simp] lemma huMeasure_singleton (F : M → G) (X : Fin n → M) (p : Atom n) :
    huMeasure F X {p} = huAtomVal F X p.supp := by
  rw [huMeasure_def, Set.Finite.toFinset_singleton, Finset.sum_singleton]

/-- `huMeasure F X` is a `G`-valued measure. -/
theorem huMeasure_isGroupValuedMeasure (F : M → G) (X : Fin n → M) :
    IsGroupValuedMeasure (huMeasure F X) := by
  intro A B hAB
  rw [huMeasure_def, huMeasure_def, huMeasure_def,
    Set.Finite.toFinset_union (Set.toFinite A) (Set.toFinite B) (Set.toFinite (A ∪ B))]
  refine Finset.sum_union (Finset.disjoint_left.mpr fun p hpA hpB ↦ ?_)
  exact Set.disjoint_left.mp hAB
    ((Set.toFinite A).mem_toFinset.mp hpA) ((Set.toFinite B).mem_toFinset.mp hpB)

/-- Every `huMeasure F X A` equals the sum of its singleton atom values over `p ∈ A`. -/
theorem huMeasure_eq_sum_atoms (F : M → G) (X : Fin n → M) (A : Set (Atom n)) :
    huMeasure F X A = ∑ p ∈ (Set.toFinite A).toFinset, huMeasure F X {p} :=
  (huMeasure_isGroupValuedMeasure F X).eq_sum_singletons A

end HuMeasureBase

section HuMeasure

variable {n : ℕ} {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

private lemma sum_zsmul_eq {ι : Type*} (s : Finset ι) (c : ι → ℤ) (g : G) :
    ∑ i ∈ s, c i • g = (∑ i ∈ s, c i) • g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_zsmul]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, ih, add_zsmul]

private lemma ite_one_zero_zsmul (P : Prop) [Decidable P] (g : G) :
    (if P then (1 : ℤ) else 0) • g = if P then g else 0 := by
  split_ifs <;> simp only [one_zsmul, zero_zsmul]

private lemma huMeasure_eq_iterCR_base {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (J L : Finset (Fin n)) :
    huMeasure F X (unionDisk L \ unionDisk J) = finsetProd X J • F (finsetProd X L) := by
  let M₀ : Finset (Fin n) := Finset.univ \ J
  let L' : Finset (Fin n) := L \ J
  let g : Finset (Fin n) → G := fun K ↦
    F (finsetProd X Finset.univ) - F (finsetProd X (Finset.univ \ K))
  let Fset : Finset (Finset (Fin n)) := M₀.powerset.filter (fun I ↦ ¬ Disjoint I L')
  have hsupp : (Set.toFinite (unionDisk L \ unionDisk J)).toFinset.image Atom.supp = Fset := by
    ext I
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_sdiff, mem_unionDisk_iff,
      not_exists, not_and, Fset, Finset.mem_filter, Finset.mem_powerset, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨p, ⟨⟨i, hiL, hip⟩, hnotJ⟩, rfl⟩
      exact ⟨fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjJ ↦ hnotJ j hjJ hj⟩,
        i, hip, Finset.mem_sdiff.mpr ⟨hiL, fun hiJ ↦ hnotJ i hiJ hip⟩⟩
    · rintro ⟨hIM, i, hiI, hiL'⟩
      refine ⟨⟨I, ⟨i, hiI⟩⟩, ⟨⟨i, (Finset.mem_sdiff.mp hiL').1, hiI⟩, fun j hjJ hjI ↦ ?_⟩, rfl⟩
      exact (Finset.mem_sdiff.mp (hIM hjI)).2 hjJ
  have hsum_finset : huMeasure F X (unionDisk L \ unionDisk J) = ∑ I ∈ Fset, huAtomVal F X I := by
    rw [huMeasure_def, ← hsupp, Finset.sum_image (fun p _ q _ hpq ↦ Atom.ext hpq)]
  have hswap : (∑ I ∈ Fset, huAtomVal F X I) =
      ∑ K ∈ M₀.powerset, (∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card)) • g K := by
    have hsplit : ∀ I ∈ Fset, huAtomVal F X I =
        ∑ K ∈ M₀.powerset, if K ⊆ I then (-1 : ℤ) ^ (I.card - K.card) • g K else 0 := by
      intro I hI
      have hIM : I ⊆ M₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      rw [huAtomVal_def, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun K _ ↦ rfl
      ext K; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun hKI ↦ ⟨hKI.trans hIM, hKI⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.sum_filter, sum_zsmul_eq]
  have hcoeff : ∀ K ∈ M₀.powerset,
      ∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card) =
        (if K = M₀ then (1 : ℤ) else 0) - (if K = M₀ \ L' then (1 : ℤ) else 0) := by
    intro K hKM
    have hKM' : K ⊆ M₀ := Finset.mem_powerset.mp hKM
    by_cases hdisj : Disjoint K L'
    · have hpart : M₀.powerset.filter (K ⊆ ·) =
          Fset.filter (K ⊆ ·) ∪ (M₀ \ L').powerset.filter (K ⊆ ·) := by
        ext I; simp only [Fset, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_sdiff]; tauto
      have hdisj_part : Disjoint (Fset.filter (K ⊆ ·)) ((M₀ \ L').powerset.filter (K ⊆ ·)) := by
        rw [Finset.disjoint_left]; intro I hI₁ hI₂
        simp only [Fset, Finset.mem_filter, Finset.mem_powerset] at hI₁ hI₂
        exact hI₁.1.2 (Finset.subset_sdiff.mp hI₂.1).2
      have hsum_all := sum_neg_one_pow_card_sub_Icc hKM'
      have hsum_sub := sum_neg_one_pow_card_sub_Icc (Finset.subset_sdiff.mpr ⟨hKM', hdisj⟩)
      rw [hpart, Finset.sum_union hdisj_part] at hsum_all
      omega
    · have hsub_eq : Fset.filter (K ⊆ ·) = M₀.powerset.filter (K ⊆ ·) := by
        ext I; simp only [Fset, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
          fun ⟨hIM, hKI⟩ ↦ ⟨⟨hIM, fun hd ↦ hdisj (hd.mono_left hKI)⟩, hKI⟩⟩
      have hne : K ≠ M₀ \ L' := fun hEq ↦ hdisj (hEq ▸ disjoint_sdiff_self_left)
      rw [hsub_eq, sum_neg_one_pow_card_sub_Icc hKM', ite_eq_right hne, sub_zero]
  have hcollapse :
      ∑ K ∈ M₀.powerset, (∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card)) • g K =
        g M₀ - g (M₀ \ L') := by
    have hrewrite : ∀ K ∈ M₀.powerset,
        (∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card)) • g K =
          (if K = M₀ then g K else 0) - (if K = M₀ \ L' then g K else 0) := fun K hK ↦ by
      rw [hcoeff K hK, sub_zsmul, ite_one_zero_zsmul, ite_one_zero_zsmul, sub_eq_add_neg]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' M₀.powerset M₀ g, Finset.sum_ite_eq' M₀.powerset (M₀ \ L') g,
      ite_eq_left (Finset.mem_powerset.mpr Finset.Subset.rfl),
      ite_eq_left (Finset.mem_powerset.mpr Finset.sdiff_subset)]
  have hsdiff₁ : Finset.univ \ M₀ = J := by
    ext i; simp only [M₀, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have hsdiff₂ : Finset.univ \ (M₀ \ L') = J ∪ L := by
    ext i; simp only [M₀, L', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  rw [hsum_finset, hswap, hcollapse]
  simp only [g, hsdiff₁, hsdiff₂]
  rw [sub_sub_sub_cancel_left, finsetProd_union hidem, hF.apply, add_sub_cancel_left]

/-- Generalized Hu theorem (`thm:hu_kuo_ting_generalized`): on `⋂ k, unionDisk (L k) \ unionDisk J`,
`huMeasure F X` evaluates to `finsetProd X J • iterCR F (fun k ↦ finsetProd X (L k))`. -/
theorem huMeasure_eq_iterCR {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (J : Finset (Fin n)) :
    ∀ {q : ℕ} (L : Fin (q + 1) → Finset (Fin n)),
      huMeasure F X ((⋂ k, unionDisk (L k)) \ unionDisk J) =
        finsetProd X J • iterCR F (fun k ↦ finsetProd X (L k))
  | 0, L => by
    have hinter : (⋂ k : Fin 1, unionDisk (L k)) = unionDisk (L 0) := by
      ext p; simp only [Set.mem_iInter, Fin.forall_fin_one]
    rw [hinter, iterCR_zero]
    exact huMeasure_eq_iterCR_base hF hidem X J (L 0)
  | q + 1, L => by
    have ih₁ := huMeasure_eq_iterCR hF hidem X J (fun k : Fin (q + 1) ↦ L k.castSucc)
    have ih₂ := huMeasure_eq_iterCR hF hidem X (J ∪ L (Fin.last (q + 1)))
      (fun k : Fin (q + 1) ↦ L k.castSucc)
    let U : Set (Atom n) := (⋂ k : Fin (q + 1), unionDisk (L k.castSucc)) \ unionDisk J
    let V : Set (Atom n) := unionDisk (L (Fin.last (q + 1)))
    have hUV : U ∩ V = (⋂ k : Fin (q + 2), unionDisk (L k)) \ unionDisk J := by
      ext p; simp only [U, V, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iInter,
        Fin.forall_fin_succ']; tauto
    have hUdiff : U \ (U ∩ V) = (⋂ k : Fin (q + 1), unionDisk (L k.castSucc)) \
        unionDisk (J ∪ L (Fin.last (q + 1))) := by
      ext p; simp only [U, V, Set.mem_sdiff, Set.mem_inter_iff, unionDisk_union,
        Set.mem_union]; tauto
    have hsdiff := (huMeasure_isGroupValuedMeasure F X).sdiff (Set.inter_subset_left : U ∩ V ⊆ U)
    rw [hUdiff, ih₁, ih₂] at hsdiff
    have hUV_eq : huMeasure F X (U ∩ V) =
        finsetProd X J • iterCR F (fun k ↦ finsetProd X (L k.castSucc)) -
          finsetProd X (J ∪ L (Fin.last (q + 1))) •
            iterCR F (fun k ↦ finsetProd X (L k.castSucc)) := by
      rw [hsdiff, sub_sub_cancel]
    rw [← hUV, hUV_eq, iterCR_succ, finsetProd_union hidem, mul_smul, smul_sub]
    rfl

/-- Existential statement of the Generalized Hu Theorem (`thm:hu_kuo_ting_generalized`). -/
theorem hu_kuo_ting_generalized {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) :
    ∃ μ : Set (Atom n) → G, IsGroupValuedMeasure μ ∧
      ∀ (J : Finset (Fin n)) {q : ℕ} (L : Fin (q + 1) → Finset (Fin n)),
        finsetProd X J • iterCR F (fun k ↦ finsetProd X (L k)) =
          μ ((⋂ k, unionDisk (L k)) \ unionDisk J) :=
  ⟨huMeasure F X, huMeasure_isGroupValuedMeasure F X,
    fun J _ L ↦ (huMeasure_eq_iterCR hF hidem X J L).symm⟩

private def atomSingletonL (I : Finset (Fin n)) (hI : I.Nonempty) :
    Fin ((I.card - 1) + 1) → Finset (Fin n) :=
  fun k ↦ {(I.orderIsoOfFin (Nat.sub_add_cancel hI.card_pos).symm k).1}

private lemma iInter_atomSingletonL_eq (I : Finset (Fin n)) (hI : I.Nonempty) :
    (⋂ k, unionDisk (atomSingletonL I hI k)) = ⋂ i ∈ I, disk i := by
  let he := I.orderIsoOfFin (Nat.sub_add_cancel hI.card_pos).symm
  ext q
  simp only [atomSingletonL, unionDisk_singleton, Set.mem_iInter, mem_disk_iff]
  refine ⟨fun h i hi ↦ ?_, fun h k ↦ h _ (he k).2⟩
  have hq := h (he.symm ⟨i, hi⟩)
  rwa [he.apply_symm_apply] at hq

private lemma iInter_atomSingletonL_sdiff (p : Atom n) :
    (⋂ k, unionDisk (atomSingletonL p.supp p.nonempty k)) \
      unionDisk (Finset.univ \ p.supp) = {p} := by
  rw [iInter_atomSingletonL_eq p.supp p.nonempty, unionDisk_def,
    iInter_sdiff_iUnion_disk_eq_singleton p.supp p.nonempty]

private lemma finsetProd_atomSingletonL (X : Fin n → M) (I : Finset (Fin n)) (hI : I.Nonempty) :
    (fun k ↦ finsetProd X (atomSingletonL I hI k)) =
      fun k ↦ X (I.orderIsoOfFin (Nat.sub_add_cancel hI.card_pos).symm k) := by
  ext k; exact finsetProd_singleton X _

/-- Every atom value `huMeasure F X {p}` equals `X_{[n] \ p.supp} • F (;_{i ∈ p.supp} X_i)`
(`lem:how_atoms_look_like`). -/
theorem huMeasure_singleton_atom {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (p : Atom n) :
    huMeasure F X {p} =
      finsetProd X (Finset.univ \ p.supp) • finsetIterCR F X p.supp p.nonempty := by
  rw [← iInter_atomSingletonL_sdiff p,
    huMeasure_eq_iterCR hF hidem X (Finset.univ \ p.supp) (atomSingletonL p.supp p.nonempty),
    finsetProd_atomSingletonL, finsetIterCR_def]

/-- Uniqueness of the `G`-valued measure satisfying the generalized Hu theorem identity. -/
theorem huMeasure_unique {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M)
    {μ : Set (Atom n) → G} (hμ : IsGroupValuedMeasure μ)
    (hμ_eq : ∀ (J : Finset (Fin n)) {q : ℕ} (L : Fin (q + 1) → Finset (Fin n)),
      finsetProd X J • iterCR F (fun k ↦ finsetProd X (L k)) =
        μ ((⋂ k, unionDisk (L k)) \ unionDisk J)) :
    μ = huMeasure F X := by
  refine hμ.eq_of_singleton_eq (huMeasure_isGroupValuedMeasure F X) fun p ↦ ?_
  have h1 := hμ_eq (Finset.univ \ p.supp) (atomSingletonL p.supp p.nonempty)
  have h2 := (huMeasure_eq_iterCR hF hidem X (Finset.univ \ p.supp)
    (atomSingletonL p.supp p.nonempty)).symm
  rw [iInter_atomSingletonL_sdiff p] at h1 h2
  exact h1.symm.trans h2

end HuMeasure

section SubsetDetermination

variable {n : ℕ} {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Conditioning annihilation on atoms (`lem:atoms_annihilated`):
`X_{[n] \ K} • huMeasure F X {p}` equals `huMeasure F X {p}` if `p.supp ⊆ K` and `0` otherwise. -/
theorem smul_huMeasure_singleton_atom {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (K : Finset (Fin n)) (p : Atom n) :
    finsetProd X (Finset.univ \ K) • huMeasure F X {p} =
      if p.supp ⊆ K then huMeasure F X {p} else 0 := by
  nth_rw 1 [huMeasure_singleton_atom hF hidem X p]
  rw [← mul_smul, ← finsetProd_union hidem]
  have hunion : (Finset.univ \ K) ∪ (Finset.univ \ p.supp) = Finset.univ \ (p.supp ∩ K) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_inter,
      true_and]; tauto
  rw [hunion]
  by_cases hsub : p.supp ⊆ K
  · rw [ite_eq_left hsub, Finset.inter_eq_left.mpr hsub, huMeasure_singleton_atom hF hidem X p]
  · rw [ite_eq_right hsub]
    obtain ⟨l, hlL, hlK⟩ := Finset.not_subset.mp hsub
    have hl_mem : l ∈ Finset.univ \ (p.supp ∩ K) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, fun h ↦ hlK (Finset.mem_inter.mp h).2⟩
    let Y : Finset (Fin n) := (Finset.univ \ (p.supp ∩ K)).erase l
    have hsplit : Finset.univ \ (p.supp ∩ K) = insert l Y := (Finset.insert_erase hl_mem).symm
    rw [hsplit, finsetProd_insert X (Finset.notMem_erase l _), mul_comm, mul_smul]
    have hL_empty : (⋂ k, unionDisk (atomSingletonL p.supp p.nonempty k)) \ unionDisk {l} = ∅ := by
      rw [iInter_atomSingletonL_eq p.supp p.nonempty, unionDisk_singleton]
      ext q; simp only [Set.mem_sdiff, Set.mem_iInter, mem_disk_iff, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      exact fun hq ↦ hq l hlL
    have hzero : X l • finsetIterCR F X p.supp p.nonempty = 0 := by
      rw [finsetIterCR_def, ← finsetProd_atomSingletonL X p.supp p.nonempty,
        ← finsetProd_singleton X l,
        ← huMeasure_eq_iterCR hF hidem X {l} (atomSingletonL p.supp p.nonempty),
        hL_empty, huMeasure_empty]
    rw [hzero, smul_zero]

private lemma sum_neg_one_pow_sdiff_Icc {p q : Atom n} :
    (∑ K ∈ p.supp.powerset.filter (q.supp ⊆ ·), (-1 : ℤ) ^ (p.supp.card - K.card)) =
      if q = p then 1 else 0 := by
  by_cases hsub : q.supp ⊆ p.supp
  · have hcongr :
        ∑ K ∈ p.supp.powerset.filter (q.supp ⊆ ·), (-1 : ℤ) ^ (p.supp.card - K.card) =
          (-1 : ℤ) ^ p.supp.card *
            ∑ K ∈ p.supp.powerset.filter (q.supp ⊆ ·), (-1 : ℤ) ^ K.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      exact neg_one_pow_sub_eq_mul (Finset.card_le_card (Finset.mem_powerset.mp
        (Finset.mem_filter.mp hK).1))
    rw [hcongr, sum_neg_one_pow_card_Icc hsub]
    by_cases hqp : q = p
    · rw [ite_eq_left hqp, ite_eq_left (congrArg Atom.supp hqp).symm, hqp, ← pow_add,
        ← two_mul, pow_mul]; norm_num
    · have hne : p.supp ≠ q.supp := fun heq ↦ hqp (Atom.ext heq.symm)
      rw [ite_eq_right hqp, ite_eq_right hne, mul_zero]
  · have hempty : p.supp.powerset.filter (q.supp ⊆ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun K hK hqK ↦ hsub (hqK.trans (Finset.mem_powerset.mp hK))
    have hne : q ≠ p := fun hqp ↦ hsub (hqp ▸ Finset.Subset.rfl)
    rw [hempty, Finset.sum_empty, ite_eq_right hne]

/-- Subset determination inversion formula (`thm:subset_determination`): for `p ∈ A`,
`huMeasure F X {p}` equals the alternating sum of `X_{[n] \ K} • huMeasure F X A`
over `K ⊆ p.supp`. -/
theorem huMeasure_atom_eq_sum_sub {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M)
    {A : Set (Atom n)} {p : Atom n} (hp : p ∈ A) :
    huMeasure F X {p} =
      ∑ K ∈ p.supp.powerset,
        (-1 : ℤ) ^ (p.supp.card - K.card) •
          (finsetProd X (Finset.univ \ K) • huMeasure F X A) := by
  have hexp : ∀ K ∈ p.supp.powerset,
      (-1 : ℤ) ^ (p.supp.card - K.card) • (finsetProd X (Finset.univ \ K) • huMeasure F X A) =
        ∑ q ∈ (Set.toFinite A).toFinset,
          (-1 : ℤ) ^ (p.supp.card - K.card) •
            (finsetProd X (Finset.univ \ K) • huMeasure F X {q}) := fun K _ ↦ by
    rw [huMeasure_eq_sum_atoms F X A, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ q ∈ (Set.toFinite A).toFinset,
      (∑ K ∈ p.supp.powerset,
          (-1 : ℤ) ^ (p.supp.card - K.card) •
            (finsetProd X (Finset.univ \ K) • huMeasure F X {q})) =
        if q = p then huMeasure F X {p} else 0 := fun q _ ↦ by
    have hsmul : ∀ K ∈ p.supp.powerset,
        (-1 : ℤ) ^ (p.supp.card - K.card) •
            (finsetProd X (Finset.univ \ K) • huMeasure F X {q}) =
          if q.supp ⊆ K then (-1 : ℤ) ^ (p.supp.card - K.card) • huMeasure F X {q} else 0 := by
      intro K _
      rw [smul_huMeasure_singleton_atom hF hidem X K q]
      split_ifs <;> simp only [zsmul_zero]
    rw [Finset.sum_congr rfl hsmul, ← Finset.sum_filter, sum_zsmul_eq,
      sum_neg_one_pow_sdiff_Icc]
    split_ifs with hqp
    · rw [one_zsmul, hqp]
    · rw [zero_zsmul]
  rw [Finset.sum_congr rfl hinner,
    Finset.sum_ite_eq' (Set.toFinite A).toFinset p (fun _ ↦ huMeasure F X {p}),
    ite_eq_left ((Set.toFinite A).mem_toFinset.mpr hp)]

/-- Subset determination (`thm:subset_determination`): if `huMeasure F X A = 0`, then every atom
in `A` has measure `0`, and every subset `B ⊆ A` has measure `0`. -/
theorem subset_determination {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) {A : Set (Atom n)}
    (hA : huMeasure F X A = 0) :
    (∀ p ∈ A, huMeasure F X {p} = 0) ∧ (∀ B ⊆ A, huMeasure F X B = 0) := by
  have hatoms : ∀ p ∈ A, huMeasure F X {p} = 0 := by
    intro p hp
    rw [huMeasure_atom_eq_sum_sub hF hidem X hp, hA]
    simp only [smul_zero, Finset.sum_const_zero]
  refine ⟨hatoms, fun B hBA ↦ ?_⟩
  rw [huMeasure_eq_sum_atoms F X B]
  exact Finset.sum_eq_zero fun p hp ↦ hatoms p (hBA ((Set.toFinite B).mem_toFinset.mp hp))

/-- Vanishing of `huMeasure F X B` for any subset `B ⊆ A` when `huMeasure F X A = 0`. -/
theorem subset_determination_eq_zero {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) {A B : Set (Atom n)}
    (hA : huMeasure F X A = 0) (hBA : B ⊆ A) : huMeasure F X B = 0 :=
  (subset_determination hF hidem X hA).2 B hBA

end SubsetDetermination

end Papers.arxiv_2407_02134
