module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BooleanChainSum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Part I: Permutation Encoding and Permutahedron Facets

Formalizes the first half of Part I of Kolomatskaia, *You Wouldn't Permutahedron*
(`arXiv:2407.10891`): the Lehmer-style permutation encoding bijection and the combinatorial theory
of permutahedron facets modeled on `BooleanChain.IsOrderedPartition`, including pullback
restrictions and discrete/in-group extensions. All theorems are proved under standard Lean axioms.

## Main declarations

* `permInsertZero`, `permRemoveZero`, `permLetter`, `permEncode`, `permDecode`,
  `permEncodingEquiv`: bijection `Equiv.Perm (Fin n) ≃ ((k : Fin n) → Fin (k.val + 1))`.
* `PermFacet`: ordered set partitions of `Fin (n + 1)` (facets of the `(n + 1)`-permutahedron).
* `PermFacet.uniqueZero`, `PermFacet.top`, `PermFacet.dim`, `PermFacet.blockIdx`: canonical
  facets, dimension, and block membership index.
* `PermFacet.pullBlock`, `PermFacet.succBlock`, `PermFacet.pullFacet`, `PermFacet.restrictPred`,
  `PermFacet.embedLast`, `PermFacet.restrictLast`: functorial pullback and suffix restriction.
* `PermFacet.insertDiscrete`, `PermFacet.insertIntoGroup`,
  `PermFacet.eq_insertDiscrete_or_insertIntoGroup`: exhaustive extension classification.

## Source correspondence

* Part I (`main.tex`, lines 361–369): `permEncode`, `permDecode`, `permEncodingEquiv`.
* Part I (`main.tex`, lines 371–387, 456–458): `PermFacet`, `restrictPred`, `restrictLast`,
  `insertDiscrete`, `insertIntoGroup`, `eq_insertDiscrete_or_insertIntoGroup`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public section

/-- Cardinality of a filtered `Fin (n + 1)` predicate when `0` is excluded. -/
theorem card_filter_fin_succ {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P]
    (h0 : ¬ P 0) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun y : Fin n ↦ P y.succ).card := by
  refine Finset.card_bij (fun x hx ↦ x.pred fun h ↦ h0 (h ▸ (Finset.mem_filter.1 hx).2)) ?_ ?_ ?_
  · intro x hx
    have hne : x ≠ 0 := fun h ↦ h0 (h ▸ (Finset.mem_filter.1 hx).2)
    simpa [Fin.succ_pred x hne] using (Finset.mem_filter.1 hx).2
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 : x₁ ≠ 0 := fun h0' ↦ h0 (h0' ▸ (Finset.mem_filter.1 hx₁).2)
    have h2 : x₂ ≠ 0 := fun h0' ↦ h0 (h0' ▸ (Finset.mem_filter.1 hx₂).2)
    rw [← Fin.succ_pred x₁ h1, ← Fin.succ_pred x₂ h2, h]
  · intro y hy
    exact ⟨y.succ, by simpa using hy, Fin.pred_succ y⟩

/-- Number of elements of `Fin n` strictly greater than `a`. -/
theorem card_filter_lt_fin (n : ℕ) (a : Fin n) :
    (Finset.univ.filter fun x : Fin n ↦ a < x).card = n - 1 - a.val := by
  have hbij : (Finset.univ.filter fun x : Fin n ↦ a < x).card = (Finset.Ioo a.val n).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      have hlt : a.val < x.val := (Finset.mem_filter.1 hx).2
      exact Finset.mem_Ioo.2 ⟨hlt, x.isLt⟩
    · intro x₁ _ x₂ _ h; exact Fin.ext h
    · intro m hm
      rcases Finset.mem_Ioo.1 hm with ⟨h1, h2⟩
      exact ⟨⟨m, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [hbij, Nat.card_Ioo]; omega

/-! ### Section 1: Permutation Encoding Bijection -/

section PermEncoding

/-- Order-preserving insertion of letter `0` at position `p` into a permutation on `Fin n`. -/
def permInsertZero {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := p.succAboveCases 0 fun q ↦ (σ q).succ
  invFun := Fin.cases p fun x ↦ p.succAbove (σ.symm x)
  left_inv q := p.succAboveCases (by simp) (fun r ↦ by simp) q
  right_inv x := Fin.cases (by simp) (fun y ↦ by simp) x

@[simp] theorem permInsertZero_self {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    permInsertZero p σ p = 0 := by
  dsimp only [permInsertZero, Equiv.coe_fn_mk]; simp

@[simp] theorem permInsertZero_succAbove {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (q : Fin n) : permInsertZero p σ (p.succAbove q) = (σ q).succ := by
  dsimp only [permInsertZero, Equiv.coe_fn_mk]; simp

@[simp] theorem permInsertZero_symm_zero {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (permInsertZero p σ).symm 0 = p := by
  dsimp only [permInsertZero, Equiv.coe_fn_symm_mk]; simp

@[simp] theorem permInsertZero_symm_succ {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (x : Fin n) : (permInsertZero p σ).symm x.succ = p.succAbove (σ.symm x) := by
  dsimp only [permInsertZero, Equiv.coe_fn_symm_mk]; simp

/-- Order-preserving deletion of letter `0` from a permutation on `Fin (n + 1)`. -/
def permRemoveZero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) where
  toFun q := (σ ((σ.symm 0).succAbove q)).pred fun h ↦
    Fin.succAbove_ne (σ.symm 0) q (σ.injective (by simpa using h))
  invFun x := (finSuccAboveEquiv (σ.symm 0)).symm
    ⟨σ.symm x.succ, fun h ↦ Fin.succ_ne_zero x (σ.symm.injective h)⟩
  left_inv q := by
    apply (finSuccAboveEquiv (σ.symm 0)).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, Fin.succ_pred,
      Equiv.symm_apply_apply]
  right_inv x := by
    have h := congrArg Subtype.val ((finSuccAboveEquiv (σ.symm 0)).apply_symm_apply
      ⟨σ.symm x.succ, fun h ↦ Fin.succ_ne_zero x (σ.symm.injective h)⟩)
    simp only [finSuccAboveEquiv_apply] at h
    exact Fin.succ_injective _ (by rw [Fin.succ_pred, h, Equiv.apply_symm_apply])

theorem permInsertZero_permRemoveZero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    permInsertZero (σ.symm 0) (permRemoveZero σ) = σ := by
  apply Equiv.ext; intro q
  refine (σ.symm 0).succAboveCases (by simp) (fun r ↦ ?_) q
  rw [permInsertZero_succAbove]
  dsimp only [permRemoveZero, Equiv.coe_fn_mk]
  exact Fin.succ_pred _ _

/-- The `(k + 1)`-th last letter `n - 1 - k` of `Fin n`. -/
def permLetter (n : ℕ) (k : Fin n) : Fin n := ⟨n - 1 - k.val, by omega⟩

theorem permLetter_val (n : ℕ) (k : Fin n) : (permLetter n k).val = n - 1 - k.val := by rfl

theorem permLetter_def (n : ℕ) (k : Fin n) : permLetter n k = ⟨n - 1 - k.val, by omega⟩ := by rfl

/-- Lehmer-like encoding of `σ : Equiv.Perm (Fin n)` into `(k : Fin n) → Fin (k.val + 1)`:
at step `k`, records the zero-indexed position of `a = n - 1 - k` among `{x | a ≤ x}`. -/
def permEncode (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n) : Fin (k.val + 1) :=
  let a := permLetter n k
  ⟨(Finset.univ.filter fun q : Fin n ↦ q < σ.symm a ∧ a < σ q).card, by
    have hsub : (Finset.univ.filter fun q : Fin n ↦ q < σ.symm a ∧ a < σ q).image σ ⊆
        Finset.univ.filter fun x : Fin n ↦ a < x := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨q, hq, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2.2⟩
    have hle := (Finset.card_image_of_injective _ σ.injective).symm.le.trans
      (Finset.card_le_card hsub)
    rw [card_filter_lt_fin] at hle
    have ha : a.val = n - 1 - k.val := permLetter_val n k
    omega⟩

theorem permEncode_val (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (permEncode n σ k).val =
      (Finset.univ.filter fun q : Fin n ↦
        q < σ.symm (permLetter n k) ∧ permLetter n k < σ q).card := by rfl

private theorem permEncode_val_eq_letter_filter (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (permEncode n σ k).val =
      (Finset.univ.filter fun x : Fin n ↦
        σ.symm x < σ.symm (permLetter n k) ∧ permLetter n k < x).card := by
  rw [permEncode_val]
  refine Finset.card_bij (fun q _ ↦ σ q) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
  · intro q hq
    rcases (Finset.mem_filter.1 hq).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h1, h2⟩
  · intro x hx
    rcases (Finset.mem_filter.1 hx).2 with ⟨h1, h2⟩
    exact ⟨σ.symm x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, by simpa using h2⟩,
      σ.apply_symm_apply x⟩

theorem permEncode_insertZero_last {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    permEncode (n + 1) (permInsertZero p σ) (Fin.last n) = p := by
  apply Fin.ext
  rw [permEncode_val]
  have ha : permLetter (n + 1) (Fin.last n) = 0 := by ext; simp [permLetter_val]
  rw [ha, permInsertZero_symm_zero]
  have hfilt : (Finset.univ.filter fun q : Fin (n + 1) ↦
      q < p ∧ (0 : Fin (n + 1)) < permInsertZero p σ q) =
      Finset.univ.filter fun q : Fin (n + 1) ↦ q < p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hqp
    exact Fin.pos_of_ne_zero fun h0 ↦
      ne_of_lt hqp ((permInsertZero p σ).injective (by simpa using h0))
  rw [hfilt]
  have hbij : (Finset.univ.filter fun q : Fin (n + 1) ↦ q < p).card =
      (Finset.range p.val).card := by
    refine Finset.card_bij (fun q _ ↦ q.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro q hq; exact Finset.mem_range.2 (Finset.mem_filter.1 hq).2
    · intro m hm
      have hmp : m < p.val := Finset.mem_range.1 hm
      exact ⟨⟨m, hmp.trans p.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmp⟩, rfl⟩
  rw [hbij, Finset.card_range]

theorem permEncode_insertZero_castSucc {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    permEncode (n + 1) (permInsertZero p σ) k.castSucc = permEncode n σ k := by
  apply Fin.ext
  rw [permEncode_val_eq_letter_filter, permEncode_val_eq_letter_filter]
  have ha : permLetter (n + 1) k.castSucc = (permLetter n k).succ := by
    ext; simp only [permLetter_val, Fin.val_castSucc, Fin.val_succ]; omega
  rw [ha, permInsertZero_symm_succ, card_filter_fin_succ _ (by simp)]
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permInsertZero_symm_succ,
    Fin.succAbove_lt_succAbove_iff, Fin.succ_lt_succ_iff]

/-- Constructive inverse of `permEncode`, inserting letters in reverse order at positions `c k`. -/
def permDecode : (n : ℕ) → ((k : Fin n) → Fin (k.val + 1)) → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl (Fin 0)
  | n + 1, c => permInsertZero (c (Fin.last n)) (permDecode n fun k ↦ c k.castSucc)

@[simp] theorem permDecode_zero (c : (k : Fin 0) → Fin (k.val + 1)) :
    permDecode 0 c = Equiv.refl (Fin 0) := by rfl

@[simp] theorem permDecode_succ (n : ℕ) (c : (k : Fin (n + 1)) → Fin (k.val + 1)) :
    permDecode (n + 1) c =
      permInsertZero (c (Fin.last n)) (permDecode n fun k ↦ c k.castSucc) := by rfl

theorem permEncode_permDecode (n : ℕ) (c : (k : Fin n) → Fin (k.val + 1)) :
    permEncode n (permDecode n c) = c := by
  induction n with
  | zero => funext k; exact k.elim0
  | succ n ih =>
    funext k
    refine Fin.lastCases (permEncode_insertZero_last _ _) (fun j ↦ ?_) k
    rw [permDecode_succ, permEncode_insertZero_castSucc]
    exact congrFun (ih fun i ↦ c i.castSucc) j

theorem permDecode_permEncode (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permDecode n (permEncode n σ) = σ := by
  induction n with
  | zero => ext x; exact x.elim0
  | succ n ih =>
    rw [← permInsertZero_permRemoveZero σ, permDecode_succ, permEncode_insertZero_last]
    congr 1
    have hfun : (fun k : Fin n ↦
        permEncode (n + 1) (permInsertZero (σ.symm 0) (permRemoveZero σ)) k.castSucc) =
        permEncode n (permRemoveZero σ) :=
      funext fun k ↦ permEncode_insertZero_castSucc _ _ k
    rw [hfun, ih]

/-- The bijection `Equiv.Perm (Fin n) ≃ ((k : Fin n) → Fin (k.val + 1))` from Part I. -/
def permEncodingEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ ((k : Fin n) → Fin (k.val + 1)) where
  toFun := permEncode n
  invFun := permDecode n
  left_inv := permDecode_permEncode n
  right_inv := permEncode_permDecode n

@[simp] theorem permEncodingEquiv_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permEncodingEquiv n σ = permEncode n σ := by rfl

@[simp] theorem permEncodingEquiv_symm_apply (n : ℕ) (c : (k : Fin n) → Fin (k.val + 1)) :
    (permEncodingEquiv n).symm c = permDecode n c := by rfl

end PermEncoding

/-! ### Section 2: Permutahedron Facets on `BooleanChain.IsOrderedPartition` -/

/-- A facet of the `(n + 1)`-permutahedron, represented as an ordered partition of `Fin (n + 1)`
into nonempty pairwise-disjoint blocks. -/
abbrev PermFacet (n : ℕ) : Type :=
  {L : List (Finset (Fin (n + 1))) // BooleanChain.IsOrderedPartition Finset.univ L}

namespace PermFacet

/-- Membership in a right-folded union of finsets. -/
theorem mem_foldr_union_iff {α : Type*} [DecidableEq α] (L : List (Finset α)) (a : α) :
    a ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, a ∈ B := by
  induction L with
  | nil => simp
  | cons B L ih => simp [ih]

/-- Cardinality of a right-folded union of pairwise disjoint finsets. -/
theorem card_foldr_union_of_pairwise {α : Type*} [DecidableEq α] :
    ∀ {L : List (Finset α)}, L.Pairwise Disjoint →
      (L.foldr (fun A B : Finset α ↦ A ∪ B) ∅).card = (L.map Finset.card).sum
  | [], _ => by simp
  | B :: L, hP => by
    rw [List.pairwise_cons] at hP
    have hdisj : Disjoint B (L.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_left]
      intro a haB haL
      rcases (mem_foldr_union_iff L a).1 haL with ⟨C, hCL, haC⟩
      exact Finset.disjoint_left.1 (hP.1 C hCL) haB haC
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj, card_foldr_union_of_pairwise hP.2]

private theorem foldr_union_append {α : Type*} [DecidableEq α] (L₁ L₂ : List (Finset α)) :
    (L₁ ++ L₂).foldr (· ∪ ·) ∅ = L₁.foldr (· ∪ ·) ∅ ∪ L₂.foldr (· ∪ ·) ∅ := by
  induction L₁ with
  | nil => simp
  | cons B L ih => simp [ih, Finset.union_assoc]

private theorem foldr_union_filter_nonempty {α : Type*} [DecidableEq α] (L : List (Finset α)) :
    (L.filter fun B ↦ decide B.Nonempty).foldr (· ∪ ·) ∅ = L.foldr (· ∪ ·) ∅ := by
  induction L with
  | nil => simp
  | cons B L ih =>
    by_cases hB : B.Nonempty
    · simp [hB, ih]
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hB
      simp [hBe, ih]

theorem nonempty_of_mem {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))} (hB : B ∈ F.1) :
    B.Nonempty := (BooleanChain.isOrderedPartition_iff.1 F.2).1 B hB

theorem pairwise_disjoint {n : ℕ} (F : PermFacet n) : F.1.Pairwise Disjoint :=
  (BooleanChain.isOrderedPartition_iff.1 F.2).2.1

theorem foldr_union {n : ℕ} (F : PermFacet n) : F.1.foldr (· ∪ ·) ∅ = Finset.univ :=
  (BooleanChain.isOrderedPartition_iff.1 F.2).2.2

theorem exists_block_mem {n : ℕ} (F : PermFacet n) (a : Fin (n + 1)) :
    ∃ i : Fin F.1.length, a ∈ F.1[i] := by
  have ha : a ∈ F.1.foldr (· ∪ ·) ∅ := by rw [F.foldr_union]; exact Finset.mem_univ a
  rcases (mem_foldr_union_iff F.1 a).1 ha with ⟨B, hB, haB⟩
  rcases List.getElem_of_mem hB with ⟨i, hi, rfl⟩
  exact ⟨⟨i, hi⟩, haB⟩

theorem eq_of_mem_getElem {n : ℕ} (F : PermFacet n) {i j : Fin F.1.length} {a : Fin (n + 1)}
    (hi : a ∈ F.1[i]) (hj : a ∈ F.1[j]) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Finset.disjoint_left.1
      (List.pairwise_iff_getElem.1 F.pairwise_disjoint i.val j.val i.isLt j.isLt hlt) hi hj
  · exact Finset.disjoint_left.1
      (List.pairwise_iff_getElem.1 F.pairwise_disjoint j.val i.val j.isLt i.isLt hgt) hj hi

theorem existsUnique_block_mem {n : ℕ} (F : PermFacet n) (a : Fin (n + 1)) :
    ∃! i : Fin F.1.length, a ∈ F.1[i] := by
  obtain ⟨i, hi⟩ := F.exists_block_mem a
  exact ⟨i, hi, fun j hj ↦ F.eq_of_mem_getElem hj hi⟩

theorem sum_card_eq {n : ℕ} (F : PermFacet n) : (F.1.map Finset.card).sum = n + 1 := by
  rw [← card_foldr_union_of_pairwise F.pairwise_disjoint, F.foldr_union, Finset.card_univ,
    Fintype.card_fin]

theorem length_pos {n : ℕ} (F : PermFacet n) : 0 < F.1.length := by
  obtain ⟨i, _⟩ := F.exists_block_mem 0
  exact Nat.pos_of_ne_zero (fun h ↦ by have := i.isLt; omega)

theorem length_le {n : ℕ} (F : PermFacet n) : F.1.length ≤ n + 1 := by
  have hle : ∀ L : List (Finset (Fin (n + 1))), (∀ B ∈ L, B.Nonempty) →
      L.length ≤ (L.map Finset.card).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons B L ih =>
      have h1 : 1 ≤ B.card := (hL B (List.mem_cons_self ..)).card_pos
      have h2 := ih fun C hC ↦ hL C (List.mem_cons_of_mem B hC)
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  exact (hle F.1 fun B hB ↦ F.nonempty_of_mem hB).trans_eq F.sum_card_eq

/-- The unique facet `[{0}]` of the `1`-permutahedron. -/
def uniqueZero : PermFacet 0 :=
  ⟨[{0}], BooleanChain.isOrderedPartition_iff.2
    ⟨by simp, by simp, by ext x; fin_cases x; simp⟩⟩

@[simp] theorem uniqueZero_val : uniqueZero.1 = [{0}] := by rfl

theorem eq_uniqueZero (F : PermFacet 0) : F = uniqueZero := by
  apply Subtype.ext
  have hlen : F.1.length = 1 := by have := F.length_pos; have := F.length_le; omega
  rcases List.length_eq_one_iff.1 hlen with ⟨B, hB⟩
  have hu := F.foldr_union; rw [hB] at hu
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at hu
  rw [hB, uniqueZero_val, hu]; rfl

/-- The top-dimensional single-group facet `[Finset.univ]` of the `(n + 1)`-permutahedron. -/
def top (n : ℕ) : PermFacet n :=
  ⟨[Finset.univ], BooleanChain.isOrderedPartition_iff.2
    ⟨by simp [Finset.univ_nonempty], by simp, by simp⟩⟩

@[simp] theorem top_val (n : ℕ) : (top n).1 = [Finset.univ] := by rfl

theorem eq_top_of_length_eq_one {n : ℕ} {F : PermFacet n} (h : F.1.length = 1) : F = top n := by
  apply Subtype.ext
  rcases List.length_eq_one_iff.1 h with ⟨B, hB⟩
  have hu := F.foldr_union; rw [hB] at hu
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at hu
  rw [hB, top_val, hu]

/-- The geometric dimension `(n + 1) - F.1.length` of a facet `F`. -/
def dim {n : ℕ} (F : PermFacet n) : ℕ := (n + 1) - F.1.length

theorem dim_def {n : ℕ} (F : PermFacet n) : F.dim = (n + 1) - F.1.length := by rfl

@[simp] theorem dim_top (n : ℕ) : (top n).dim = n := by simp [dim_def]

/-- The unique block index of `F` containing letter `a`. -/
def blockIdx {n : ℕ} (F : PermFacet n) (a : Fin (n + 1)) : Fin F.1.length :=
  ⟨F.1.findIdx fun B ↦ decide (a ∈ B),
    List.findIdx_lt_length.2 <| by
      obtain ⟨i, hi⟩ := F.exists_block_mem a
      exact ⟨F.1[i], List.getElem_mem .., decide_eq_true hi⟩⟩

theorem blockIdx_val {n : ℕ} (F : PermFacet n) (a : Fin (n + 1)) :
    (F.blockIdx a).val = F.1.findIdx fun B ↦ decide (a ∈ B) := by rfl

theorem mem_getElem_blockIdx {n : ℕ} (F : PermFacet n) (a : Fin (n + 1)) :
    a ∈ F.1[F.blockIdx a] := by
  have h := List.findIdx_getElem (p := fun B ↦ decide (a ∈ B)) (xs := F.1)
    (w := (F.blockIdx a).isLt)
  exact of_decide_eq_true h

theorem blockIdx_eq_of_mem {n : ℕ} (F : PermFacet n) {i : Fin F.1.length} {a : Fin (n + 1)}
    (hi : a ∈ F.1[i]) : F.blockIdx a = i :=
  F.eq_of_mem_getElem (F.mem_getElem_blockIdx a) hi

theorem mem_getElem_iff_eq_blockIdx {n : ℕ} (F : PermFacet n) {i : Fin F.1.length}
    {a : Fin (n + 1)} : a ∈ F.1[i] ↔ F.blockIdx a = i :=
  ⟨F.blockIdx_eq_of_mem, fun h ↦ h ▸ F.mem_getElem_blockIdx a⟩

/-! #### Pullback restriction and extension operations -/

/-- Pulls back a block in `Fin (n + 1)` along `f : Fin (m + 1) → Fin (n + 1)`. -/
def pullBlock {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (B : Finset (Fin (n + 1))) :
    Finset (Fin (m + 1)) :=
  Finset.univ.filter fun x ↦ f x ∈ B

theorem pullBlock_def {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (B : Finset (Fin (n + 1))) :
    pullBlock f B = Finset.univ.filter fun x ↦ f x ∈ B := by rfl

@[simp] theorem mem_pullBlock {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (B : Finset (Fin (n + 1))) (x : Fin (m + 1)) : x ∈ pullBlock f B ↔ f x ∈ B := by
  simp [pullBlock]

/-- Shifts every letter in a block of `Fin (n + 1)` up by `1` via `Fin.succ`. -/
def succBlock {n : ℕ} (B : Finset (Fin (n + 1))) : Finset (Fin (n + 2)) :=
  B.map ⟨Fin.succ, Fin.succ_injective _⟩

theorem succBlock_def {n : ℕ} (B : Finset (Fin (n + 1))) :
    succBlock B = B.map ⟨Fin.succ, Fin.succ_injective _⟩ := by rfl

@[simp] theorem mem_succBlock {n : ℕ} {B : Finset (Fin (n + 1))} {y : Fin (n + 2)} :
    y ∈ succBlock B ↔ ∃ x ∈ B, x.succ = y := by simp [succBlock]

theorem zero_notMem_succBlock {n : ℕ} (B : Finset (Fin (n + 1))) :
    (0 : Fin (n + 2)) ∉ succBlock B := by simp [succBlock]

theorem succ_mem_succBlock {n : ℕ} {B : Finset (Fin (n + 1))} {x : Fin (n + 1)} :
    x.succ ∈ succBlock B ↔ x ∈ B := by simp [succBlock]

@[simp] theorem card_succBlock {n : ℕ} (B : Finset (Fin (n + 1))) :
    (succBlock B).card = B.card := Finset.card_map _

@[simp] theorem pullBlock_succ_succBlock {n : ℕ} (B : Finset (Fin (n + 1))) :
    pullBlock Fin.succ (succBlock B) = B := by ext x; simp

@[simp] theorem pullBlock_succ_insert_zero_succBlock {n : ℕ} (B : Finset (Fin (n + 1))) :
    pullBlock Fin.succ (insert 0 (succBlock B)) = B := by ext x; simp

@[simp] theorem pullBlock_succ_singleton_zero (n : ℕ) :
    pullBlock Fin.succ ({0} : Finset (Fin (n + 2))) = ∅ := by ext x; simp

private theorem pullBlock_union {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (B₁ B₂ : Finset (Fin (n + 1))) :
    pullBlock f (B₁ ∪ B₂) = pullBlock f B₁ ∪ pullBlock f B₂ := by ext x; simp

private theorem pullBlock_disjoint {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    {B₁ B₂ : Finset (Fin (n + 1))} (h : Disjoint B₁ B₂) :
    Disjoint (pullBlock f B₁) (pullBlock f B₂) :=
  Finset.disjoint_left.2 fun _ h1 h2 ↦
    Finset.disjoint_left.1 h ((mem_pullBlock ..).1 h1) ((mem_pullBlock ..).1 h2)

private theorem succBlock_disjoint {n : ℕ} {B₁ B₂ : Finset (Fin (n + 1))} (h : Disjoint B₁ B₂) :
    Disjoint (succBlock B₁) (succBlock B₂) := by
  rw [Finset.disjoint_left] at h ⊢
  intro _ h1 h2
  rcases mem_succBlock.1 h1 with ⟨x₁, hx₁, rfl⟩
  rcases mem_succBlock.1 h2 with ⟨x₂, hx₂, hx⟩
  exact h hx₁ (Fin.succ_injective _ hx ▸ hx₂)

private theorem succBlock_nonempty {n : ℕ} {B : Finset (Fin (n + 1))} (h : B.Nonempty) :
    (succBlock B).Nonempty := by rcases h with ⟨x, hx⟩; exact ⟨x.succ, succ_mem_succBlock.2 hx⟩

private theorem succBlock_union {n : ℕ} (B₁ B₂ : Finset (Fin (n + 1))) :
    succBlock (B₁ ∪ B₂) = succBlock B₁ ∪ succBlock B₂ := by
  ext y; simp only [mem_succBlock, Finset.mem_union]; aesop

private theorem foldr_union_map_succBlock {n : ℕ} (L : List (Finset (Fin (n + 1)))) :
    (L.map succBlock).foldr (· ∪ ·) ∅ = succBlock (L.foldr (· ∪ ·) ∅) := by
  induction L with
  | nil => ext y; simp
  | cons B L ih => simp [ih, succBlock_union]

private theorem succBlock_pullBlock_of_notMem {n : ℕ} {B : Finset (Fin (n + 2))} (h0 : 0 ∉ B) :
    succBlock (pullBlock Fin.succ B) = B := by
  ext y; refine Fin.cases (by simp [h0]) (fun x ↦ by simp) y

private theorem insert_zero_succBlock_pullBlock_of_mem {n : ℕ} {B : Finset (Fin (n + 2))}
    (h0 : 0 ∈ B) : insert 0 (succBlock (pullBlock Fin.succ B)) = B := by
  ext y; refine Fin.cases (by simp [h0]) (fun x ↦ by simp) y

private theorem insert_zero_succBlock_univ (n : ℕ) :
    insert (0 : Fin (n + 2)) (succBlock (Finset.univ : Finset (Fin (n + 1)))) = Finset.univ := by
  ext y; refine Fin.cases (by simp) (fun x ↦ by simp) y

/-- Pulls back a facet `F : PermFacet n` along any map `f : Fin (m + 1) → Fin (n + 1)` by taking
preimages of blocks and dropping empty blocks. -/
def pullFacet {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (F : PermFacet n) : PermFacet m :=
  ⟨(F.1.map (pullBlock f)).filter fun B ↦ decide B.Nonempty,
    BooleanChain.isOrderedPartition_iff.2 ⟨
      fun _ hB ↦ of_decide_eq_true (List.mem_filter.1 hB).2,
      (F.pairwise_disjoint.map _ fun _ _ h ↦ pullBlock_disjoint f h).filter _,
      by
        rw [foldr_union_filter_nonempty]
        have hfold : ∀ L : List (Finset (Fin (n + 1))),
            (L.map (pullBlock f)).foldr (· ∪ ·) ∅ = pullBlock f (L.foldr (· ∪ ·) ∅) := by
          intro L; induction L with
          | nil => ext x; simp
          | cons B L ih => simp [ih, pullBlock_union]
        rw [hfold, F.foldr_union]; ext x; simp⟩⟩

theorem pullFacet_val {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (F : PermFacet n) :
    (pullFacet f F).1 = (F.1.map (pullBlock f)).filter fun B ↦ decide B.Nonempty := by rfl

private theorem filter_map_filter_nonempty {α β : Type*}
    (g : Finset α → Finset β) (hg : g ∅ = ∅) (L : List (Finset α)) :
    ((L.filter fun B ↦ decide B.Nonempty).map g).filter (fun C ↦ decide C.Nonempty) =
      (L.map g).filter fun C ↦ decide C.Nonempty := by
  induction L with
  | nil => simp
  | cons B L ih =>
    by_cases hB : B.Nonempty
    · simp only [List.filter_cons, decide_eq_true hB, ↓reduceIte, List.map_cons]
      by_cases hgB : (g B).Nonempty <;> simp [hgB, ih]
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hB
      simp [hBe, hg, ih]

theorem pullFacet_comp {k m n : ℕ} (g : Fin (k + 1) → Fin (m + 1))
    (f : Fin (m + 1) → Fin (n + 1)) (F : PermFacet n) :
    pullFacet g (pullFacet f F) = pullFacet (f ∘ g) F := by
  apply Subtype.ext
  rw [pullFacet_val, pullFacet_val, pullFacet_val,
    filter_map_filter_nonempty _ (by ext x; simp), List.map_map]
  congr 1; apply List.map_congr_left; intro B _; ext x; simp

theorem pullFacet_id {n : ℕ} (F : PermFacet n) : pullFacet id F = F := by
  apply Subtype.ext
  rw [pullFacet_val]
  have hm : F.1.map (pullBlock id) = F.1 := by
    conv_rhs => rw [← List.map_id F.1]
    exact List.map_congr_left fun B _ ↦ by ext x; simp
  rw [hm, List.filter_eq_self]
  exact fun B hB ↦ decide_eq_true (F.nonempty_of_mem hB)

theorem blockIdx_lt_pullFacet_iff {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (F : PermFacet n)
    (x y : Fin (m + 1)) :
    ((pullFacet f F).blockIdx x).val < ((pullFacet f F).blockIdx y).val ↔
      (F.blockIdx (f x)).val < (F.blockIdx (f y)).val := by
  have hord : ∀ (L : List (Finset (Fin (n + 1)))),
      (∃ B ∈ L, f x ∈ B) → (∃ B ∈ L, f y ∈ B) →
      (((L.map (pullBlock f)).filter fun C ↦ decide C.Nonempty).findIdx (fun C ↦ decide (x ∈ C)) <
        ((L.map (pullBlock f)).filter fun C ↦ decide C.Nonempty).findIdx
          (fun C ↦ decide (y ∈ C)) ↔
      L.findIdx (fun B ↦ decide (f x ∈ B)) < L.findIdx (fun B ↦ decide (f y ∈ B))) := by
    intro L; induction L with
    | nil => rintro ⟨_, h, _⟩; exact nomatch h
    | cons B L ih =>
      intro hx hy
      by_cases hxB : f x ∈ B
      · have hne : (pullBlock f B).Nonempty := ⟨x, by simp [hxB]⟩
        by_cases hyB : f y ∈ B
        · simp only [List.map_cons, List.filter_cons, decide_eq_true hne, ↓reduceIte,
            List.findIdx_cons, mem_pullBlock, decide_eq_true hxB, decide_eq_true hyB]
        · simp only [List.map_cons, List.filter_cons, decide_eq_true hne, ↓reduceIte,
            List.findIdx_cons, mem_pullBlock, decide_eq_true hxB, decide_eq_false hyB,
            Bool.false_eq_true, Nat.zero_lt_succ]
      · by_cases hyB : f y ∈ B
        · have hne : (pullBlock f B).Nonempty := ⟨y, by simp [hyB]⟩
          simp only [List.map_cons, List.filter_cons, decide_eq_true hne, ↓reduceIte,
            List.findIdx_cons, mem_pullBlock, decide_eq_false hxB, decide_eq_true hyB,
            Bool.false_eq_true, Nat.not_lt_zero]
        · have hxL : ∃ C ∈ L, f x ∈ C := by
            rcases hx with ⟨C, hC, h⟩
            rcases List.mem_cons.1 hC with rfl | hC
            · exact (hxB h).elim
            · exact ⟨C, hC, h⟩
          have hyL : ∃ C ∈ L, f y ∈ C := by
            rcases hy with ⟨C, hC, h⟩
            rcases List.mem_cons.1 hC with rfl | hC
            · exact (hyB h).elim
            · exact ⟨C, hC, h⟩
          by_cases hne : (pullBlock f B).Nonempty
          · simp only [List.map_cons, List.filter_cons, decide_eq_true hne, ↓reduceIte,
              List.findIdx_cons, mem_pullBlock, decide_eq_false hxB, decide_eq_false hyB,
              Bool.false_eq_true, Nat.add_lt_add_iff_right]
            exact ih hxL hyL
          · simp only [List.map_cons, List.filter_cons, decide_eq_false hne, Bool.false_eq_true,
              ↓reduceIte, List.findIdx_cons, decide_eq_false hxB, decide_eq_false hyB,
              Nat.add_lt_add_iff_right]
            exact ih hxL hyL
  exact hord F.1 ⟨F.1[F.blockIdx (f x)], List.getElem_mem .., F.mem_getElem_blockIdx _⟩
    ⟨F.1[F.blockIdx (f y)], List.getElem_mem .., F.mem_getElem_blockIdx _⟩

theorem blockIdx_eq_pullFacet_iff {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (F : PermFacet n)
    (x y : Fin (m + 1)) :
    (pullFacet f F).blockIdx x = (pullFacet f F).blockIdx y ↔
      F.blockIdx (f x) = F.blockIdx (f y) := by
  constructor <;>
    (intro h; by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt)
  · have := (blockIdx_lt_pullFacet_iff f F x y).2 hlt; rw [h] at this; exact lt_irrefl _ this
  · have := (blockIdx_lt_pullFacet_iff f F y x).2 hgt; rw [h] at this; exact lt_irrefl _ this
  · have := (blockIdx_lt_pullFacet_iff f F x y).1 hlt; rw [h] at this; exact lt_irrefl _ this
  · have := (blockIdx_lt_pullFacet_iff f F y x).1 hgt; rw [h] at this; exact lt_irrefl _ this

/-- Restriction of `F : PermFacet (n + 1)` to the last `n + 1` letters (deleting `0`). -/
def restrictPred {n : ℕ} (F : PermFacet (n + 1)) : PermFacet n := pullFacet Fin.succ F

theorem restrictPred_val {n : ℕ} (F : PermFacet (n + 1)) :
    F.restrictPred.1 = (F.1.map (pullBlock Fin.succ)).filter fun B ↦ decide B.Nonempty := by rfl

theorem restrictPred_def {n : ℕ} (F : PermFacet (n + 1)) :
    F.restrictPred = pullFacet Fin.succ F := by rfl

theorem blockIdx_lt_restrictPred_iff {n : ℕ} (F : PermFacet (n + 1)) (x y : Fin (n + 1)) :
    (F.restrictPred.blockIdx x).val < (F.restrictPred.blockIdx y).val ↔
      (F.blockIdx x.succ).val < (F.blockIdx y.succ).val :=
  blockIdx_lt_pullFacet_iff Fin.succ F x y

theorem blockIdx_eq_restrictPred_iff {n : ℕ} (F : PermFacet (n + 1)) (x y : Fin (n + 1)) :
    F.restrictPred.blockIdx x = F.restrictPred.blockIdx y ↔
      F.blockIdx x.succ = F.blockIdx y.succ :=
  blockIdx_eq_pullFacet_iff Fin.succ F x y

/-- Order-preserving embedding of `Fin (k + 1)` onto the last `k + 1` letters of `Fin (n + 1)`. -/
def embedLast {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin (k + 1)) : Fin (n + 1) :=
  ⟨n - k + x.val, by omega⟩

theorem embedLast_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin (k + 1)) :
    embedLast k hk x = ⟨n - k + x.val, by omega⟩ := by rfl

/-- Restriction of `F : PermFacet n` to the last `k + 1` letters (`k ≤ n`). -/
def restrictLast {n : ℕ} (k : ℕ) (hk : k ≤ n) (F : PermFacet n) : PermFacet k :=
  pullFacet (embedLast k hk) F

theorem restrictLast_val {n : ℕ} (k : ℕ) (hk : k ≤ n) (F : PermFacet n) :
    (F.restrictLast k hk).1 =
      (F.1.map (pullBlock (embedLast k hk))).filter fun B ↦ decide B.Nonempty := by rfl

@[simp] theorem restrictLast_self {n : ℕ} (F : PermFacet n) : F.restrictLast n le_rfl = F := by
  have heq : embedLast (n := n) n le_rfl = id := by
    funext x; ext; simp [embedLast]
  rw [restrictLast, heq, pullFacet_id]

theorem restrictLast_restrictPred {n : ℕ} (k : ℕ) (hk : k ≤ n) (F : PermFacet (n + 1)) :
    F.restrictPred.restrictLast k hk = F.restrictLast k (Nat.le_succ_of_le hk) := by
  rw [restrictLast, restrictPred, pullFacet_comp, restrictLast]
  congr 1; funext x; ext; simp only [Function.comp_apply, Fin.val_succ, embedLast]; omega

theorem restrictLast_pred {n : ℕ} (F : PermFacet (n + 1)) :
    F.restrictLast n (Nat.le_succ n) = F.restrictPred := by
  rw [← restrictLast_restrictPred n le_rfl F, restrictLast_self]

/-- Extends `F : PermFacet n` by shifting letters via `succBlock` and inserting `{0}` at `l`. -/
def insertDiscrete {n : ℕ} (F : PermFacet n) (l : Fin (F.1.length + 1)) : PermFacet (n + 1) :=
  ⟨(F.1.take l.val).map succBlock ++ {0} :: (F.1.drop l.val).map succBlock,
    BooleanChain.isOrderedPartition_iff.2 ⟨
      by
        intro B hB
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hB
        rcases hB with ⟨C, hC, rfl⟩ | rfl | ⟨C, hC, rfl⟩
        · exact succBlock_nonempty (F.nonempty_of_mem (List.mem_of_mem_take hC))
        · exact Finset.singleton_nonempty 0
        · exact succBlock_nonempty (F.nonempty_of_mem (List.mem_of_mem_drop hC)),
      by
        have hP := F.pairwise_disjoint
        rw [← List.take_append_drop l.val F.1, List.pairwise_append] at hP
        rw [List.pairwise_append]
        refine ⟨hP.1.map _ fun _ _ h ↦ succBlock_disjoint h, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun B hB ↦ ?_, hP.2.1.map _ fun _ _ h ↦ succBlock_disjoint h⟩
          rcases List.mem_map.1 hB with ⟨C, _, rfl⟩; simp
        · intro B₁ hB₁ B₂ hB₂
          rcases List.mem_map.1 hB₁ with ⟨C₁, hC₁, rfl⟩
          simp only [List.mem_cons, List.mem_map] at hB₂
          rcases hB₂ with rfl | ⟨C₂, hC₂, rfl⟩
          · simp
          · exact succBlock_disjoint (hP.2.2 C₁ hC₁ C₂ hC₂),
      by
        rw [foldr_union_append, List.foldr_cons, foldr_union_map_succBlock,
          foldr_union_map_succBlock, Finset.union_left_comm, ← succBlock_union,
          ← foldr_union_append, List.take_append_drop, F.foldr_union, Finset.singleton_union,
          insert_zero_succBlock_univ]⟩⟩

theorem insertDiscrete_val {n : ℕ} (F : PermFacet n) (l : Fin (F.1.length + 1)) :
    (F.insertDiscrete l).1 =
      (F.1.take l.val).map succBlock ++ {0} :: (F.1.drop l.val).map succBlock := by rfl

@[simp] theorem insertDiscrete_length {n : ℕ} (F : PermFacet n) (l : Fin (F.1.length + 1)) :
    (F.insertDiscrete l).1.length = F.1.length + 1 := by
  rw [insertDiscrete_val]; simp; omega

/-- Extends `F : PermFacet n` by shifting letters via `succBlock` and inserting `0` into block
`l`. -/
def insertIntoGroup {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) : PermFacet (n + 1) :=
  ⟨(F.1.take l.val).map succBlock ++
      insert 0 (succBlock F.1[l]) :: (F.1.drop (l.val + 1)).map succBlock,
    BooleanChain.isOrderedPartition_iff.2 ⟨
      by
        intro B hB
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hB
        rcases hB with ⟨C, hC, rfl⟩ | rfl | ⟨C, hC, rfl⟩
        · exact succBlock_nonempty (F.nonempty_of_mem (List.mem_of_mem_take hC))
        · exact Finset.insert_nonempty 0 _
        · exact succBlock_nonempty (F.nonempty_of_mem (List.mem_of_mem_drop hC)),
      by
        have hsplit : F.1 = F.1.take l.val ++ F.1[l] :: F.1.drop (l.val + 1) := by simp
        have hP := F.pairwise_disjoint
        rw [hsplit, List.pairwise_append, List.pairwise_cons] at hP
        rw [List.pairwise_append]
        refine ⟨hP.1.map _ fun _ _ h ↦ succBlock_disjoint h, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun B hB ↦ ?_, hP.2.1.2.map _ fun _ _ h ↦ succBlock_disjoint h⟩
          rcases List.mem_map.1 hB with ⟨C, hC, rfl⟩
          exact Finset.disjoint_insert_left.2
            ⟨zero_notMem_succBlock C, succBlock_disjoint (hP.2.1.1 C hC)⟩
        · intro B₁ hB₁ B₂ hB₂
          rcases List.mem_map.1 hB₁ with ⟨C₁, hC₁, rfl⟩
          simp only [List.mem_cons, List.mem_map] at hB₂
          rcases hB₂ with rfl | ⟨C₂, hC₂, rfl⟩
          · exact Finset.disjoint_insert_right.2 ⟨zero_notMem_succBlock C₁,
              succBlock_disjoint (hP.2.2 C₁ hC₁ F.1[l] (List.mem_cons_self ..))⟩
          · exact succBlock_disjoint (hP.2.2 C₁ hC₁ C₂ (List.mem_cons_of_mem _ hC₂)),
      by
        have hsplit : F.1 = F.1.take l.val ++ F.1[l] :: F.1.drop (l.val + 1) := by simp
        rw [foldr_union_append, List.foldr_cons, foldr_union_map_succBlock,
          foldr_union_map_succBlock, Finset.insert_union, Finset.union_insert,
          ← succBlock_union, ← succBlock_union]
        have hu : (F.1.take l.val).foldr (· ∪ ·) ∅ ∪
            (F.1[l] ∪ (F.1.drop (l.val + 1)).foldr (· ∪ ·) ∅) = Finset.univ := by
          refine Eq.trans ?_ F.foldr_union
          conv_rhs => rw [hsplit, foldr_union_append, List.foldr_cons]
        rw [hu, insert_zero_succBlock_univ]⟩⟩

theorem insertIntoGroup_val {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) :
    (F.insertIntoGroup l).1 =
      (F.1.take l.val).map succBlock ++
        insert 0 (succBlock F.1[l]) :: (F.1.drop (l.val + 1)).map succBlock := by rfl

@[simp] theorem insertIntoGroup_length {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) :
    (F.insertIntoGroup l).1.length = F.1.length := by
  rw [insertIntoGroup_val]; simp; omega

@[simp] theorem restrictPred_insertDiscrete {n : ℕ} (F : PermFacet n)
    (l : Fin (F.1.length + 1)) : (F.insertDiscrete l).restrictPred = F := by
  apply Subtype.ext
  rw [restrictPred_val, insertDiscrete_val]
  simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def,
    pullBlock_succ_succBlock, pullBlock_succ_singleton_zero, List.map_id', List.filter_append,
    List.filter_cons, Finset.not_nonempty_empty, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [List.filter_eq_self.2 fun B hB ↦ decide_eq_true (F.nonempty_of_mem (List.mem_of_mem_take hB)),
    List.filter_eq_self.2 fun B hB ↦ decide_eq_true (F.nonempty_of_mem (List.mem_of_mem_drop hB)),
    List.take_append_drop]

@[simp] theorem restrictPred_insertIntoGroup {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) :
    (F.insertIntoGroup l).restrictPred = F := by
  apply Subtype.ext
  rw [restrictPred_val, insertIntoGroup_val]
  have hlne : (F.1[l]).Nonempty := F.nonempty_of_mem (List.getElem_mem ..)
  simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def,
    pullBlock_succ_succBlock, pullBlock_succ_insert_zero_succBlock, List.map_id',
    List.filter_append, List.filter_cons, decide_eq_true hlne, ↓reduceIte]
  rw [List.filter_eq_self.2 fun B hB ↦ decide_eq_true (F.nonempty_of_mem (List.mem_of_mem_take hB)),
    List.filter_eq_self.2 fun B hB ↦ decide_eq_true (F.nonempty_of_mem (List.mem_of_mem_drop hB))]
  simp

theorem blockIdx_insertDiscrete_zero {n : ℕ} (F : PermFacet n) (l : Fin (F.1.length + 1)) :
    ((F.insertDiscrete l).blockIdx 0).val = l.val := by
  have hl : l.val ≤ F.1.length := Nat.le_of_lt_succ l.isLt
  have hmem : (0 : Fin (n + 2)) ∈ (F.insertDiscrete l).1[l.val]'(by simp; omega) := by
    simp only [insertDiscrete_val]
    rw [List.getElem_append_right (by simp)]
    simp [Nat.min_eq_left hl]
  exact congrArg Fin.val
    ((F.insertDiscrete l).blockIdx_eq_of_mem (i := ⟨l.val, by simp; omega⟩) hmem)

theorem blockIdx_insertIntoGroup_zero {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) :
    ((F.insertIntoGroup l).blockIdx 0).val = l.val := by
  have hmem : (0 : Fin (n + 2)) ∈ (F.insertIntoGroup l).1[l.val]'(by simp) := by
    simp only [insertIntoGroup_val]
    rw [List.getElem_append_right (by simp)]
    simp
  exact congrArg Fin.val ((F.insertIntoGroup l).blockIdx_eq_of_mem (i := ⟨l.val, by simp⟩) hmem)

theorem insertDiscrete_injective {n : ℕ} (F : PermFacet n) :
    Function.Injective F.insertDiscrete := by
  intro l₁ l₂ h
  apply Fin.ext
  rw [← blockIdx_insertDiscrete_zero F l₁, ← blockIdx_insertDiscrete_zero F l₂, h]

theorem insertIntoGroup_injective {n : ℕ} (F : PermFacet n) :
    Function.Injective F.insertIntoGroup := by
  intro l₁ l₂ h
  apply Fin.ext
  rw [← blockIdx_insertIntoGroup_zero F l₁, ← blockIdx_insertIntoGroup_zero F l₂, h]

theorem insertDiscrete_ne_insertIntoGroup {n : ℕ} (F : PermFacet n)
    (l₁ : Fin (F.1.length + 1)) (l₂ : Fin F.1.length) :
    F.insertDiscrete l₁ ≠ F.insertIntoGroup l₂ := by
  intro h
  have hlen := congrArg (fun G : PermFacet (n + 1) ↦ G.1.length) h
  simp only [insertDiscrete_length, insertIntoGroup_length] at hlen; omega

/-- Block index of a shifted letter `y.succ` after `insertDiscrete`. -/
theorem blockIdx_insertDiscrete_succ {n : ℕ} (F : PermFacet n)
    (l : Fin (F.1.length + 1)) (y : Fin (n + 1)) :
    ((F.insertDiscrete l).blockIdx y.succ).val =
      if (F.blockIdx y).val < l.val then (F.blockIdx y).val else (F.blockIdx y).val + 1 := by
  set j := F.blockIdx y
  have hyj : y ∈ F.1[j] := F.mem_getElem_blockIdx y
  have hl : l.val ≤ F.1.length := Nat.le_of_lt_succ l.isLt
  have hlen : (List.map succBlock (F.1.take l.val)).length = l.val := by
    simp [Nat.min_eq_left hl]
  split_ifs with hjl
  · have hmem : y.succ ∈ (F.insertDiscrete l).1[j.val]'(by simp) := by
      simp only [insertDiscrete_val]
      rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_map, List.getElem_take, succ_mem_succBlock]
      exact hyj
    exact congrArg Fin.val ((F.insertDiscrete l).blockIdx_eq_of_mem (i := ⟨j.val, by simp⟩) hmem)
  · have hmem : y.succ ∈ (F.insertDiscrete l).1[j.val + 1]'(by simp) := by
      simp only [insertDiscrete_val]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, show j.val + 1 - l.val = (j.val - l.val) + 1 by omega,
        List.getElem_cons_succ, List.getElem_map, List.getElem_drop, succ_mem_succBlock]
      have hidx : l.val + (j.val - l.val) = j.val := by omega
      simpa only [hidx, Fin.getElem_fin] using hyj
    exact congrArg Fin.val
      ((F.insertDiscrete l).blockIdx_eq_of_mem (i := ⟨j.val + 1, by simp⟩) hmem)

/-- Block index of a shifted letter `y.succ` after `insertIntoGroup`. -/
theorem blockIdx_insertIntoGroup_succ {n : ℕ} (F : PermFacet n) (l : Fin F.1.length)
    (y : Fin (n + 1)) :
    ((F.insertIntoGroup l).blockIdx y.succ).val = (F.blockIdx y).val := by
  set j := F.blockIdx y
  have hyj : y ∈ F.1[j] := F.mem_getElem_blockIdx y
  have hmem : y.succ ∈ (F.insertIntoGroup l).1[j.val]'(by simp) := by
    simp only [insertIntoGroup_val]
    have hlen : (List.map succBlock (F.1.take l.val)).length = l.val := by simp
    rcases lt_trichotomy j.val l.val with hjl | hjl | hjl
    · rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_map, List.getElem_take, succ_mem_succBlock]
      exact hyj
    · rw [List.getElem_append_right (by omega)]
      simp only [hlen, hjl, Nat.sub_self, List.getElem_cons_zero, Finset.mem_insert,
        succ_mem_succBlock]
      right; exact (Fin.ext hjl : j = l) ▸ hyj
    · rw [List.getElem_append_right (by omega)]
      have hsub : j.val - (List.map succBlock (F.1.take l.val)).length =
          (j.val - l.val - 1) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_drop,
        succ_mem_succBlock]
      have hidx : l.val + 1 + (j.val - l.val - 1) = j.val := by omega
      simpa only [hidx, Fin.getElem_fin] using hyj
  exact congrArg Fin.val ((F.insertIntoGroup l).blockIdx_eq_of_mem (i := ⟨j.val, by simp⟩) hmem)

/-- Exhaustive extension classification: every `G : PermFacet (n + 1)` restricting to `F` equals
either `F.insertDiscrete l` or `F.insertIntoGroup l` for a unique index `l`. -/
theorem eq_insertDiscrete_or_insertIntoGroup {n : ℕ} {G : PermFacet (n + 1)} {F : PermFacet n}
    (h : G.restrictPred = F) :
    (∃ l : Fin (F.1.length + 1), G = F.insertDiscrete l) ∨
      (∃ l : Fin F.1.length, G = F.insertIntoGroup l) := by
  obtain ⟨i, hi0⟩ := G.exists_block_mem 0
  have hsplit : G.1 = G.1.take i.val ++ G.1[i] :: G.1.drop (i.val + 1) := by simp
  have hnot0 : ∀ (L : List (Finset (Fin (n + 2)))),
      (L = G.1.take i.val ∨ L = G.1.drop (i.val + 1)) →
      ∀ B ∈ L, (0 : Fin (n + 2)) ∉ B := by
    intro L hL B hB h0B
    rcases hL with rfl | rfl
    · rcases List.getElem_of_mem hB with ⟨j, hj, rfl⟩
      have hjlt : j < i.val := by rw [List.length_take] at hj; omega
      have h0' : (0 : Fin (n + 2)) ∈ G.1[j]'(hjlt.trans i.isLt) := by simpa using h0B
      have hjeq := congrArg Fin.val
        (G.eq_of_mem_getElem (i := ⟨j, hjlt.trans i.isLt⟩) (j := i) h0' hi0)
      dsimp at hjeq; omega
    · rcases List.getElem_of_mem hB with ⟨j, hj, rfl⟩
      have hjlt : i.val + 1 + j < G.1.length := by rw [List.length_drop] at hj; omega
      have h0' : (0 : Fin (n + 2)) ∈ G.1[i.val + 1 + j]'hjlt := by simpa using h0B
      have hjeq := congrArg Fin.val
        (G.eq_of_mem_getElem (i := ⟨i.val + 1 + j, hjlt⟩) (j := i) h0' hi0)
      dsimp at hjeq; omega
  have hfilt : ∀ (L : List (Finset (Fin (n + 2)))), (∀ B ∈ L, B.Nonempty) →
      (∀ B ∈ L, (0 : Fin (n + 2)) ∉ B) →
      (L.map (pullBlock Fin.succ)).filter (fun B ↦ decide B.Nonempty) =
        L.map (pullBlock Fin.succ) ∧
      (L.map (pullBlock Fin.succ)).map succBlock = L := by
    intro L hne h0L
    refine ⟨List.filter_eq_self.2 fun B hB ↦ ?_, ?_⟩
    · rcases List.mem_map.1 hB with ⟨C, hC, rfl⟩
      obtain ⟨y, hy⟩ := hne C hC
      have hy0 : y ≠ 0 := fun hy0 ↦ h0L C hC (hy0 ▸ hy)
      exact decide_eq_true ⟨y.pred hy0, by simp [Fin.succ_pred, hy]⟩
    · rw [List.map_map]
      conv_rhs => rw [← List.map_id L]
      exact List.map_congr_left fun B hB ↦ succBlock_pullBlock_of_notMem (h0L B hB)
  have h1 := hfilt (G.1.take i.val) (fun B hB ↦ G.nonempty_of_mem (List.mem_of_mem_take hB))
    (hnot0 _ (Or.inl rfl))
  have h2 := hfilt (G.1.drop (i.val + 1)) (fun B hB ↦ G.nonempty_of_mem (List.mem_of_mem_drop hB))
    (hnot0 _ (Or.inr rfl))
  have hFval : F.1 = (G.1.take i.val).map (pullBlock Fin.succ) ++
      ([pullBlock Fin.succ G.1[i]].filter fun B ↦ decide B.Nonempty) ++
      (G.1.drop (i.val + 1)).map (pullBlock Fin.succ) := by
    rw [← h, restrictPred_val]
    have hsp : G.1 = G.1.take i.val ++ [G.1[i]] ++ G.1.drop (i.val + 1) := by simp
    conv_lhs => rw [hsp]
    simp only [List.map_append, List.filter_append, List.map_cons, List.map_nil, h1.1, h2.1]
  have hlen1 : ((G.1.take i.val).map (pullBlock Fin.succ)).length = i.val := by simp
  by_cases hne : (pullBlock Fin.succ G.1[i]).Nonempty
  · right
    have hF' : F.1 = (G.1.take i.val).map (pullBlock Fin.succ) ++
        pullBlock Fin.succ G.1[i] :: (G.1.drop (i.val + 1)).map (pullBlock Fin.succ) := by
      simpa only [List.filter_cons, decide_eq_true hne, ↓reduceIte, List.filter_nil,
        List.append_assoc, List.singleton_append] using hFval
    have hiF : i.val < F.1.length := by rw [hF']; simp
    refine ⟨⟨i.val, hiF⟩, Subtype.ext ?_⟩
    have hFt : F.1.take i.val = (G.1.take i.val).map (pullBlock Fin.succ) := by
      rw [hF', List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hFd : F.1.drop (i.val + 1) = (G.1.drop (i.val + 1)).map (pullBlock Fin.succ) := by
      rw [hF', List.drop_append, hlen1, List.drop_of_length_le (by omega), List.nil_append,
        show i.val + 1 - i.val = 1 by omega, List.drop_succ_cons, List.drop_zero]
    have hFi : F.1[(⟨i.val, hiF⟩ : Fin F.1.length)] = pullBlock Fin.succ G.1[i] := by
      simp only [Fin.getElem_fin]
      rw [List.getElem_of_eq hF', List.getElem_append_right (by omega)]
      simp only [hlen1, Nat.sub_self, List.getElem_cons_zero, Fin.getElem_fin]
    rw [insertIntoGroup_val, hFt, hFd, hFi, h1.2, h2.2,
      insert_zero_succBlock_pullBlock_of_mem hi0]
    exact hsplit
  · left
    have hpe : pullBlock Fin.succ G.1[i] = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have hGi : G.1[i] = {0} := by
      rw [← insert_zero_succBlock_pullBlock_of_mem hi0, hpe]; ext y; simp
    have hF' : F.1 = (G.1.take i.val).map (pullBlock Fin.succ) ++
        (G.1.drop (i.val + 1)).map (pullBlock Fin.succ) := by
      simpa only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil] using hFval
    have hiF : i.val < F.1.length + 1 := by rw [hF']; simp
    refine ⟨⟨i.val, hiF⟩, Subtype.ext ?_⟩
    have hFt : F.1.take i.val = (G.1.take i.val).map (pullBlock Fin.succ) := by
      rw [hF', List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hFd : F.1.drop i.val = (G.1.drop (i.val + 1)).map (pullBlock Fin.succ) := by
      rw [hF', List.drop_append, hlen1, List.drop_of_length_le (by omega), List.nil_append,
        Nat.sub_self, List.drop_zero]
    rw [insertDiscrete_val, hFt, hFd, h1.2, h2.2, ← hGi]
    exact hsplit

end PermFacet

end

end Papers.arxiv_2407_10891
