module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15785.Defs
public import PaperLib.GroupTheory.Sequenceable.ProductInt

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Zigzag Ordering and Sign-Action Helpers for `ℤ ⋊[φ] H`

Auxiliary definitions and lemmas for the zigzag ordering on flipping elements and subinterval
product signs in `(Multiplicative ℤ) ⋊[φ] (Multiplicative H)` under Property `(*)`.
-/

public section

namespace Papers.arxiv_2407_15785

open Multiplicative (toAdd ofAdd)

/-- Shorthand for the semidirect product `(Multiplicative ℤ) ⋊[φ] (Multiplicative H)`. -/
abbrev Sdp {H : Type*} [AddCommGroup H]
    (φ : Multiplicative H →* MulAut (Multiplicative ℤ)) :=
  (Multiplicative ℤ) ⋊[φ] (Multiplicative H)

section SignSemidirectHelpers
variable {H : Type*} [AddCommGroup H] {φ : Multiplicative H →* MulAut (Multiplicative ℤ)}

/-- Automorphism of `Sdp φ` negating the `ℤ`-coordinate while fixing `H`. -/
def negLeftAut (φ : Multiplicative H →* MulAut (Multiplicative ℤ)) : Sdp φ ≃* Sdp φ where
  toFun x := ⟨x.left⁻¹, x.right⟩; invFun x := ⟨x.left⁻¹, x.right⟩
  left_inv _ := SemidirectProduct.ext (inv_inv _) rfl
  right_inv _ := SemidirectProduct.ext (inv_inv _) rfl
  map_mul' x y := SemidirectProduct.ext (by
    change (x.left * φ x.right y.left)⁻¹ = x.left⁻¹ * φ x.right y.left⁻¹; rw [mul_inv, map_inv]) rfl
theorem toAdd_negLeftAut_left (x : Sdp φ) :
    toAdd (negLeftAut φ x).left = -toAdd x.left := by
  change toAdd x.left⁻¹ = -toAdd x.left; rw [toAdd_inv]
theorem negLeftAut_right (x : Sdp φ) : (negLeftAut φ x).right = x.right := by rfl
@[simp] theorem negLeftAut_apply (x : Sdp φ) :
    negLeftAut φ x = ⟨x.left⁻¹, x.right⟩ := by rfl
theorem isSubsetSequenceable_of_negLeftAut [DecidableEq (Sdp φ)] (S : Finset (Sdp φ))
    (h : IsSubsetSequenceable ((S.image (negLeftAut φ) : Finset (Sdp φ)) : Set (Sdp φ))) :
    IsSubsetSequenceable (S : Set (Sdp φ)) :=
  ((negLeftAut φ).isSubsetSequenceable_image (S : Set _)).mp
    ((by ext x; simp : (negLeftAut φ) '' (S : Set (Sdp φ)) =
      ((S.image (negLeftAut φ) : Finset _) : Set _)) ▸ h)
theorem right_eq_one_of_toAdd_eq_zero {x : Sdp φ} (h : toAdd x.right = 0) :
    x.right = 1 := toAdd.injective (by simpa using h)
theorem injOn_toAdd_right_union [DecidableEq (Sdp φ)] {A B : Finset (Sdp φ)} {c₁ c₂ : ℤ}
    (hA : ∀ x ∈ A, φ x.right ≠ 1 ∧ toAdd x.left = c₁)
    (hB : ∀ x ∈ B, φ x.right = 1 ∧ toAdd x.left = c₂) :
    Set.InjOn (fun x : Sdp φ ↦ toAdd x.right) (A ∪ B : Finset _) := fun x hx y hy hxy ↦ by
  have hr : x.right = y.right := toAdd.injective hxy
  simp only [Finset.mem_coe, Finset.mem_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact SemidirectProduct.ext (toAdd.injective ((hA x hx).2.trans (hA y hy).2.symm)) hr
  · exact absurd (hr ▸ (hB y hy).1) (hA x hx).1
  · exact absurd (hr.symm ▸ (hB x hx).1) (hA y hy).1
  · exact SemidirectProduct.ext (toAdd.injective ((hB x hx).2.trans (hB y hy).2.symm)) hr

/-- Product of the `±1` action signs along a list in `Sdp φ`. -/
noncomputable def listSign (φ : Multiplicative H →* MulAut (Multiplicative ℤ))
    (l : List (Sdp φ)) : ℤ := (l.map fun x ↦ signCoeff φ x.right).prod
theorem listSign_def (φ : Multiplicative H →* MulAut (Multiplicative ℤ))
    (l : List (Sdp φ)) :
    listSign φ l = (l.map fun x ↦ signCoeff φ x.right).prod := by rfl
@[simp] theorem listSign_nil (φ : Multiplicative H →* MulAut (Multiplicative ℤ)) :
    listSign φ [] = 1 := by rfl
theorem listSign_cons (x : Sdp φ) (xs : List (Sdp φ)) :
    listSign φ (x :: xs) = signCoeff φ x.right * listSign φ xs := by simp [listSign]
theorem listSign_append (l₁ l₂ : List (Sdp φ)) :
    listSign φ (l₁ ++ l₂) = listSign φ l₁ * listSign φ l₂ := by simp [listSign]
theorem listSign_eq_one_or_neg_one (l : List (Sdp φ)) :
    listSign φ l = 1 ∨ listSign φ l = -1 := l.rec (.inl rfl) fun x _ ih ↦ by
  rw [listSign_cons]; rcases signCoeff_eq_one_or_neg_one φ x.right with h | h <;>
    rcases ih with hs | hs <;> simp [h, hs]
theorem prod_ne_one_of_listSign_eq_neg_one (hφ : HasSignAction φ)
    {l : List (Sdp φ)} (hneg : listSign φ l = -1) : l.prod ≠ 1 := by
  have hsc : ∀ l' : List (Sdp φ), signCoeff φ l'.prod.right = listSign φ l' :=
    List.rec (by simp [listSign]) fun x _ ih ↦ by
      rw [List.prod_cons, SemidirectProduct.mul_right, hφ.signCoeff_mul, ih, listSign_cons]
  intro hp; have h := hsc l; rw [hp, SemidirectProduct.one_right, signCoeff_one] at h; omega
theorem prod_ne_one_of_toAdd_left_ne_zero {l : List (Sdp φ)} (h : toAdd l.prod.left ≠ 0) :
    l.prod ≠ 1 := fun e ↦ h (by rw [e, SemidirectProduct.one_left, toAdd_one])
theorem prod_ne_one_of_toAdd_right_ne_zero {l : List (Sdp φ)} (h : toAdd l.prod.right ≠ 0) :
    l.prod ≠ 1 := fun e ↦ h (by rw [e, SemidirectProduct.one_right, toAdd_one])
theorem listSign_eq_of_forall_ne_one :
    ∀ {l : List (Sdp φ)}, (∀ x ∈ l, φ x.right ≠ 1) → listSign φ l = (-1 : ℤ) ^ l.length
  | [], _ => by simp [listSign]
  | x :: _, hl => by
    rw [listSign_cons, signCoeff_of_ne_one (hl x List.mem_cons_self), List.length_cons,
      listSign_eq_of_forall_ne_one fun y hy ↦ hl y (List.mem_cons_of_mem _ hy), pow_succ']
theorem listSign_odd_eq_neg_one {l : List (Sdp φ)} (hl : ∀ x ∈ l, φ x.right ≠ 1)
    (hodd : l.length % 2 = 1) : listSign φ l = -1 := by
  rw [listSign_eq_of_forall_ne_one hl, ← Nat.div_add_mod l.length 2, hodd, pow_add, pow_mul]
  norm_num
theorem even_length_of_listSign_eq_one {l : List (Sdp φ)} (hl : ∀ x ∈ l, φ x.right ≠ 1)
    (hs : listSign φ l = 1) : l.length % 2 = 0 := by
  by_contra h; have := listSign_odd_eq_neg_one hl (by omega); omega
private lemma toAdd_prod_right_eq_sum (l : List (Sdp φ)) :
    toAdd l.prod.right = (l.map fun x ↦ toAdd x.right).sum := l.rec (by simp) fun _ _ ih ↦ by
  rw [List.prod_cons, SemidirectProduct.mul_right, toAdd_mul, ih, List.map_cons, List.sum_cons]
theorem toAdd_prod_right_eq_finset_sum {l : List (Sdp φ)} {A : Finset (Sdp φ)}
    (hp : l.Perm A.toList) : toAdd l.prod.right = ∑ x ∈ A, toAdd x.right := by
  rw [toAdd_prod_right_eq_sum, (hp.map _).sum_eq, A.sum_map_toList]
theorem toAdd_prod_left_cons (hφ : HasSignAction φ) (x : Sdp φ) (xs : List (Sdp φ)) :
    toAdd (x :: xs).prod.left = toAdd x.left + signCoeff φ x.right * toAdd xs.prod.left := by
  rw [List.prod_cons, SemidirectProduct.mul_left, toAdd_mul, hφ.toAdd_apply, smul_eq_mul]
theorem toAdd_prod_left_append (hφ : HasSignAction φ) (l₁ l₂ : List (Sdp φ)) :
    toAdd (l₁ ++ l₂).prod.left = toAdd l₁.prod.left + listSign φ l₁ * toAdd l₂.prod.left :=
  l₁.rec (by simp [listSign]) fun _ _ ih ↦ by
    rw [List.cons_append, toAdd_prod_left_cons hφ, ih, listSign_cons, toAdd_prod_left_cons hφ]
    ring
theorem listSign_eq_one_of_forall_eq_one {l : List (Sdp φ)}
    (hl : ∀ x ∈ l, φ x.right = 1) : listSign φ l = 1 := List.prod_eq_one fun _ h ↦ by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact signCoeff_of_eq_one (hl x hx)
theorem toAdd_prod_left_le_of_forall (hφ : HasSignAction φ) :
    ∀ {l : List (Sdp φ)}, (∀ x ∈ l, φ x.right = 1 ∧ toAdd x.left ≤ 0) →
      toAdd l.prod.left ≤ 0 ∧ ((∃ x ∈ l, toAdd x.left < 0) → toAdd l.prod.left < 0)
  | [], _ => ⟨by simp, fun ⟨_, h, _⟩ ↦ by simp at h⟩
  | x :: _, hl => by
    have hx := hl x List.mem_cons_self
    have ih := toAdd_prod_left_le_of_forall hφ fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    rw [toAdd_prod_left_cons hφ, signCoeff_of_eq_one hx.1, one_mul]
    exact ⟨add_nonpos hx.2 ih.1, fun ⟨y, hy, hy0⟩ ↦ (List.mem_cons.mp hy).elim
      (fun e ↦ add_neg_of_neg_of_nonpos (e ▸ hy0) ih.1)
      fun hm ↦ add_neg_of_nonpos_of_neg hx.2 (ih.2 ⟨y, hm, hy0⟩)⟩
theorem toAdd_prod_left_pos_of_forall (hφ : HasSignAction φ) {l : List (Sdp φ)}
    (hl : ∀ x ∈ l, φ x.right = 1 ∧ 0 ≤ toAdd x.left) (hex : ∃ x ∈ l, 0 < toAdd x.left) :
    0 < toAdd l.prod.left := by
  have hneg := (toAdd_prod_left_le_of_forall hφ (l := l.map (negLeftAut φ)) fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact ⟨(hl x hx).1, by rw [toAdd_negLeftAut_left]; linarith [(hl x hx).2]⟩).2
    (let ⟨x, hx, _⟩ := hex; ⟨negLeftAut φ x, List.mem_map.mpr ⟨x, hx, rfl⟩,
      by rw [toAdd_negLeftAut_left]; linarith⟩)
  rw [← map_list_prod (negLeftAut φ) l, toAdd_negLeftAut_left] at hneg; linarith
theorem filter_pred_sign_and_left (hφ : HasSignAction φ) (p : Sdp φ → Bool)
    (hp : ∀ x, p x = true ↔ φ x.right ≠ 1) : ∀ {l : List (Sdp φ)},
    listSign φ (l.filter p) = listSign φ l ∧
    ((∀ x ∈ l, φ x.right = 1 → toAdd x.left = 0) →
      toAdd (l.filter p).prod.left = toAdd l.prod.left)
  | [] => ⟨rfl, fun _ ↦ rfl⟩
  | x :: xs => by
    have ih := filter_pred_sign_and_left hφ p hp (l := xs)
    by_cases hx : φ x.right = 1
    · have hf : p x = false := Bool.eq_false_iff.mpr fun ht ↦ (hp x).mp ht hx
      refine ⟨by rw [List.filter_cons_of_neg (by simp [hf]), ih.1, listSign_cons,
          signCoeff_of_eq_one hx, one_mul], fun hl ↦ by
        rw [List.filter_cons_of_neg (by simp [hf]),
          ih.2 fun y hy ↦ hl y (List.mem_cons_of_mem _ hy), toAdd_prod_left_cons hφ,
          hl x List.mem_cons_self hx, signCoeff_of_eq_one hx, one_mul, zero_add]⟩
    · refine ⟨by rw [List.filter_cons_of_pos ((hp x).mpr hx), listSign_cons, listSign_cons, ih.1],
        fun hl ↦ by rw [List.filter_cons_of_pos ((hp x).mpr hx), toAdd_prod_left_cons hφ,
          toAdd_prod_left_cons hφ, ih.2 fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)]⟩

/-- Closed index subinterval `[i, j]` of a list `L`. -/
def subList {α : Type*} (L : List α) (i j : ℕ) : List α := (L.take (j + 1)).drop i
theorem subList_def {α : Type*} (L : List α) (i j : ℕ) :
    subList L i j = (L.take (j + 1)).drop i := by rfl
@[simp] theorem subList_zero_len_sub_one {α : Type*} (L : List α) (hL : 0 < L.length) :
    subList L 0 (L.length - 1) = L := by
  rw [subList_def, Nat.sub_add_cancel hL, List.take_length, List.drop_zero]
theorem subList_length {α : Type*} {L : List α} {i j : ℕ} (hj : j < L.length) :
    (subList L i j).length = j + 1 - i := by
  dsimp only [subList]; rw [List.length_drop, List.length_take_of_le (by omega)]
theorem subList_mem {α : Type*} {L : List α} {i j : ℕ} {x : α} (hx : x ∈ subList L i j) :
    x ∈ L := List.mem_of_mem_take (List.mem_of_mem_drop hx)
theorem subList_getElem {α : Type*} {L : List α} {i j : ℕ} (hj : j < L.length) {k : ℕ}
    (hk : k < (subList L i j).length) :
    (subList L i j)[k] = L[i + k]'(by rw [subList_length hj] at hk; omega) := by
  dsimp only [subList] at hk ⊢; rw [List.getElem_drop, List.getElem_take]
theorem getElem_mem_subList {α : Type*} (L : List α) {i j k : ℕ} (hi : i ≤ k) (hk : k ≤ j)
    (hj : j < L.length) : L[k] ∈ subList L i j :=
  have h : L[k] = (subList L i j)[k - i]'(by rw [subList_length hj]; omega) := by
    rw [subList_getElem hj]; congr 1; omega
  h ▸ List.getElem_mem _
theorem subList_singleton {α : Type*} (L : List α) {j : ℕ} (hj : j < L.length) :
    subList L j j = [L[j]] := List.ext_getElem (by rw [subList_length hj]; simp) fun k h1 h2 ↦ by
  have : k = 0 := by simp at h2; omega
  subst this; rw [subList_getElem hj h1]; simp
theorem subList_append_left {α : Type*} (A B : List α) {i j : ℕ} (hj : j < A.length) :
    subList (A ++ B) i j = subList A i j := by
  dsimp only [subList]; rw [List.take_append_of_le_length (by omega)]
theorem subList_append_right {α : Type*} (A B : List α) {i j : ℕ}
    (hi : A.length ≤ i) (hij : i ≤ j) :
    subList (A ++ B) i j = subList B (i - A.length) (j - A.length) := by
  dsimp only [subList]; rw [List.take_append, List.take_of_length_le (by omega), List.drop_append,
    List.drop_eq_nil_iff.mpr hi, List.nil_append,
    show j + 1 - A.length = j - A.length + 1 by omega]
theorem subList_append_cross {α : Type*} (A B : List α) {i j : ℕ}
    (hi : i < A.length) (hj : A.length ≤ j) :
    subList (A ++ B) i j = A.drop i ++ B.take (j - A.length + 1) := by
  dsimp only [subList]; rw [List.take_append, List.take_of_length_le (by omega), List.drop_append,
    show i - A.length = 0 by omega, List.drop_zero,
    show j + 1 - A.length = j - A.length + 1 by omega]
theorem subList_filter_append3 {α : Type*} (C Y Z : List α) (p : α → Bool)
    (hY : ∀ x ∈ Y, p x = true) (hZ : ∀ x ∈ Z, p x = false) (hYne : 0 < Y.length)
    {i j : ℕ} (hij : i ≤ j) (hjC : C.length ≤ j) (hiCY : i < C.length + Y.length) :
    (subList (C ++ Y ++ Z) i j).filter p =
      (if i < C.length then (C.drop i).filter p else []) ++
        subList Y (i - C.length) (min j (C.length + Y.length - 1) - C.length) := by
  have hZf (l' : List α) (h : ∀ x ∈ l', p x = false) : l'.filter p = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [h x hx]
  have hYt : Y.take (j + 1 - C.length) =
      Y.take (min j (C.length + Y.length - 1) - C.length + 1) := by
    rcases le_or_gt (j + 1 - C.length) Y.length with h | h
    · congr 1; omega
    · rw [List.take_of_length_le h.le, show min j (C.length + Y.length - 1) - C.length + 1 =
        Y.length by omega, List.take_length]
  dsimp only [subList]; rw [List.take_append, List.take_append, List.take_of_length_le (by omega),
    List.length_append, List.append_assoc,
    show j + 1 - (C.length + Y.length) = j + 1 - C.length - Y.length by omega]
  split_ifs with hiC
  · rw [List.drop_append_of_le_length hiC.le, List.filter_append, List.filter_append,
      hZf _ fun x hx ↦ hZ x (List.mem_of_mem_take hx), List.append_nil,
      List.filter_eq_self.mpr fun x hx ↦ hY x (List.mem_of_mem_take hx),
      show i - C.length = 0 by omega, List.drop_zero, hYt]
  · rw [List.nil_append, List.drop_append, List.drop_eq_nil_iff.mpr (by omega : C.length ≤ i),
      List.nil_append, List.drop_append_of_le_length (by rw [List.length_take]; omega),
      List.filter_append, hZf _ fun x hx ↦ hZ x (List.mem_of_mem_take hx), List.append_nil,
      List.filter_eq_self.mpr fun x hx ↦
        hY x (List.mem_of_mem_take (List.mem_of_mem_drop hx)), hYt]

theorem perm_toList_erase [DecidableEq (Sdp φ)] {A : Finset (Sdp φ)} {x : Sdp φ}
    (hx : x ∈ A) : (x :: (A.erase x).toList).Perm A.toList :=
  (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨fun h ↦ Finset.notMem_erase x A
    (Finset.mem_toList.mp h), (A.erase x).nodup_toList⟩) A.nodup_toList).mpr fun y ↦ by
    simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨_, h⟩) <;> assumption, fun hy ↦ by by_cases e : y = x <;> simp_all⟩
theorem perm_toList_union [DecidableEq (Sdp φ)] {A B : Finset (Sdp φ)} (h : Disjoint A B) :
    (A ∪ B).toList.Perm (A.toList ++ B.toList) :=
  (List.perm_ext_iff_of_nodup (A ∪ B).nodup_toList (List.nodup_append.mpr ⟨A.nodup_toList,
    B.nodup_toList, fun _ ha _ hb e ↦ Finset.disjoint_left.mp h
      (Finset.mem_toList.mp ha) (e ▸ Finset.mem_toList.mp hb)⟩)).mpr fun _ ↦ by
    simp only [List.mem_append, Finset.mem_toList, Finset.mem_union]
theorem isSubsetSequenceable_of_nodup_list {S : Finset (Sdp φ)} (L : List (Sdp φ))
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ S) (hsub : ∀ i j : ℕ, i ≤ j → j < L.length →
      ¬(i = 0 ∧ j + 1 = L.length) → (subList L i j).prod ≠ 1) :
    IsSubsetSequenceable (S : Set (Sdp φ)) := by
  let a : Fin L.length → Sdp φ := fun i ↦ L[i.1]
  refine ⟨L.length, a, fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h), ?_,
    (isSubsetSequencing_iff_forall_subinterval_list_prod_ne_one a).mpr fun i j hij hj hnot ↦ ?_⟩
  · ext x; simp only [Set.mem_range, SetLike.mem_coe, a, ← hmem]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem i.2, fun hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; exact ⟨⟨k, hk⟩, rfl⟩⟩
  · change (subList (List.ofFn a) i j).prod ≠ 1
    rw [show List.ofFn a = L from List.ext_getElem (by simp) fun _ _ _ ↦ by simp [a]]
    exact hsub i j hij hj hnot
theorem exists_list_of_injOn_right (hH : GrahamSubsetConjectureFor H) (T : Finset (Sdp φ))
    (h0 : ∀ x ∈ T, toAdd x.right ≠ 0)
    (hinj : Set.InjOn (fun x : Sdp φ ↦ toAdd x.right) (T : Set _)) :
    ∃ L : List (Sdp φ), L.Perm T.toList ∧ ∀ i j : ℕ, i ≤ j → j < L.length →
      ¬(i = 0 ∧ j + 1 = L.length) → toAdd (subList L i j).prod.right ≠ 0 := by
  classical
  obtain ⟨n, b, hb⟩ := hH (T.image fun x ↦ toAdd x.right) fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨x, hx, hx0⟩; exact h0 x hx hx0
  have hmb (k : Fin n) : ∃ x ∈ T, toAdd x.right = b k := Finset.mem_image.mp
    (by rw [← SetLike.mem_coe, ← hb.range_eq]; exact Set.mem_range_self k)
  let c : Fin n → Sdp φ := fun k ↦ Classical.choose (hmb k)
  have hcm (k) : c k ∈ T := (Classical.choose_spec (hmb k)).1
  have hcr (k) : toAdd (c k).right = b k := (Classical.choose_spec (hmb k)).2
  let L := List.ofFn c; have hlen : L.length = n := List.length_ofFn
  have hnd : L.Nodup :=
    List.nodup_ofFn.mpr fun i j hij ↦ hb.injective (by rw [← hcr i, ← hcr j, hij])
  have hmem : ∀ x, x ∈ L ↔ x ∈ T := fun x ↦
    ⟨fun hx ↦ by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx; exact hcm k, fun hx ↦ by
      obtain ⟨k, hk⟩ := (hb.range_eq ▸ Finset.mem_image_of_mem _ hx : toAdd x.right ∈ Set.range b)
      exact (hinj (hcm k) hx ((hcr k).trans hk)) ▸ List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  refine ⟨L, (List.perm_ext_iff_of_nodup hnd T.nodup_toList).mpr
    (fun x ↦ by rw [hmem, Finset.mem_toList]), fun i j hij hj hnot ↦ ?_⟩
  rw [subList, toAdd_prod_right_eq_sum, List.map_drop, List.map_take,
    show L.map (fun x ↦ toAdd x.right) = List.ofFn b by
      simp only [L, List.map_ofFn]; exact congrArg List.ofFn (funext hcr)]
  exact (isAddSubsetSequencing_iff_forall_subinterval_list_sum_ne_zero b).mp
    ⟨hb.partialSum_injective, fun _ hi ↦ hb.partialSum_ne_zero hi⟩
    i j hij (hlen ▸ hj) (by simpa [hlen] using hnot)
theorem isSubsetSequenceable_of_injOn_right (hH : GrahamSubsetConjectureFor H)
    (T : Finset (Sdp φ)) (h0 : ∀ x ∈ T, toAdd x.right ≠ 0)
    (hinj : Set.InjOn (fun x : Sdp φ ↦ toAdd x.right) (T : Set _)) :
    IsSubsetSequenceable (T : Set (Sdp φ)) :=
  let ⟨L, hp, hsub⟩ := exists_list_of_injOn_right hH T h0 hinj
  isSubsetSequenceable_of_nodup_list L (hp.nodup_iff.mpr T.nodup_toList)
    (fun _ ↦ hp.mem_iff.trans Finset.mem_toList) fun i j hij hj hnot ↦
    prod_ne_one_of_toAdd_right_ne_zero (hsub i j hij hj hnot)
theorem exists_erase_sum_ne_zero [DecidableEq (Sdp φ)] (T : Finset (Sdp φ))
    (hcard : 2 ≤ T.card) (hinj : Set.InjOn (fun x : Sdp φ ↦ toAdd x.right) (T : Set _)) :
    ∃ y₀ ∈ T, ∑ x ∈ T.erase y₀, toAdd x.right ≠ 0 := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  by_cases h1 : toAdd x₁.right = ∑ x ∈ T, toAdd x.right
  · refine ⟨x₂, hx₂, fun hz ↦ ?_⟩; have hs := Finset.add_sum_erase T (fun x ↦ toAdd x.right) hx₂
    rw [hz, add_zero] at hs; exact hne (hinj hx₁ hx₂ (h1.trans hs.symm))
  · refine ⟨x₁, hx₁, fun hz ↦ ?_⟩; have hs := Finset.add_sum_erase T (fun x ↦ toAdd x.right) hx₁
    rw [hz, add_zero] at hs; exact h1 hs
end SignSemidirectHelpers

section ZigzagAndAltSum
variable {H : Type*} [AddCommGroup H] {φ : Multiplicative H →* MulAut (Multiplicative ℤ)}

/-- Alternating pair sum `∑_{t < m} (f(a + 2t) - f(a + 2t + 1))`. -/
def altPairs (f : ℕ → ℤ) (a m : ℕ) : ℤ :=
  ∑ t ∈ Finset.range m, (f (a + 2 * t) - f (a + 2 * t + 1))
theorem altPairs_def (f : ℕ → ℤ) (a m : ℕ) :
    altPairs f a m = ∑ t ∈ Finset.range m, (f (a + 2 * t) - f (a + 2 * t + 1)) := by rfl
theorem altPairs_neg (f : ℕ → ℤ) (a m : ℕ) :
    altPairs (fun k ↦ -f k) a m = -altPairs f a m := by
  rw [altPairs_def, altPairs_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem list_prod_flip_even_eq_altPairs (hφ : HasSignAction φ) (f : ℕ → ℤ) (a m : ℕ)
    (l : List (Sdp φ)) (hlen : l.length = 2 * m) (hF : ∀ x ∈ l, φ x.right ≠ 1)
    (hf : ∀ k (hk : k < l.length), toAdd l[k].left = f (a + k)) :
    listSign φ l = 1 ∧ toAdd l.prod.left = altPairs f a m := by
  induction m generalizing a l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [listSign, altPairs]
  | succ m ih =>
    rcases l with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hx₀ := hF x₀ List.mem_cons_self; have hx₁ := hF x₁ (by simp)
      obtain ⟨hs_r, hl_r⟩ := ih (a + 2) rest (by simp only [List.length_cons] at hlen; omega)
        (fun x hx ↦ hF x (by simp [hx])) fun k hk ↦ by
          have h := hf (k + 2) (by simp only [List.length_cons]; omega)
          simp only [List.getElem_cons_succ] at h
          rwa [show a + (k + 2) = a + 2 + k by omega] at h
      have hl0 : toAdd x₀.left = f a := hf 0 (by simp)
      have hl1 : toAdd x₁.left = f (a + 1) := hf 1 (by simp)
      have hstep : altPairs f a (m + 1) = altPairs f (a + 2) m + (f a - f (a + 1)) := by
        rw [altPairs, altPairs, Finset.sum_range_succ', Nat.mul_zero, Nat.add_zero]; congr 1
        exact Finset.sum_congr rfl fun t _ ↦ by rw [show a + 2 * (t + 1) = a + 2 + 2 * t by omega]
      refine ⟨by rw [listSign_cons, listSign_cons, signCoeff_of_ne_one hx₀,
        signCoeff_of_ne_one hx₁, hs_r]; ring, ?_⟩
      rw [toAdd_prod_left_cons hφ, toAdd_prod_left_cons hφ, signCoeff_of_ne_one hx₀,
        signCoeff_of_ne_one hx₁, hl0, hl1, hl_r, hstep]; ring
theorem altPairs_ne_zero_of_zigzag {f : ℕ → ℤ} {c : ℤ} {N a m : ℕ}
    (hev : ∀ k < N, k % 2 = 0 → f k ≤ c) (hod : ∀ k < N, k % 2 = 1 → c ≤ f k)
    (hbd : a + 2 * m ≤ N) (hne : ∃ k, a ≤ k ∧ k < a + 2 * m ∧ f k ≠ c) : altPairs f a m ≠ 0 := by
  obtain ⟨k, hak, hkb, hfk⟩ := hne; let t₀ := (k - a) / 2
  have hgo (s : ℤ) (h0 : ∀ t < m, 0 ≤ s * (f (a + 2 * t) - f (a + 2 * t + 1)))
      (hp : 0 < s * (f (a + 2 * t₀) - f (a + 2 * t₀ + 1))) : altPairs f a m ≠ 0 := by
    have hs := Finset.sum_pos' (s := Finset.range m)
      (fun t ht ↦ h0 t (Finset.mem_range.mp ht)) ⟨t₀, Finset.mem_range.mpr (by omega), hp⟩
    rw [← Finset.mul_sum] at hs; exact right_ne_zero_of_mul hs.ne'
  have hpair (t : ℕ) (ht : t < m) : (a % 2 = 0 → f (a + 2 * t) ≤ c ∧ c ≤ f (a + 2 * t + 1)) ∧
      (a % 2 = 1 → c ≤ f (a + 2 * t) ∧ f (a + 2 * t + 1) ≤ c) :=
    ⟨fun ha ↦ ⟨hev _ (by omega) (by omega), hod _ (by omega) (by omega)⟩,
     fun ha ↦ ⟨hod _ (by omega) (by omega), hev _ (by omega) (by omega)⟩⟩
  have ht₀ : t₀ < m := by omega
  have hk_eq : a + 2 * t₀ = k ∨ a + 2 * t₀ + 1 = k := by omega
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · refine hgo (-1) (fun t ht ↦ by have := (hpair t ht).1 ha; omega) ?_
    have := (hpair t₀ ht₀).1 ha; rcases hk_eq with he | he <;> simp only [he] at this ⊢ <;> omega
  · refine hgo 1 (fun t ht ↦ by have := (hpair t ht).2 ha; omega) ?_
    have := (hpair t₀ ht₀).2 ha; rcases hk_eq with he | he <;> simp only [he] at this ⊢ <;> omega

private def zIdx (ℓ i : ℕ) : ℕ :=
  if ℓ % 2 = 0 then if i % 2 = 0 then ℓ / 2 - 1 - i / 2 else ℓ / 2 + i / 2
  else if i % 2 = 0 then ℓ / 2 - i / 2 else ℓ / 2 + 1 + i / 2
private lemma zIdx_lt {ℓ i : ℕ} (hi : i < ℓ) : zIdx ℓ i < ℓ := by
  dsimp [zIdx]; split_ifs <;> omega
private lemma zIdx_injOn (ℓ : ℕ) : Set.InjOn (zIdx ℓ) {i | i < ℓ} := fun i hi j hj hij ↦ by
  change i < ℓ at hi; change j < ℓ at hj; dsimp [zIdx] at hij; split_ifs at hij <;> omega
private noncomputable def sortedF (F : Finset (Sdp φ)) : List (Sdp φ) :=
  F.toList.insertionSort (fun x y ↦ toAdd x.left ≤ toAdd y.left)
private lemma sortedF_length (F : Finset (Sdp φ)) :
    (sortedF F).length = F.card := by simp [sortedF]
private lemma sortedF_nodup (F : Finset (Sdp φ)) : (sortedF F).Nodup :=
  (List.perm_insertionSort _ F.toList).nodup_iff.mpr F.nodup_toList
private lemma sortedF_mem (F : Finset (Sdp φ)) (x : Sdp φ) : x ∈ sortedF F ↔ x ∈ F := by
  rw [sortedF, List.mem_insertionSort, Finset.mem_toList]
private lemma sortedF_mono (F : Finset (Sdp φ)) {a b : ℕ} (hab : a ≤ b)
    (hb : b < (sortedF F).length) : toAdd (sortedF F)[a].left ≤ toAdd (sortedF F)[b].left := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · let r : Sdp φ → Sdp φ → Prop := fun x y ↦ toAdd x.left ≤ toAdd y.left
    have : Std.Total r := ⟨fun x y ↦ le_total (toAdd x.left) (toAdd y.left)⟩
    have : IsTrans _ r := ⟨fun _ _ _ ↦ le_trans⟩
    have hb' : b < (F.toList.insertionSort r).length := by simpa [sortedF, r] using hb
    exact List.pairwise_iff_getElem.mp
      (List.pairwise_insertionSort r F.toList) a b (by omega) hb' hlt
/-- Outward zigzag enumeration of a finite subset `F ⊆ Sdp φ` sorted by `toAdd x.left`. -/
noncomputable def zigzagSeq (F : Finset (Sdp φ)) (i : Fin F.card) : Sdp φ :=
  (sortedF F)[zIdx F.card i.1]'((sortedF_length F).symm ▸ zIdx_lt i.2)
theorem zigzagSeq_mem (F : Finset (Sdp φ)) (i : Fin F.card) : zigzagSeq F i ∈ F :=
  (sortedF_mem F _).mp (List.getElem_mem _)
private lemma zigzagSeq_injective (F : Finset (Sdp φ)) : Function.Injective (zigzagSeq F) :=
  fun i j h ↦ Fin.ext
    (zIdx_injOn F.card i.2 j.2 ((List.Nodup.getElem_inj_iff (sortedF_nodup F)).mp h))
private lemma zigzagSeq_surjective (F : Finset (Sdp φ)) :
    ∀ x ∈ F, ∃ i : Fin F.card, zigzagSeq F i = x := fun x hx ↦ by
  let e : Fin F.card → F := fun i ↦ ⟨zigzagSeq F i, zigzagSeq_mem F i⟩
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨fun _ _ h ↦ zigzagSeq_injective F (congrArg Subtype.val h), by simp⟩).2 ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩
private lemma zigzagSeq_even_antitone (F : Finset (Sdp φ)) {i j : Fin F.card} (hij : i.1 ≤ j.1)
    (hi2 : i.1 % 2 = 0) (hj2 : j.1 % 2 = 0) :
    toAdd (zigzagSeq F j).left ≤ toAdd (zigzagSeq F i).left :=
  sortedF_mono F (by dsimp [zIdx]; split_ifs <;> omega) ((sortedF_length F).symm ▸ zIdx_lt i.2)
private lemma zigzagSeq_odd_monotone (F : Finset (Sdp φ)) {i j : Fin F.card} (hij : i.1 ≤ j.1)
    (hi2 : i.1 % 2 = 1) (hj2 : j.1 % 2 = 1) :
    toAdd (zigzagSeq F i).left ≤ toAdd (zigzagSeq F j).left :=
  sortedF_mono F (by dsimp [zIdx]; split_ifs <;> omega) ((sortedF_length F).symm ▸ zIdx_lt j.2)
theorem zigzagSeq_even_le_zero (F : Finset (Sdp φ)) (hF : F.Nonempty) {i : Fin F.card}
    (hi2 : i.1 % 2 = 0) :
    toAdd (zigzagSeq F i).left ≤ toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left :=
  zigzagSeq_even_antitone F (Nat.zero_le i.1) (by simp) hi2
theorem zigzagSeq_zero_le_odd (F : Finset (Sdp φ)) (hF : F.Nonempty) {j : Fin F.card}
    (hj2 : j.1 % 2 = 1) :
    toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left ≤ toAdd (zigzagSeq F j).left :=
  sortedF_mono F (by have := hF.card_pos; dsimp [zIdx]; split_ifs <;> omega)
    ((sortedF_length F).symm ▸ zIdx_lt j.2)

private lemma exists_zigzagDiff (F : Finset (Sdp φ)) (hF : F.Nonempty) :
    ∃ k : ℕ, ∀ hk : k < F.card,
      toAdd (zigzagSeq F ⟨k, hk⟩).left ≠ toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left :=
  ⟨F.card, fun h ↦ absurd h (lt_irrefl _)⟩
/-- Length of the initial constant-`left` prefix of `zigzagSeq F`. -/
noncomputable def zigzagPrefixLen (F : Finset (Sdp φ)) (hF : F.Nonempty) : ℕ :=
  Nat.find (exists_zigzagDiff F hF)
theorem zigzagPrefixLen_pos (F : Finset (Sdp φ)) (hF : F.Nonempty) :
    0 < zigzagPrefixLen F hF := by
  by_contra h0
  exact ((Nat.find_eq_zero _).mp (by omega : zigzagPrefixLen F hF = 0)) hF.card_pos rfl
theorem zigzagPrefixLen_le (F : Finset (Sdp φ)) (hF : F.Nonempty) :
    zigzagPrefixLen F hF ≤ F.card := Nat.find_min' _ fun h ↦ absurd h (lt_irrefl _)
private lemma zigzagPrefixLen_spec (F : Finset (Sdp φ)) (hF : F.Nonempty)
    (hlt : zigzagPrefixLen F hF < F.card) : toAdd (zigzagSeq F ⟨zigzagPrefixLen F hF, hlt⟩).left ≠
      toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left := Nat.find_spec (exists_zigzagDiff F hF) hlt
theorem zigzagPrefixLen_eq_prefix (F : Finset (Sdp φ)) (hF : F.Nonempty) {k : ℕ}
    (hk : k < zigzagPrefixLen F hF) : toAdd (zigzagSeq F ⟨k, hk.trans_le
      (zigzagPrefixLen_le F hF)⟩).left = toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left := by
  by_contra hne; exact Nat.find_min (exists_zigzagDiff F hF) hk fun _ ↦ hne
theorem zigzagPrefixLen_lt_of_nonconst (F : Finset (Sdp φ)) (hF : F.Nonempty)
    (hnc : ¬∃ c : ℤ, ∀ x ∈ F, toAdd x.left = c) : zigzagPrefixLen F hF < F.card := by
  by_contra hge
  have heq : zigzagPrefixLen F hF = F.card := le_antisymm (zigzagPrefixLen_le F hF) (by omega)
  apply hnc; refine ⟨toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left, fun x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := zigzagSeq_surjective F x hx; exact zigzagPrefixLen_eq_prefix F hF (by omega)
/-- Finset of elements in the initial constant-`left` prefix of `zigzagSeq F`. -/
noncomputable def zigzagPrefixFinset [DecidableEq (Sdp φ)]
    (F : Finset (Sdp φ)) (hF : F.Nonempty) : Finset (Sdp φ) :=
  Finset.image (fun i : Fin (zigzagPrefixLen F hF) ↦
    zigzagSeq F ⟨i.1, i.2.trans_le (zigzagPrefixLen_le F hF)⟩) Finset.univ
theorem zigzagSeq_zero_mem_zigzagPrefixFinset [DecidableEq (Sdp φ)]
    (F : Finset (Sdp φ)) (hF : F.Nonempty) :
    zigzagSeq F ⟨0, hF.card_pos⟩ ∈ zigzagPrefixFinset F hF :=
  Finset.mem_image.mpr ⟨⟨0, zigzagPrefixLen_pos F hF⟩, Finset.mem_univ _, rfl⟩
theorem zigzagPrefixFinset_spec [DecidableEq (Sdp φ)] (F : Finset (Sdp φ))
    (hF : F.Nonempty) : let T := zigzagPrefixFinset F hF
    T.card = zigzagPrefixLen F hF ∧ T ⊆ F ∧ (∀ x ∈ T, toAdd x.left =
      toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left) ∧
      Set.InjOn (fun x : Sdp φ ↦ toAdd x.right) (T : Set _) := by
  intro T
  have hcard : T.card = zigzagPrefixLen F hF := by
    dsimp only [T, zigzagPrefixFinset]; exact (Finset.card_image_of_injective Finset.univ
      fun _ _ hij ↦ Fin.ext (Fin.mk.inj (zigzagSeq_injective F hij))).trans (Finset.card_fin _)
  have hc : ∀ x ∈ T, toAdd x.left = toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left := fun x hx ↦ by
    dsimp only [T, zigzagPrefixFinset] at hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact zigzagPrefixLen_eq_prefix F hF i.2
  refine ⟨hcard, fun x hx ↦ ?_, hc, fun x hx y hy hxy ↦ SemidirectProduct.ext
    (toAdd.injective ((hc x hx).trans (hc y hy).symm)) (toAdd.injective hxy)⟩
  dsimp only [T, zigzagPrefixFinset] at hx
  rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; exact zigzagSeq_mem F _
/-- Remaining suffix list of `zigzagSeq F` after `zigzagPrefixLen F hF`. -/
noncomputable def zigzagTail (F : Finset (Sdp φ)) (hF : F.Nonempty) : List (Sdp φ) :=
  List.ofFn fun t : Fin (F.card - zigzagPrefixLen F hF) ↦
    zigzagSeq F ⟨zigzagPrefixLen F hF + t.1, by have := t.2; omega⟩
theorem mem_zigzagTail {F : Finset (Sdp φ)} {hF : F.Nonempty} {x : Sdp φ}
    (hx : x ∈ zigzagTail F hF) : x ∈ F := by
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
  exact zigzagSeq_mem F _
theorem zigzagTail_length (F : Finset (Sdp φ)) (hF : F.Nonempty) :
    (zigzagTail F hF).length = F.card - zigzagPrefixLen F hF := List.length_ofFn
theorem zigzagTail_getElem (F : Finset (Sdp φ)) (hF : F.Nonempty) {k : ℕ}
    (hk : k < (zigzagTail F hF).length) : (zigzagTail F hF)[k] =
      zigzagSeq F ⟨zigzagPrefixLen F hF + k, by rw [zigzagTail_length] at hk; omega⟩ := by
  simp only [zigzagTail, List.getElem_ofFn]
theorem zigzagPrefixFinset_append_zigzagTail_perm [DecidableEq (Sdp φ)]
    (F : Finset (Sdp φ)) (hF : F.Nonempty) :
    ((zigzagPrefixFinset F hF).toList ++ zigzagTail F hF).Perm F.toList := by
  let T := zigzagPrefixFinset F hF; let Y := zigzagTail F hF
  have hY_nd : Y.Nodup := List.nodup_ofFn.mpr fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val (zigzagSeq_injective F h); dsimp at this; omega)
  have hdisj : ∀ x ∈ T.toList, ∀ y ∈ Y, x ≠ y := fun x hxT y hyY hxy ↦ by
    subst hxy; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hyY
    rcases Finset.mem_image.mp (Finset.mem_toList.mp hxT) with ⟨i, _, hi⟩
    have := congrArg Fin.val (zigzagSeq_injective F hi); dsimp at this; omega
  refine (List.perm_ext_iff_of_nodup
    (List.nodup_append.mpr ⟨T.nodup_toList, hY_nd, hdisj⟩) F.nodup_toList).mpr fun x ↦ ?_
  rw [List.mem_append, Finset.mem_toList, Finset.mem_toList]
  refine ⟨fun hx ↦ hx.elim (fun h ↦ (zigzagPrefixFinset_spec F hF).2.1 h) fun h ↦ by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp h; exact zigzagSeq_mem F _,
    fun hx ↦ by
      obtain ⟨i, rfl⟩ := zigzagSeq_surjective F x hx; by_cases hi : i.1 < zigzagPrefixLen F hF
      · exact .inl (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩)
      · exact .inr (List.mem_ofFn.mpr ⟨⟨i.1 - zigzagPrefixLen F hF, by omega⟩,
          congrArg (zigzagSeq F) (Fin.ext (by dsimp; omega))⟩)⟩

private lemma zigzagSeq_ne_of_ge_prefixLen (F : Finset (Sdp φ)) (hF : F.Nonempty) {a b : ℕ}
    (ha : a < b) (hb : b < F.card) (hbl : zigzagPrefixLen F hF ≤ b) :
    ∃ (k : ℕ) (hk : k < F.card), a ≤ k ∧ k ≤ b ∧
      toAdd (zigzagSeq F ⟨k, hk⟩).left ≠ toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left := by
  let ℓ₁ := zigzagPrefixLen F hF; have hℓ₁_lt : ℓ₁ < F.card := hbl.trans_lt hb
  by_cases ha_le : a ≤ ℓ₁
  · exact ⟨ℓ₁, hℓ₁_lt, ha_le, hbl, zigzagPrefixLen_spec F hF hℓ₁_lt⟩
  · let k := if a % 2 = ℓ₁ % 2 then a else a + 1
    have hpar : k % 2 = ℓ₁ % 2 := by dsimp [k]; split_ifs <;> omega
    have hkab : a ≤ k ∧ k ≤ b ∧ ℓ₁ ≤ k := by dsimp [k]; split_ifs <;> omega
    have hk_lt : k < F.card := hkab.2.1.trans_lt hb
    have hne := zigzagPrefixLen_spec F hF hℓ₁_lt; refine ⟨k, hk_lt, hkab.1, hkab.2.1, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one ℓ₁ with h2 | h2
    · have := zigzagSeq_even_antitone F
        (i := ⟨ℓ₁, hℓ₁_lt⟩) (j := ⟨k, hk_lt⟩) hkab.2.2 h2 (hpar.trans h2)
      have := zigzagSeq_even_le_zero F hF (i := ⟨ℓ₁, hℓ₁_lt⟩) h2; dsimp only [ℓ₁] at *; omega
    · have := zigzagSeq_odd_monotone F
        (i := ⟨ℓ₁, hℓ₁_lt⟩) (j := ⟨k, hk_lt⟩) hkab.2.2 h2 (hpar.trans h2)
      have := zigzagSeq_zero_le_odd F hF (j := ⟨ℓ₁, hℓ₁_lt⟩) h2; dsimp only [ℓ₁] at *; omega
theorem zigzag_aligned_prod_left (hφ : HasSignAction φ) (F : Finset (Sdp φ))
    (hF : F.Nonempty) (l : List (Sdp φ)) (a : ℕ) (ha_le : a + l.length ≤ F.card)
    (hlF : ∀ x ∈ l, φ x.right ≠ 1) (hs : listSign φ l = 1) (halign : ∀ k (hk : k < l.length),
      toAdd l[k].left = toAdd (zigzagSeq F ⟨a + k, by omega⟩).left) :
    (a = 0 → toAdd l.prod.left ≤ 0) ∧ (a = 1 → 0 ≤ toAdd l.prod.left) ∧
    (2 ≤ l.length → zigzagPrefixLen F hF ≤ a + l.length - 1 → toAdd l.prod.left ≠ 0) := by
  have heven : l.length = 2 * (l.length / 2) := by
    have := even_length_of_listSign_eq_one hlF hs; omega
  let f : ℕ → ℤ := fun k ↦ if hk : k < F.card then toAdd (zigzagSeq F ⟨k, hk⟩).left else 0
  obtain ⟨_, halt⟩ := list_prod_flip_even_eq_altPairs hφ f a (l.length / 2) l heven hlF
    fun k hk ↦ by dsimp [f]; rw [dite_eq_left (by omega)]; exact halign k hk
  let c := toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left
  have hev : ∀ k < F.card, k % 2 = 0 → f k ≤ c := fun k hk hk2 ↦ by
    dsimp [f]; rw [dite_eq_left hk]; exact zigzagSeq_even_le_zero F hF (i := ⟨k, hk⟩) hk2
  have hod : ∀ k < F.card, k % 2 = 1 → c ≤ f k := fun k hk hk2 ↦ by
    dsimp [f]; rw [dite_eq_left hk]; exact zigzagSeq_zero_le_odd F hF (j := ⟨k, hk⟩) hk2
  refine ⟨fun ha ↦ halt ▸ Finset.sum_nonpos fun t ht ↦ ?_,
    fun ha ↦ halt ▸ Finset.sum_nonneg fun t ht ↦ ?_, fun _ hbl ↦ ?_⟩
  · have := Finset.mem_range.mp ht; have := hev (a + 2 * t) (by omega) (by omega)
    have := hod (a + 2 * t + 1) (by omega) (by omega); omega
  · have := Finset.mem_range.mp ht; have := hod (a + 2 * t) (by omega) (by omega)
    have := hev (a + 2 * t + 1) (by omega) (by omega); omega
  · rw [halt]; obtain ⟨k, hk_lt, hk1, _, hfk⟩ := zigzagSeq_ne_of_ge_prefixLen F hF (a := a)
      (b := a + l.length - 1) (by omega) (by omega) hbl
    refine altPairs_ne_zero_of_zigzag hev hod (by omega) ⟨k, hk1, by omega, ?_⟩
    dsimp [f]; rw [dite_eq_left hk_lt]; exact hfk

private lemma count_sortedF_eq_of_eq (A : Finset (Sdp φ)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < A.card) (c : ℤ)
    (ha : toAdd ((sortedF A)[a]'(by rw [sortedF_length]; omega)).left = c)
    (hbv : toAdd ((sortedF A)[b]'(by rw [sortedF_length]; omega)).left = c) :
    b + 1 - a ≤ (A.filter fun x ↦ toAdd x.left = c).card := by
  classical
  have hlen := sortedF_length A; have hbl : b < (sortedF A).length := hlen ▸ hb
  have hsub_nd : (subList (sortedF A) a b).Nodup :=
    List.Pairwise.drop (List.Pairwise.take (sortedF_nodup A))
  rw [← subList_length hbl, ← List.toFinset_card_of_nodup hsub_nd]
  refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
    ⟨(sortedF_mem A x).mp (subList_mem (List.mem_toFinset.mp hx)), ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  have hkl : k < b + 1 - a := subList_length hbl ▸ hk
  rw [subList_getElem hbl hk]
  exact le_antisymm (hbv ▸ sortedF_mono A (by omega) hbl)
    (ha ▸ sortedF_mono A (by omega) (by omega))
theorem zigzagSeq_last_ne_zero_or_negLeft [DecidableEq (Sdp φ)]
    (F : Finset (Sdp φ)) (hF : F.Nonempty) (hnc : ¬∃ c : ℤ, ∀ x ∈ F, toAdd x.left = c) :
    let F' := F.image (negLeftAut φ); have hF' : F'.Nonempty := hF.image _
    toAdd (zigzagSeq F ⟨F.card - 1, Nat.sub_lt hF.card_pos one_pos⟩).left ≠
        toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left ∨
      toAdd (zigzagSeq F' ⟨F'.card - 1, Nat.sub_lt hF'.card_pos one_pos⟩).left ≠
        toAdd (zigzagSeq F' ⟨0, hF'.card_pos⟩).left := by
  intro F' hF'
  by_cases h1 : toAdd (zigzagSeq F ⟨F.card - 1, Nat.sub_lt hF.card_pos one_pos⟩).left ≠
      toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left; · exact .inl h1
  right; push Not at h1
  have hℓ2 : 2 ≤ F.card := by
    by_contra hlt
    obtain ⟨x, hx⟩ := (Finset.card_eq_one (s := F)).mp (by have := hF.card_pos; omega)
    exact hnc ⟨toAdd x.left, fun y hy ↦ by rw [hx] at hy; rw [Finset.mem_singleton.mp hy]⟩
  have hlen := sortedF_length F; have hlen' := sortedF_length F'
  have hcard_F' : F'.card = F.card := Finset.card_image_of_injective F (negLeftAut φ).injective
  let m := toAdd ((sortedF F)[0]'(by omega)).left
  let M := toAdd ((sortedF F)[F.card - 1]'(by omega)).left
  have hbd : ∀ x ∈ F, m ≤ toAdd x.left ∧ toAdd x.left ≤ M := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((sortedF_mem F x).mpr hx)
    exact ⟨sortedF_mono F (Nat.zero_le k) hk,
      sortedF_mono F (by rw [hlen] at hk; omega : k ≤ F.card - 1) (by omega)⟩
  have hm_lt_M : m < M := lt_of_le_of_ne (sortedF_mono F (Nat.zero_le _) (by omega)) fun heq ↦
    hnc ⟨m, fun x hx ↦ by have := hbd x hx; omega⟩
  have hbd' : ∀ y ∈ F', -M ≤ toAdd y.left ∧ toAdd y.left ≤ -m := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [toAdd_negLeftAut_left]; have := hbd x hx; omega
  have hm'_eq : toAdd ((sortedF F')[0]'(by omega)).left = -M := by
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp ((sortedF_mem F' _).mpr
      (Finset.mem_image_of_mem _ ((sortedF_mem F _).mp
        (List.getElem_mem (n := F.card - 1) (by omega)))))
    have hle := sortedF_mono F' (Nat.zero_le k) hk; rw [hke, toAdd_negLeftAut_left] at hle
    have := (hbd' _ ((sortedF_mem F' _).mp (List.getElem_mem (n := 0) (by omega)))).1; omega
  have hM'_eq : toAdd ((sortedF F')[F'.card - 1]'(by omega)).left = -m := by
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp ((sortedF_mem F' _).mpr
      (Finset.mem_image_of_mem _ ((sortedF_mem F _).mp (List.getElem_mem (n := 0) (by omega)))))
    have hge := sortedF_mono F' (by rw [hlen'] at hk; omega : k ≤ F'.card - 1) (by omega)
    rw [hke, toAdd_negLeftAut_left] at hge
    have := (hbd' _ ((sortedF_mem F' _).mp (List.getElem_mem (n := F'.card - 1) (by omega)))).2
    omega
  have hcount_eq (c : ℤ) :
      (F'.filter fun x ↦ toAdd x.left = -c).card = (F.filter fun x ↦ toAdd x.left = c).card :=
    (Finset.card_bij (fun x _ ↦ negLeftAut φ x)
      (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_image_of_mem _ hx.1, by rw [toAdd_negLeftAut_left, hx.2]⟩)
      (fun _ _ _ _ h ↦ (negLeftAut φ).injective h) fun y hy ↦ by
        simp only [Finset.mem_filter] at hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy.1
        rw [toAdd_negLeftAut_left] at hy
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, rfl⟩).symm
  have hdisj : (F.filter fun x ↦ toAdd x.left = m).card +
      (F.filter fun x ↦ toAdd x.left = M).card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; omega)]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  intro h2; rcases Nat.mod_two_eq_zero_or_one F.card with hp | hp
  · have hz0 : zIdx F.card 0 = F.card / 2 - 1 := by simp [zIdx, hp]
    have hzl : zIdx F.card (F.card - 1) = F.card - 1 := by dsimp [zIdx]; split_ifs <;> omega
    have ha1 := h1; have ha2 := h2; dsimp [zigzagSeq] at ha1 ha2
    simp only [hz0, hzl, hcard_F' ▸ hz0, hcard_F' ▸ hzl] at ha1 ha2
    have c1 := count_sortedF_eq_of_eq F (by omega) (by omega) M ha1.symm rfl
    have c2 := count_sortedF_eq_of_eq F' (by omega) (by omega) (-m)
      (ha2.symm.trans hM'_eq) hM'_eq
    rw [hcount_eq, hcard_F'] at c2; omega
  · have hz0 : zIdx F.card 0 = F.card / 2 := by dsimp [zIdx]; split_ifs <;> omega
    have hzl : zIdx F.card (F.card - 1) = 0 := by dsimp [zIdx]; split_ifs <;> omega
    have ha1 := h1; have ha2 := h2; dsimp [zigzagSeq] at ha1 ha2
    simp only [hz0, hzl, hcard_F' ▸ hz0, hcard_F' ▸ hzl] at ha1 ha2
    have c1 := count_sortedF_eq_of_eq F (Nat.zero_le _) (by omega) m rfl ha1.symm
    have c2 := count_sortedF_eq_of_eq F' (Nat.zero_le _) (by omega) (-M)
      hm'_eq (ha2.symm.trans hm'_eq)
    rw [hcount_eq, hcard_F'] at c2; omega
end ZigzagAndAltSum

end Papers.arxiv_2407_15785
