module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.List.Permutation
public import Papers.arxiv_2412_11013.Words

/-!
# Weak Sentences, P-Sentences, Quasishuffle, and Product Coefficients

Combinatorial infrastructure on weak sentences, sorted p-sentences, quasishuffles, and the
colored monomial multiplication coefficients `r^Q_{P, S}` for Spencer Daugherty's paper
*A Hopf algebra generalization of the symmetric functions in partially commutative variables*
(`arXiv:2412.11013v1`).

## Main declarations

- **Weak sentences & containment**: `WeakSentence.flatten`, `WeakSentence.RightContained`,
  `WeakSentence.rightDiv`, `WeakSentence.rightContainedFinset`, `WeakSentence.rightContainedEquiv`,
  `WeakSentence.LeftContained`, `WeakSentence.leftDiv`, `WeakSentence.leftContainedFinset`.
- **P-sentences & submultisets**: `PSentence`, `Sentence.sort`, `WeakSentence.sort`,
  `PSentence.empty`, `PSentence.single`, `PSentence.mulSort`, `PSentence.wlPartition`,
  `PSentence.wlPartitionEquiv`, `PSentence.wlPartitionEquivOfCardEqOne`, `PSentence.Submultiset`,
  `PSentence.sdiff`, `PSentence.submultisetFinset`, and size-fiber finiteness instances for
  `PSentence A`.
- **Quasishuffle & product coefficients**: `Sentence.quasishuffle`, `Sentence.quasishufflePairs`,
  `Sentence.quasishuffle_count_eq_card_quasishufflePairs`, `PSentence.coeffRPairs`,
  `PSentence.coeffR`, `PSentence.mulSupport`.

## Source correspondence

- Section 2.4: `WeakSentence.flatten`, `WeakSentence.RightContained`,
  `WeakSentence.LeftContained`, `PSentence`, `Sentence.sort`, `WeakSentence.sort`,
  `PSentence.wlPartition`, `PSentence.Submultiset`.
- Section 3 & Section 4:
  `Sentence.quasishuffle`, `PSentence.coeffR`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

variable {A : Type*}

/-! ### Weak Sentences, Flattening, and Containment -/

namespace WeakSentence

/-- Flatten a weak sentence `K` by removing all empty words. -/
def flatten (K : WeakSentence A) : Sentence A :=
  K.filterMap fun l ↦ if h : l = [] then none else some ⟨l, h⟩

theorem flatten_def (K : WeakSentence A) :
    flatten K = K.filterMap fun l ↦ if h : l = [] then none else some ⟨l, h⟩ := rfl

@[simp, grind =]
theorem flatten_nil : flatten ([] : WeakSentence A) = [] := rfl

@[simp, grind =]
theorem flatten_cons_nil (K : WeakSentence A) : flatten ([] :: K) = flatten K := rfl

@[simp, grind =]
theorem flatten_cons_of_ne_nil {l : List A} (hl : l ≠ []) (K : WeakSentence A) :
    flatten (l :: K) = ⟨l, hl⟩ :: flatten K := by
  simp [flatten, hl]

@[simp, grind =]
theorem flatten_append (K₁ K₂ : WeakSentence A) :
    flatten (K₁ ++ K₂) = flatten K₁ ++ flatten K₂ :=
  List.filterMap_append

@[simp, grind =]
theorem flatten_map_val (I : Sentence A) : flatten (I.map NonemptyWord.val) = I := by
  induction I with
  | nil => rfl
  | cons w I ih => simp [w.ne_nil, ih]

theorem flatten_replicate_nil (n : ℕ) :
    flatten (List.replicate n ([] : List A)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp, grind =]
theorem size_flatten (K : WeakSentence A) :
    Sentence.size (flatten K) = (K.map List.length).sum := by
  induction K with
  | nil => rfl
  | cons l K ih =>
    by_cases hl : l = []
    · subst hl; simp [ih]
    · simp [hl, ih, NonemptyWord.size_def]

@[simp, grind =]
theorem maxWord_flatten (K : WeakSentence A) :
    Sentence.maxWord (flatten K) = List.flatten K := by
  induction K with
  | nil => rfl
  | cons l K ih =>
    by_cases hl : l = []
    · subst hl; simp [ih]
    · simp [hl, ih]

theorem flatten_length_le (K : WeakSentence A) : (flatten K).length ≤ K.length := by
  induction K with
  | nil => rfl
  | cons l K ih =>
    by_cases hl : l = []
    · subst hl; simp only [flatten_cons_nil, List.length_cons]; omega
    · simp only [flatten_cons_of_ne_nil hl, List.length_cons]
      exact Nat.succ_le_succ ih

theorem forall_nil_of_flatten_eq_nil {K : WeakSentence A} (h : flatten K = []) :
    ∀ l ∈ K, l = [] := by
  intro l hl
  by_contra hl0
  have hmem : (⟨l, hl0⟩ : NonemptyWord A) ∈ flatten K := by
    simp only [flatten, List.mem_filterMap]
    exact ⟨l, hl, by simp [hl0]⟩
  rw [h] at hmem
  simp at hmem

/-- Right-containment `J ⊆_R I` of a weak sentence `J` in a sentence `I`: `J` has the same
number of slots as `I`, and each `J[k]` is a suffix of `I[k].val`. -/
def RightContained (J : WeakSentence A) (I : Sentence A) : Prop :=
  ∃ h : J.length = I.length, ∀ k (hk : k < I.length), (J[k]'(h ▸ hk)) <:+ (I[k]'hk).val

theorem rightContained_def (J : WeakSentence A) (I : Sentence A) :
    RightContained J I =
      (∃ h : J.length = I.length, ∀ k (hk : k < I.length), (J[k]'(h ▸ hk)) <:+ (I[k]'hk).val) :=
  rfl

theorem rightContained_iff_forall₂ {J : WeakSentence A} {I : Sentence A} :
    RightContained J I ↔ List.Forall₂ (fun v w ↦ v <:+ w.val) J I := by
  constructor
  · rintro ⟨hlen, hsuf⟩
    exact List.forall₂_iff_get.mpr ⟨hlen, fun k _ hk2 ↦ hsuf k hk2⟩
  · intro h
    obtain ⟨hlen, hsuf⟩ := List.forall₂_iff_get.mp h
    exact ⟨hlen, fun k hk ↦ hsuf k (hlen.symm ▸ hk) hk⟩

@[simp]
theorem rightContained_nil_right {J : WeakSentence A} : RightContained J [] ↔ J = [] := by
  simp [rightContained_iff_forall₂]

@[simp]
theorem rightContained_cons {v : List A} {J : WeakSentence A} {w : NonemptyWord A}
    {I : Sentence A} :
    RightContained (v :: J) (w :: I) ↔ v <:+ w.val ∧ RightContained J I := by
  simp [rightContained_iff_forall₂]

theorem rightContained_map_val (I : Sentence A) : RightContained (I.map NonemptyWord.val) I :=
  rightContained_iff_forall₂.mpr (by simp)

theorem rightContained_replicate_nil (I : Sentence A) :
    RightContained (List.replicate I.length []) I :=
  ⟨List.length_replicate, fun _ _ ↦ by simp⟩

/-- Right-quotient weak sentence `I /_R J`: takes the complementary prefix
`I[k].val.take (I[k].size - J[k].length)` in each slot. -/
def rightDiv (I : Sentence A) (J : WeakSentence A) : WeakSentence A :=
  List.zipWith (fun w v ↦ w.val.take (w.size - v.length)) I J

theorem rightDiv_def (I : Sentence A) (J : WeakSentence A) :
    rightDiv I J = List.zipWith (fun w v ↦ w.val.take (w.size - v.length)) I J := rfl

@[grind =]
theorem length_rightDiv {I : Sentence A} {J : WeakSentence A} (h : J.length = I.length) :
    (rightDiv I J).length = I.length := by
  simp [rightDiv, h]

@[simp, grind =]
theorem rightDiv_nil_left (J : WeakSentence A) : rightDiv ([] : Sentence A) J = [] := rfl

@[simp, grind =]
theorem rightDiv_cons (w : NonemptyWord A) (I : Sentence A) (v : List A) (J : WeakSentence A) :
    rightDiv (w :: I) (v :: J) = w.val.take (w.size - v.length) :: rightDiv I J := rfl

theorem rightDiv_append_eq_of_rightContained {I : Sentence A} {J : WeakSentence A}
    (h : RightContained J I) :
    List.zipWith (· ++ ·) (rightDiv I J) J = I.map NonemptyWord.val := by
  rw [rightContained_iff_forall₂] at h
  induction h with
  | nil => rfl
  | @cons v w J' I' hv _ ih =>
    simp only [rightDiv_cons, List.zipWith_cons_cons, List.map_cons, ih, List.cons.injEq, and_true]
    rcases hv with ⟨u, hu⟩
    have hulen : u.length = w.size - v.length := by
      have := congrArg List.length hu
      simp only [List.length_append] at this
      simp only [NonemptyWord.size_def]
      omega
    rw [← hu, ← hulen, List.take_left]

theorem rightDiv_rightContained {I : Sentence A} {J : WeakSentence A} (h : RightContained J I) :
    List.Forall₂ (fun u w ↦ u <+: w.val) (rightDiv I J) I := by
  rw [rightContained_iff_forall₂] at h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons (List.take_prefix _ _) ih

theorem rightDiv_unique {I : Sentence A} {Y Z : WeakSentence A}
    (hY : Y.length = I.length) (hZ : Z.length = I.length)
    (hzip : List.zipWith (· ++ ·) Y Z = I.map NonemptyWord.val) :
    RightContained Z I ∧ Y = rightDiv I Z := by
  induction I generalizing Y Z with
  | nil =>
    cases Y with
    | nil => cases Z with | nil => simp | cons _ _ => simp at hZ
    | cons _ _ => simp at hY
  | cons w I ih =>
    cases Y with
    | nil => simp at hY
    | cons y Y =>
      cases Z with
      | nil => simp at hZ
      | cons z Z =>
        have hY' : Y.length = I.length := by simpa [List.length_cons] using hY
        have hZ' : Z.length = I.length := by simpa [List.length_cons] using hZ
        simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq] at hzip
        obtain ⟨hyz, hzip'⟩ := hzip
        obtain ⟨hrc, hdiv⟩ := ih hY' hZ' hzip'
        refine ⟨rightContained_cons.mpr ⟨⟨y, hyz⟩, hrc⟩, ?_⟩
        rw [rightDiv_cons, hdiv, List.cons.injEq]
        have hlen : y.length = w.size - z.length := by
          have := congrArg List.length hyz
          simp only [List.length_append] at this
          simp only [NonemptyWord.size_def]
          omega
        exact ⟨by rw [← hyz, ← hlen, List.take_left], rfl⟩

/-- Enumeration of all weak sentences `J` right-contained in `I`, parameterized by suffix
lengths `f : ∀ i : Fin I.length, Fin ((I[i]).size + 1)`. -/
def rightContainedOfFin (I : Sentence A)
    (f : ∀ i : Fin I.length, Fin (I[i].size + 1)) : WeakSentence A :=
  List.ofFn fun i : Fin I.length ↦ I[i].val.drop (I[i].size - (f i).1)

theorem rightContainedOfFin_injective (I : Sentence A) :
    Function.Injective (rightContainedOfFin I) := by
  intro f g h
  funext i
  have hget := congrArg (fun L : WeakSentence A ↦ L[i.1]?) h
  simp only [rightContainedOfFin, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.some.injEq] at hget
  have hlen := congrArg List.length hget
  simp only [List.length_drop, NonemptyWord.size_def] at hlen
  have hf : (f i).1 ≤ I[i.1].val.length := Nat.lt_succ_iff.mp (f i).2
  have hg : (g i).1 ≤ I[i.1].val.length := Nat.lt_succ_iff.mp (g i).2
  have h1 : (I[i.1].val.length - (I[i.1].val.length - (f i).1)) = (f i).1 := Nat.sub_sub_self hf
  have h2 : (I[i.1].val.length - (I[i.1].val.length - (g i).1)) = (g i).1 := Nat.sub_sub_self hg
  exact Fin.ext (h1.symm.trans (hlen.trans h2))

/-- Finite set of all weak sentences `J` with `J ⊆_R I`. -/
def rightContainedFinset (I : Sentence A) : Finset (WeakSentence A) :=
  Finset.univ.map ⟨rightContainedOfFin I, rightContainedOfFin_injective I⟩

@[simp, grind =]
theorem mem_rightContainedFinset_iff {I : Sentence A} {J : WeakSentence A} :
    J ∈ rightContainedFinset I ↔ RightContained J I := by
  simp only [rightContainedFinset, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨List.length_ofFn, fun k hk ↦ by
      simp only [rightContainedOfFin, List.getElem_ofFn]
      exact List.drop_suffix _ _⟩
  · rintro ⟨hlen, hsuf⟩
    refine ⟨fun i ↦ ⟨(J[i.1]'(by rw [hlen]; exact i.2)).length,
      Nat.lt_succ_of_le (hsuf i.1 i.2).length_le⟩, ?_⟩
    apply List.ext_getElem (by simp [rightContainedOfFin, hlen])
    intro k hk1 hk2
    simp only [rightContainedOfFin, List.getElem_ofFn]
    have hk_I : k < I.length := by simpa [rightContainedOfFin] using hk1
    rcases hsuf k hk_I with ⟨u, hu⟩
    have hJ : J[k]'hk2 = J[k]'(hlen ▸ hk_I) := rfl
    have hI : (I : List (NonemptyWord A))[k] = I[k]'hk_I := rfl
    have hulen : u.length = I[k].size - (J[k]'hk2).length := by
      have := congrArg List.length hu
      simp only [List.length_append, NonemptyWord.size_def] at this ⊢
      rw [← hJ] at this
      omega
    have hdrop : List.drop (I[k].size - (J[k]'hk2).length) I[k].val = J[k]'hk2 := by
      rw [← hJ, ← hI] at hu
      rw [← hu, ← hulen, List.drop_left]
    exact hdrop

/-- Equivalence between `{J : WeakSentence A // RightContained J I}` and suffix-length choices
`∀ i : Fin I.length, Fin (I[i].size + 1)`. -/
def rightContainedEquiv (I : Sentence A) :
    {J : WeakSentence A // RightContained J I} ≃ (∀ i : Fin I.length, Fin (I[i].size + 1)) where
  toFun J i := ⟨(J.1[i.1]'(by rw [J.2.1]; exact i.2)).length,
    Nat.lt_succ_of_le (J.2.2 i.1 i.2).length_le⟩
  invFun f := ⟨rightContainedOfFin I f,
    mem_rightContainedFinset_iff.mp (Finset.mem_map.mpr ⟨f, Finset.mem_univ f, rfl⟩)⟩
  left_inv J := by
    ext1
    apply List.ext_getElem (by simp [rightContainedOfFin, J.2.1])
    intro k hk1 hk2
    simp only [rightContainedOfFin, List.getElem_ofFn]
    have hk_I : k < I.length := by simpa [rightContainedOfFin] using hk1
    rcases J.2.2 k hk_I with ⟨u, hu⟩
    have hJ : J.1[k]'hk2 = J.1[k]'(J.2.1 ▸ hk_I) := rfl
    have hI : (I : List (NonemptyWord A))[k] = I[k]'hk_I := rfl
    have hulen : u.length = I[k].size - (J.1[k]'hk2).length := by
      have := congrArg List.length hu
      simp only [List.length_append, NonemptyWord.size_def] at this ⊢
      rw [← hJ] at this
      omega
    have hdrop : List.drop (I[k].size - (J.1[k]'hk2).length) I[k].val = J.1[k]'hk2 := by
      rw [← hJ, ← hI] at hu
      rw [← hu, ← hulen, List.drop_left]
    exact hdrop
  right_inv f := by
    funext i
    ext
    simp only [rightContainedOfFin, List.getElem_ofFn, List.length_drop, NonemptyWord.size_def]
    have hf : (f i).1 ≤ I[i.1].val.length := Nat.lt_succ_iff.mp (f i).2
    exact Nat.sub_sub_self hf

theorem card_rightContainedFinset (I : Sentence A) :
    (rightContainedFinset I).card = ∏ i : Fin I.length, (I[i].size + 1) := by
  rw [rightContainedFinset, Finset.card_map, Finset.card_univ, Fintype.card_pi]
  simp

/-- Left-containment `J ⊆_L I` of a weak sentence `J` in a sentence `I`: `J` has the same
number of slots as `I`, and each `J[k]` is a prefix of `I[k].val`. -/
def LeftContained (J : WeakSentence A) (I : Sentence A) : Prop :=
  ∃ h : J.length = I.length, ∀ k (hk : k < I.length), (J[k]'(h ▸ hk)) <+: (I[k]'hk).val

theorem leftContained_def (J : WeakSentence A) (I : Sentence A) :
    LeftContained J I =
      (∃ h : J.length = I.length, ∀ k (hk : k < I.length), (J[k]'(h ▸ hk)) <+: (I[k]'hk).val) :=
  rfl

theorem leftContained_iff_forall₂ {J : WeakSentence A} {I : Sentence A} :
    LeftContained J I ↔ List.Forall₂ (fun v w ↦ v <+: w.val) J I := by
  constructor
  · rintro ⟨hlen, hpre⟩
    exact List.forall₂_iff_get.mpr ⟨hlen, fun k _ hk2 ↦ hpre k hk2⟩
  · intro h
    obtain ⟨hlen, hpre⟩ := List.forall₂_iff_get.mp h
    exact ⟨hlen, fun k hk ↦ hpre k (hlen.symm ▸ hk) hk⟩

@[simp]
theorem leftContained_nil_right {J : WeakSentence A} : LeftContained J [] ↔ J = [] := by
  simp [leftContained_iff_forall₂]

@[simp]
theorem leftContained_cons {v : List A} {J : WeakSentence A} {w : NonemptyWord A}
    {I : Sentence A} :
    LeftContained (v :: J) (w :: I) ↔ v <+: w.val ∧ LeftContained J I := by
  simp [leftContained_iff_forall₂]

/-- Left-quotient weak sentence `I /_L J`: takes the complementary suffix
`I[k].val.drop J[k].length` in each slot. -/
def leftDiv (I : Sentence A) (J : WeakSentence A) : WeakSentence A :=
  List.zipWith (fun w v ↦ w.val.drop v.length) I J

theorem leftDiv_def (I : Sentence A) (J : WeakSentence A) :
    leftDiv I J = List.zipWith (fun w v ↦ w.val.drop v.length) I J := rfl

@[grind =]
theorem length_leftDiv {I : Sentence A} {J : WeakSentence A} (h : J.length = I.length) :
    (leftDiv I J).length = I.length := by
  simp [leftDiv, h]

@[simp, grind =]
theorem leftDiv_nil_left (J : WeakSentence A) : leftDiv ([] : Sentence A) J = [] := rfl

@[simp, grind =]
theorem leftDiv_cons (w : NonemptyWord A) (I : Sentence A) (v : List A) (J : WeakSentence A) :
    leftDiv (w :: I) (v :: J) = w.val.drop v.length :: leftDiv I J := rfl

theorem leftDiv_append_eq_of_leftContained {I : Sentence A} {J : WeakSentence A}
    (h : LeftContained J I) :
    List.zipWith (· ++ ·) J (leftDiv I J) = I.map NonemptyWord.val := by
  rw [leftContained_iff_forall₂] at h
  induction h with
  | nil => rfl
  | cons hv _ ih =>
    simp only [leftDiv_cons, List.zipWith_cons_cons, List.map_cons, ih, List.cons.injEq, and_true]
    rcases hv with ⟨u, hu⟩
    rw [← hu, List.drop_left]

/-- Enumeration of all weak sentences `J` left-contained in `I`. -/
def leftContainedOfFin (I : Sentence A)
    (f : ∀ i : Fin I.length, Fin (I[i].size + 1)) : WeakSentence A :=
  List.ofFn fun i : Fin I.length ↦ I[i].val.take (f i).1

theorem leftContainedOfFin_injective (I : Sentence A) :
    Function.Injective (leftContainedOfFin I) := by
  intro f g h
  funext i
  have hget := congrArg (fun L : WeakSentence A ↦ L[i.1]?) h
  simp only [leftContainedOfFin, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.some.injEq] at hget
  have hlen := congrArg List.length hget
  simp only [List.length_take] at hlen
  have hf : (f i).1 ≤ I[i.1].val.length := Nat.lt_succ_iff.mp (f i).2
  have hg : (g i).1 ≤ I[i.1].val.length := Nat.lt_succ_iff.mp (g i).2
  have h1 : min (f i).1 I[i.1].val.length = (f i).1 := min_eq_left hf
  have h2 : min (g i).1 I[i.1].val.length = (g i).1 := min_eq_left hg
  exact Fin.ext (h1.symm.trans (hlen.trans h2))

/-- Finite set of all weak sentences `J` with `J ⊆_L I`. -/
def leftContainedFinset (I : Sentence A) : Finset (WeakSentence A) :=
  Finset.univ.map ⟨leftContainedOfFin I, leftContainedOfFin_injective I⟩

@[simp, grind =]
theorem mem_leftContainedFinset_iff {I : Sentence A} {J : WeakSentence A} :
    J ∈ leftContainedFinset I ↔ LeftContained J I := by
  simp only [leftContainedFinset, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨List.length_ofFn, fun k hk ↦ by
      simp only [leftContainedOfFin, List.getElem_ofFn]
      exact List.take_prefix _ _⟩
  · rintro ⟨hlen, hpre⟩
    refine ⟨fun i ↦ ⟨(J[i.1]'(by rw [hlen]; exact i.2)).length,
      Nat.lt_succ_of_le (hpre i.1 i.2).length_le⟩, ?_⟩
    apply List.ext_getElem (by simp [leftContainedOfFin, hlen])
    intro k hk1 hk2
    simp only [leftContainedOfFin, List.getElem_ofFn]
    have hk_I : k < I.length := by simpa [leftContainedOfFin] using hk1
    rcases hpre k hk_I with ⟨u, hu⟩
    have hJ : J[k]'hk2 = J[k]'(hlen ▸ hk_I) := rfl
    have hI : (I : List (NonemptyWord A))[k] = I[k]'hk_I := rfl
    have htake : List.take (J[k]'hk2).length I[k].val = J[k]'hk2 := by
      rw [← hJ, ← hI] at hu
      rw [← hu, List.take_left]
    exact htake

end WeakSentence

/-! ### P-Sentences and Submultisets -/

section PSentences

/-- A p-sentence (sorted sentence) over a linearly ordered alphabet `A` is a sentence whose
words are weakly decreasing in graded lexicographic order. -/
@[ext]
structure PSentence (A : Type*) [LinearOrder A] where
  /-- The underlying sorted sentence. -/
  toSentence : Sentence A
  /-- Pairwise `(· ≥ ·)` condition in graded lexicographic order. -/
  sorted : toSentence.Pairwise (· ≥ ·)
  deriving DecidableEq

/-- Sort a sentence into a p-sentence in weakly decreasing graded lexicographic order. -/
def Sentence.sort [LinearOrder A] (I : Sentence A) : PSentence A where
  toSentence := (I : Multiset (NonemptyWord A)).sort (· ≥ ·)
  sorted := Multiset.pairwise_sort _ _

/-- Sort a weak sentence (after removing empty words) into a p-sentence. -/
def WeakSentence.sort [LinearOrder A] (K : WeakSentence A) : PSentence A :=
  Sentence.sort (WeakSentence.flatten K)

theorem Sentence.sort_def [LinearOrder A] (I : Sentence A) :
    I.sort = ⟨(I : Multiset (NonemptyWord A)).sort (· ≥ ·), Multiset.pairwise_sort _ _⟩ := rfl

theorem WeakSentence.sort_def [LinearOrder A] (K : WeakSentence A) :
    WeakSentence.sort K = Sentence.sort (WeakSentence.flatten K) := rfl

@[simp, grind =]
theorem Sentence.coe_sort_toSentence [LinearOrder A] (I : Sentence A) :
    ((I.sort.toSentence : Sentence A) : Multiset (NonemptyWord A)) =
      (I : Multiset (NonemptyWord A)) :=
  Multiset.sort_eq (I : Multiset (NonemptyWord A)) (· ≥ ·)

theorem Sentence.sort_toSentence_perm [LinearOrder A] (I : Sentence A) :
    I.sort.toSentence.Perm I :=
  Multiset.coe_eq_coe.mp (Sentence.coe_sort_toSentence I)

theorem Sentence.sort_eq_sort_iff [LinearOrder A] {I J : Sentence A} :
    I.sort = J.sort ↔ (I : Multiset (NonemptyWord A)) = (J : Multiset (NonemptyWord A)) := by
  constructor
  · intro h
    have hc := congrArg (fun P : PSentence A ↦ (P.toSentence : Multiset (NonemptyWord A))) h
    simpa [Sentence.coe_sort_toSentence] using hc
  · intro h
    ext1
    change ((I : Multiset (NonemptyWord A)).sort (· ≥ ·)) =
      ((J : Multiset (NonemptyWord A)).sort (· ≥ ·))
    rw [h]

theorem Sentence.sort_eq_iff_perm [LinearOrder A] {I J : Sentence A} :
    I.sort = J.sort ↔ I.Perm J :=
  Sentence.sort_eq_sort_iff.trans Multiset.coe_eq_coe

@[simp]
theorem PSentence.sort_toSentence [LinearOrder A] (P : PSentence A) :
    P.toSentence.sort = P := by
  ext1
  exact (Sentence.sort_toSentence_perm P.toSentence).eq_of_pairwise'
    P.toSentence.sort.sorted P.sorted

namespace PSentence

variable [LinearOrder A]

/-- The total number of colors in a p-sentence `P`. -/
def size (P : PSentence A) : ℕ := P.toSentence.size

/-- The number of words in a p-sentence `P`. -/
def length (P : PSentence A) : ℕ := P.toSentence.length

theorem size_def (P : PSentence A) : P.size = P.toSentence.size := rfl

theorem length_def (P : PSentence A) : P.length = P.toSentence.length := rfl

/-- The empty p-sentence `∅`. -/
def empty : PSentence A where
  toSentence := []
  sorted := List.Pairwise.nil

@[simp, grind =]
theorem toSentence_empty : (empty : PSentence A).toSentence = [] := rfl

@[simp, grind =]
theorem size_empty : (empty : PSentence A).size = 0 := rfl

@[simp, grind =]
theorem length_empty : (empty : PSentence A).length = 0 := rfl

@[simp]
theorem sort_nil : Sentence.sort ([] : Sentence A) = empty := by
  apply PSentence.ext
  have hp : (Sentence.sort ([] : Sentence A)).toSentence.Perm [] :=
    Sentence.sort_toSentence_perm []
  exact List.Perm.eq_nil hp

theorem size_eq_zero_iff {P : PSentence A} : P.size = 0 ↔ P = empty := by
  rw [size_def, Sentence.size_eq_zero_iff, PSentence.ext_iff, toSentence_empty]

/-- The single-word p-sentence `(w)`. -/
def single (w : NonemptyWord A) : PSentence A where
  toSentence := [w]
  sorted := List.pairwise_singleton _ _

@[simp, grind =]
theorem toSentence_single (w : NonemptyWord A) : (single w).toSentence = [w] := rfl

@[simp, grind =]
theorem size_single (w : NonemptyWord A) : (single w).size = w.size := by simp [size]

@[simp, grind =]
theorem length_single (w : NonemptyWord A) : (single w).length = 1 := rfl

/-- Sorted concatenation `sort(P · Q)` of two p-sentences. -/
def mulSort (P Q : PSentence A) : PSentence A :=
  (P.toSentence ++ Q.toSentence).sort

theorem mulSort_def (P Q : PSentence A) : P.mulSort Q = (P.toSentence ++ Q.toSentence).sort := rfl

@[simp, grind =]
theorem size_sort (I : Sentence A) : I.sort.size = I.size := by
  have hperm := Sentence.sort_toSentence_perm I
  simpa [size_def, Sentence.size_def] using (hperm.map NonemptyWord.size).sum_eq

@[simp, grind =]
theorem length_sort (I : Sentence A) : I.sort.length = I.length := by
  simpa [length] using (Sentence.sort_toSentence_perm I).length_eq

theorem mulSort_comm (P Q : PSentence A) : P.mulSort Q = Q.mulSort P := by
  rw [mulSort_def, mulSort_def, Sentence.sort_eq_iff_perm]
  exact List.perm_append_comm

@[simp]
theorem mulSort_assoc (P Q R : PSentence A) :
    (P.mulSort Q).mulSort R = P.mulSort (Q.mulSort R) := by
  simp only [mulSort_def, Sentence.sort_eq_sort_iff, ← Multiset.coe_add,
    Sentence.coe_sort_toSentence, add_assoc]

@[simp]
theorem mulSort_empty (P : PSentence A) : P.mulSort empty = P := by
  simp [mulSort_def]

@[simp]
theorem empty_mulSort (P : PSentence A) : (empty : PSentence A).mulSort P = P := by
  simp [mulSort_def]

@[simp, grind =]
theorem size_mulSort (P Q : PSentence A) : (P.mulSort Q).size = P.size + Q.size := by
  rw [mulSort_def, size_sort, Sentence.size_append, size_def, size_def]

@[simp, grind =]
theorem length_mulSort (P Q : PSentence A) : (P.mulSort Q).length = P.length + Q.length := by
  rw [mulSort_def, length_sort, Sentence.length_eq_list_length, List.length_append]
  rfl

/-- The integer partition `wℓ(P)` of word lengths of a p-sentence `P`. -/
def wlPartition (P : PSentence A) : Nat.Partition P.size where
  parts := (P.toSentence.map NonemptyWord.size : Multiset ℕ)
  parts_pos := by
    intro i hi
    rw [Multiset.mem_coe, List.mem_map] at hi
    rcases hi with ⟨w, _, rfl⟩
    exact w.size_pos
  parts_sum := by
    rw [Multiset.sum_coe]
    rfl

@[simp, grind =]
theorem wlPartition_parts (P : PSentence A) :
    P.wlPartition.parts = (P.toSentence.map NonemptyWord.size : Multiset ℕ) := rfl

private lemma partition_cast_parts {m n : ℕ} (h : m = n) (p : Nat.Partition m) :
    (h ▸ p).parts = p.parts := by subst h; rfl

end PSentence

/-- Canonical sorted sentence of word lengths given by a partition `lam` over `A`. -/
def sentenceOfPartition (A : Type*) [Inhabited A] {n : ℕ} (lam : Nat.Partition n) :
    Sentence A :=
  (lam.parts.sort (· ≥ ·)).pmap (fun k hk ↦ NonemptyWord.replicate default k hk)
    (fun _ hk ↦ lam.parts_pos ((Multiset.mem_sort _).mp hk))

private lemma map_size_sentenceOfPartition (A : Type*) [Inhabited A] {n : ℕ}
    (lam : Nat.Partition n) :
    (sentenceOfPartition A lam).map NonemptyWord.size = lam.parts.sort (· ≥ ·) := by
  rw [sentenceOfPartition, list_map_pmap]
  simp

private lemma size_sentenceOfPartition (A : Type*) [Inhabited A] {n : ℕ} (lam : Nat.Partition n) :
    (sentenceOfPartition A lam).size = n := by
  rw [Sentence.size_def, map_size_sentenceOfPartition]
  have hs := congrArg Multiset.sum (Multiset.sort_eq lam.parts (· ≥ ·))
  rw [Multiset.sum_coe] at hs
  exact hs.trans lam.parts_sum

namespace PSentence

variable [LinearOrder A]

/-- Equivalence between p-sentences of size `n` and integer partitions of `n` when `A` has a
unique color. -/
def wlPartitionEquiv [Unique A] (n : ℕ) :
    {P : PSentence A // P.size = n} ≃ Nat.Partition n where
  toFun P := P.2 ▸ P.1.wlPartition
  invFun lam := ⟨(sentenceOfPartition A lam).sort,
    by rw [size_sort, size_sentenceOfPartition]⟩
  left_inv P := by
    ext1
    rw [← P.1.sort_toSentence, Sentence.sort_eq_sort_iff]
    apply Multiset.map_injective (NonemptyWord.size_injective (A := A))
    change Multiset.map NonemptyWord.size
        ((sentenceOfPartition A (P.2 ▸ P.1.wlPartition) : Sentence A) :
          Multiset (NonemptyWord A)) =
      Multiset.map NonemptyWord.size (P.1.toSentence : Multiset (NonemptyWord A))
    rw [Multiset.map_coe, map_size_sentenceOfPartition, Multiset.sort_eq,
      partition_cast_parts]
    rfl
  right_inv lam := by
    ext1
    rw [partition_cast_parts]
    change Multiset.map NonemptyWord.size
        ((sentenceOfPartition A lam).sort.toSentence : Multiset (NonemptyWord A)) = lam.parts
    rw [Sentence.coe_sort_toSentence, Multiset.map_coe, map_size_sentenceOfPartition,
      Multiset.sort_eq]

@[simp]
theorem wlPartitionEquiv_apply [Unique A] (n : ℕ) (P : {P : PSentence A // P.size = n}) :
    (wlPartitionEquiv n P).parts = P.1.wlPartition.parts := by
  dsimp [wlPartitionEquiv]
  exact partition_cast_parts P.2 P.1.wlPartition

/-- Equivalence between p-sentences of size `n` and integer partitions of `n` when
`Fintype.card A = 1`. -/
noncomputable def wlPartitionEquivOfCardEqOne [Fintype A] (hA : Fintype.card A = 1) (n : ℕ) :
    {P : PSentence A // P.size = n} ≃ Nat.Partition n :=
  let a := Classical.choose (Fintype.card_eq_one_iff.mp hA)
  let ha : ∀ b : A, b = a := Classical.choose_spec (Fintype.card_eq_one_iff.mp hA)
  @wlPartitionEquiv A _ ⟨⟨a⟩, ha⟩ n

/-- Submultiset relation `Q ⊑ P` on p-sentences. -/
def Submultiset (Q P : PSentence A) : Prop :=
  (Q.toSentence : Multiset (NonemptyWord A)) ≤ (P.toSentence : Multiset (NonemptyWord A))

theorem submultiset_def (Q P : PSentence A) :
    Q.Submultiset P =
      ((Q.toSentence : Multiset (NonemptyWord A)) ≤ (P.toSentence : Multiset (NonemptyWord A))) :=
  rfl

@[simp, grind =]
theorem submultiset_iff {Q P : PSentence A} :
    Q.Submultiset P ↔
      (Q.toSentence : Multiset (NonemptyWord A)) ≤ (P.toSentence : Multiset (NonemptyWord A)) :=
  Iff.rfl

instance instDecidableRelSubmultiset : DecidableRel (Submultiset (A := A)) := fun Q P ↦
  inferInstanceAs (Decidable
    ((Q.toSentence : Multiset (NonemptyWord A)) ≤ (P.toSentence : Multiset (NonemptyWord A))))

theorem submultiset_refl (P : PSentence A) : P.Submultiset P := le_rfl

theorem submultiset_trans {P Q R : PSentence A} (h₁ : P.Submultiset Q) (h₂ : Q.Submultiset R) :
    P.Submultiset R := le_trans h₁ h₂

theorem submultiset_antisymm {P Q : PSentence A} (h₁ : P.Submultiset Q) (h₂ : Q.Submultiset P) :
    P = Q := by
  ext1
  have heq : (P.toSentence : Multiset (NonemptyWord A)) = (Q.toSentence : Multiset _) :=
    le_antisymm h₁ h₂
  exact (Multiset.coe_eq_coe.mp heq).eq_of_pairwise' P.sorted Q.sorted

theorem empty_submultiset (P : PSentence A) : (empty : PSentence A).Submultiset P := by
  simp [Submultiset]

theorem submultiset_empty_iff {Q : PSentence A} : Q.Submultiset empty ↔ Q = empty :=
  ⟨fun h ↦ submultiset_antisymm h (empty_submultiset Q), fun h ↦ h ▸ submultiset_refl _⟩

theorem Submultiset.size_le {Q P : PSentence A} (h : Q.Submultiset P) : Q.size ≤ P.size := by
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp h
  have hsum := congrArg (fun m : Multiset (NonemptyWord A) ↦ (m.map NonemptyWord.size).sum) hR
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hsum
  change P.size = Q.size + (R.map NonemptyWord.size).sum at hsum
  omega

theorem Submultiset.length_le {Q P : PSentence A} (h : Q.Submultiset P) : Q.length ≤ P.length :=
  Multiset.card_le_card (s := (Q.toSentence : Multiset (NonemptyWord A)))
    (t := (P.toSentence : Multiset (NonemptyWord A))) h

/-- Multiset difference `P ∖∖ Q` of two p-sentences, sorted into a p-sentence. -/
def sdiff (P Q : PSentence A) : PSentence A where
  toSentence := ((P.toSentence : Multiset (NonemptyWord A)) -
    (Q.toSentence : Multiset (NonemptyWord A))).sort (· ≥ ·)
  sorted := Multiset.pairwise_sort _ _

theorem sdiff_def (P Q : PSentence A) :
    P.sdiff Q = ⟨((P.toSentence : Multiset (NonemptyWord A)) -
      (Q.toSentence : Multiset (NonemptyWord A))).sort (· ≥ ·), Multiset.pairwise_sort _ _⟩ :=
  rfl

@[simp, grind =]
theorem coe_sdiff_toSentence (P Q : PSentence A) :
    ((P.sdiff Q).toSentence : Multiset (NonemptyWord A)) =
      (P.toSentence : Multiset (NonemptyWord A)) - (Q.toSentence : Multiset (NonemptyWord A)) :=
  Multiset.sort_eq ((P.toSentence : Multiset (NonemptyWord A)) -
    (Q.toSentence : Multiset (NonemptyWord A))) (· ≥ ·)

theorem mulSort_sdiff_of_submultiset {Q P : PSentence A} (h : Q.Submultiset P) :
    Q.mulSort (P.sdiff Q) = P := by
  rw [mulSort_def, ← P.sort_toSentence, Sentence.sort_eq_sort_iff]
  simp only [Sentence.coe_sort_toSentence, ← Multiset.coe_add, coe_sdiff_toSentence]
  exact add_tsub_cancel_of_le h

theorem sdiff_mulSort_of_submultiset {Q P : PSentence A} (h : Q.Submultiset P) :
    (P.sdiff Q).mulSort Q = P := by
  rw [mulSort_comm, mulSort_sdiff_of_submultiset h]

theorem sdiff_submultiset (P Q : PSentence A) : (P.sdiff Q).Submultiset P := by
  rw [submultiset_iff, coe_sdiff_toSentence]
  exact tsub_le_self

theorem size_sdiff_of_submultiset {Q P : PSentence A} (h : Q.Submultiset P) :
    (P.sdiff Q).size = P.size - Q.size := by
  have hmul := congrArg PSentence.size (mulSort_sdiff_of_submultiset h)
  rw [size_mulSort] at hmul
  omega

theorem sdiff_sdiff_of_submultiset {Q P : PSentence A} (h : Q.Submultiset P) :
    P.sdiff (P.sdiff Q) = Q := by
  ext1
  have heq : ((P.sdiff (P.sdiff Q)).toSentence : Multiset (NonemptyWord A)) =
      (Q.toSentence : Multiset (NonemptyWord A)) := by
    rw [coe_sdiff_toSentence, coe_sdiff_toSentence]
    exact tsub_tsub_cancel_of_le h
  exact (Multiset.coe_eq_coe.mp heq).eq_of_pairwise' (P.sdiff (P.sdiff Q)).sorted Q.sorted

@[simp]
theorem sdiff_empty (P : PSentence A) : P.sdiff empty = P := by
  ext1
  have heq : ((P.sdiff empty).toSentence : Multiset (NonemptyWord A)) =
      (P.toSentence : Multiset (NonemptyWord A)) := by simp
  exact (Multiset.coe_eq_coe.mp heq).eq_of_pairwise' (P.sdiff empty).sorted P.sorted

@[simp]
theorem sdiff_self (P : PSentence A) : P.sdiff P = empty := by
  ext1
  have heq : ((P.sdiff P).toSentence : Multiset (NonemptyWord A)) = 0 := by simp
  have hp : (P.sdiff P).toSentence.Perm [] := Multiset.coe_eq_coe.mp heq
  exact hp.eq_nil

/-- Finite set of all submultisets `Q ⊑ P` of a p-sentence `P`. -/
def submultisetFinset (P : PSentence A) : Finset (PSentence A) :=
  ((P.toSentence : Multiset (NonemptyWord A)).powerset.map fun m ↦
    ⟨m.sort (· ≥ ·), Multiset.pairwise_sort _ _⟩).toFinset

@[simp, grind =]
theorem mem_submultisetFinset_iff {Q P : PSentence A} :
    Q ∈ P.submultisetFinset ↔ Q.Submultiset P := by
  simp only [submultisetFinset, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_powerset]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [submultiset_iff]
    change ((m.sort (· ≥ ·) : List (NonemptyWord A)) : Multiset (NonemptyWord A)) ≤
      (P.toSentence : Multiset (NonemptyWord A))
    rw [Multiset.sort_eq m (· ≥ ·)]
    exact hm
  · intro h
    refine ⟨Q.toSentence, h, ?_⟩
    ext1
    have hp : ((Q.toSentence : Multiset (NonemptyWord A)).sort (· ≥ ·)).Perm Q.toSentence :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq (Q.toSentence : Multiset (NonemptyWord A)) (· ≥ ·))
    exact hp.eq_of_pairwise' (Multiset.pairwise_sort (Q.toSentence : Multiset (NonemptyWord A))
      (· ≥ ·)) Q.sorted

theorem Submultiset.eq_of_size_eq {Q P : PSentence A} (h : Q.Submultiset P)
    (hs : Q.size = P.size) : Q = P := by
  have hsd := size_sdiff_of_submultiset h
  rw [hs, Nat.sub_self, size_eq_zero_iff] at hsd
  have hmul := mulSort_sdiff_of_submultiset h
  rw [hsd, mulSort_empty] at hmul
  exact hmul

instance instFiniteSubtypeSize [Finite A] (n : ℕ) :
    Finite {P : PSentence A // P.size = n} := by
  refine Finite.of_surjective
    (fun I : {I : Sentence A // I.size = n} ↦ ⟨I.1.sort, by simp [I.2]⟩) ?_
  rintro ⟨P, hP⟩
  exact ⟨⟨P.toSentence, hP⟩, by ext1; simp⟩

noncomputable instance instFintypeSubtypeSize [Fintype A] (n : ℕ) :
    Fintype {P : PSentence A // P.size = n} :=
  Fintype.ofSurjective
    (fun I : {I : Sentence A // I.size = n} ↦ ⟨I.1.sort, by simp [I.2]⟩)
    (fun ⟨P, hP⟩ ↦ ⟨⟨P.toSentence, hP⟩, by ext1; simp⟩)

end PSentence

end PSentences

/-! ### Quasishuffle and Product Coefficients -/

section QuasishuffleAndCoeffR

namespace Sentence

/-- Recursive quasishuffle `I ⧢_Q J` of two sentences as a multiset of sentences. -/
def quasishuffle : Sentence A → Sentence A → Multiset (Sentence A)
  | [], J => {J}
  | I, [] => {I}
  | w :: I, v :: J =>
    (quasishuffle I (v :: J)).map (w :: ·) +
      (quasishuffle (w :: I) J).map (v :: ·) +
      (quasishuffle I J).map ((w ++ v) :: ·)

@[simp, grind =]
theorem quasishuffle_nil_left (J : Sentence A) : quasishuffle ([] : Sentence A) J = {J} := by
  cases J <;> simp [quasishuffle]

@[simp, grind =]
theorem quasishuffle_nil_right (I : Sentence A) : quasishuffle I ([] : Sentence A) = {I} := by
  cases I <;> simp [quasishuffle]

@[simp, grind =]
theorem quasishuffle_cons_cons (w : NonemptyWord A) (I : Sentence A) (v : NonemptyWord A)
    (J : Sentence A) :
    quasishuffle (w :: I) (v :: J) =
      (quasishuffle I (v :: J)).map (w :: ·) +
        (quasishuffle (w :: I) J).map (v :: ·) +
        (quasishuffle I J).map ((w ++ v) :: ·) := by
  simp [quasishuffle]

theorem size_eq_of_mem_quasishuffle : ∀ {I J K : Sentence A},
    K ∈ quasishuffle I J → K.size = I.size + J.size
  | [], _, _, h => by simp only [quasishuffle_nil_left, Multiset.mem_singleton] at h; subst h; simp
  | _ :: _, [], _, h => by
    simp only [quasishuffle_nil_right, Multiset.mem_singleton] at h; subst h; simp
  | w :: I, v :: J, K, h => by
    rw [quasishuffle_cons_cons] at h
    rcases Multiset.mem_add.mp h with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · rcases Multiset.mem_map.mp h1 with ⟨K', hK', rfl⟩
        have ih := size_eq_of_mem_quasishuffle hK'
        simp only [size_cons] at ih ⊢; omega
      · rcases Multiset.mem_map.mp h2 with ⟨K', hK', rfl⟩
        have ih := size_eq_of_mem_quasishuffle hK'
        simp only [size_cons] at ih ⊢; omega
    · rcases Multiset.mem_map.mp h3 with ⟨K', hK', rfl⟩
      have ih := size_eq_of_mem_quasishuffle hK'
      simp only [size_cons, NonemptyWord.size_append] at ih ⊢; omega

/-- The finite set of weak-sentence decompositions `(Y, Z)` realizing `K` as a quasishuffle of
`I` and `J`: both `Y` and `Z` have length `K.length`, `Y.flatten = I`, `Z.flatten = J`, and
slotwise concatenation `Y[k] ++ Z[k]` equals `K[k].val`. -/
def quasishufflePairs [DecidableEq A] (I J K : Sentence A) :
    Finset (WeakSentence A × WeakSentence A) :=
  (WeakSentence.rightContainedFinset K).image (fun Z ↦ (WeakSentence.rightDiv K Z, Z)) |>.filter
    fun yz ↦ WeakSentence.flatten yz.1 = I ∧ WeakSentence.flatten yz.2 = J

@[simp, grind =]
theorem mem_quasishufflePairs_iff [DecidableEq A] {I J K : Sentence A}
    {yz : WeakSentence A × WeakSentence A} :
    yz ∈ quasishufflePairs I J K ↔
      yz.1.length = K.length ∧ yz.2.length = K.length ∧
        WeakSentence.flatten yz.1 = I ∧ WeakSentence.flatten yz.2 = J ∧
        List.zipWith (· ++ ·) yz.1 yz.2 = K.map NonemptyWord.val := by
  simp only [quasishufflePairs, Finset.mem_filter, Finset.mem_image,
    WeakSentence.mem_rightContainedFinset_iff]
  constructor
  · rintro ⟨⟨Z, hZ, rfl⟩, hflat1, hflat2⟩
    exact ⟨WeakSentence.length_rightDiv hZ.1, hZ.1, hflat1, hflat2,
      WeakSentence.rightDiv_append_eq_of_rightContained hZ⟩
  · rintro ⟨h1, h2, hf1, hf2, hzip⟩
    obtain ⟨hrc, hdiv⟩ := WeakSentence.rightDiv_unique h1 h2 hzip
    exact ⟨⟨yz.2, hrc, Prod.ext hdiv.symm rfl⟩, hf1, hf2⟩

private lemma quasishufflePairs_nil [DecidableEq A] (I J : Sentence A) :
    (quasishufflePairs I J []).card = if I = [] ∧ J = [] then 1 else 0 := by
  by_cases h : I = [] ∧ J = []
  · rcases h with ⟨rfl, rfl⟩
    have heq : quasishufflePairs ([] : Sentence A) [] [] = {([], [])} := by
      ext ⟨Y, Z⟩
      simp only [mem_quasishufflePairs_iff, Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun ⟨hY, hZ, _⟩ ↦ ⟨List.length_eq_zero_iff.mp hY, List.length_eq_zero_iff.mp hZ⟩,
        fun ⟨hY, hZ⟩ ↦ by subst hY hZ; simp⟩
    rw [heq, Finset.card_singleton]
    simp
  · have hemp : quasishufflePairs I J [] = ∅ := by
      ext ⟨Y, Z⟩
      simp only [mem_quasishufflePairs_iff, Finset.notMem_empty, iff_false, not_and]
      intro hY hZ hf1 hf2 _
      have hY0 : Y = [] := List.length_eq_zero_iff.mp hY
      have hZ0 : Z = [] := List.length_eq_zero_iff.mp hZ
      rw [hY0, WeakSentence.flatten_nil] at hf1
      rw [hZ0, WeakSentence.flatten_nil] at hf2
      exact h ⟨hf1.symm, hf2.symm⟩
    rw [hemp, Finset.card_empty]
    simp [h]

private def consPairEmb (y z : List A) :
    (WeakSentence A × WeakSentence A) ↪ (WeakSentence A × WeakSentence A) :=
  ⟨fun yz ↦ (y :: yz.1, z :: yz.2), fun a b h ↦ by
    simp only [Prod.ext_iff, List.cons.injEq, true_and] at h
    exact Prod.ext h.1 h.2⟩

private lemma quasishufflePairs_cons_split [DecidableEq A] (I J : Sentence A)
    (u : NonemptyWord A) (K : Sentence A) :
    quasishufflePairs I J (u :: K) =
      (match I with
        | [] => ∅
        | w :: I' => if w = u then (quasishufflePairs I' J K).map (consPairEmb u.val []) else ∅) ∪
      (match J with
        | [] => ∅
        | v :: J' => if v = u then (quasishufflePairs I J' K).map (consPairEmb [] u.val) else ∅) ∪
      (match I, J with
        | w :: I', v :: J' =>
          if w ++ v = u then (quasishufflePairs I' J' K).map (consPairEmb w.val v.val) else ∅
        | _, _ => ∅) := by
  ext ⟨Y, Z⟩
  simp only [Finset.mem_union, mem_quasishufflePairs_iff]
  constructor
  · rintro ⟨hY, hZ, hf1, hf2, hzip⟩
    cases Y with
    | nil => simp at hY
    | cons y Y' =>
      cases Z with
      | nil => simp at hZ
      | cons z Z' =>
        have hY' : Y'.length = K.length := by simpa [List.length_cons] using hY
        have hZ' : Z'.length = K.length := by simpa [List.length_cons] using hZ
        simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq] at hzip
        obtain ⟨hyz, hzip'⟩ := hzip
        by_cases hy : y = [] <;> by_cases hz : z = []
        · rw [hy, hz, List.nil_append] at hyz
          exact absurd hyz.symm u.ne_nil
        · rw [hy, List.nil_append] at hyz
          rw [hy, WeakSentence.flatten_cons_nil] at hf1
          rw [WeakSentence.flatten_cons_of_ne_nil hz] at hf2
          subst hf2
          refine Or.inl (Or.inr ?_)
          have hvu : (⟨z, hz⟩ : NonemptyWord A) = u := NonemptyWord.ext hyz
          simp only [hvu, ↓reduceIte, Finset.mem_map, mem_quasishufflePairs_iff, consPairEmb]
          refine ⟨(Y', Z'), ⟨hY', hZ', hf1, rfl, hzip'⟩, ?_⟩
          change ([] :: Y', u.val :: Z') = (y :: Y', z :: Z')
          rw [hy, hyz]
        · rw [hz, List.append_nil] at hyz
          rw [WeakSentence.flatten_cons_of_ne_nil hy] at hf1
          rw [hz, WeakSentence.flatten_cons_nil] at hf2
          subst hf1
          refine Or.inl (Or.inl ?_)
          have hwu : (⟨y, hy⟩ : NonemptyWord A) = u := NonemptyWord.ext hyz
          simp only [hwu, ↓reduceIte, Finset.mem_map, mem_quasishufflePairs_iff, consPairEmb]
          refine ⟨(Y', Z'), ⟨hY', hZ', rfl, hf2, hzip'⟩, ?_⟩
          change (u.val :: Y', [] :: Z') = (y :: Y', z :: Z')
          rw [hz, hyz]
        · rw [WeakSentence.flatten_cons_of_ne_nil hy] at hf1
          rw [WeakSentence.flatten_cons_of_ne_nil hz] at hf2
          subst hf1 hf2
          refine Or.inr ?_
          have hwu : (⟨y, hy⟩ : NonemptyWord A) ++ ⟨z, hz⟩ = u := NonemptyWord.ext hyz
          simp only [hwu, ↓reduceIte, Finset.mem_map, mem_quasishufflePairs_iff, consPairEmb]
          exact ⟨(Y', Z'), ⟨hY', hZ', rfl, rfl, hzip'⟩, rfl⟩
  · rintro ((h1 | h2) | h3)
    · cases I with
      | nil => simp at h1
      | cons w I' =>
        by_cases hwu : w = u
        · subst hwu
          simp only [↓reduceIte, Finset.mem_map, mem_quasishufflePairs_iff, consPairEmb] at h1
          rcases h1 with ⟨⟨Y', Z'⟩, ⟨hY', hZ', hf1', hf2', hzip'⟩, hEq⟩
          have hYeq : w.val :: Y' = Y := congrArg Prod.fst hEq
          have hZeq : [] :: Z' = Z := congrArg Prod.snd hEq
          rw [← hYeq, ← hZeq]
          exact ⟨by simp [hY'], by simp [hZ'], by simp [w.ne_nil, hf1'],
            by simp [hf2'], by simp [hzip']⟩
        · simp [hwu] at h1
    · cases J with
      | nil => simp at h2
      | cons v J' =>
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, Finset.mem_map, mem_quasishufflePairs_iff, consPairEmb] at h2
          rcases h2 with ⟨⟨Y', Z'⟩, ⟨hY', hZ', hf1', hf2', hzip'⟩, hEq⟩
          have hYeq : [] :: Y' = Y := congrArg Prod.fst hEq
          have hZeq : v.val :: Z' = Z := congrArg Prod.snd hEq
          rw [← hYeq, ← hZeq]
          exact ⟨by simp [hY'], by simp [hZ'], by simp [hf1'],
            by simp [v.ne_nil, hf2'], by simp [hzip']⟩
        · simp [hvu] at h2
    · cases I with
      | nil => simp at h3
      | cons w I' =>
        cases J with
        | nil => simp at h3
        | cons v J' =>
          by_cases hwu : w ++ v = u
          · simp only [hwu, ↓reduceIte, Finset.mem_map, mem_quasishufflePairs_iff,
              consPairEmb] at h3
            rcases h3 with ⟨⟨Y', Z'⟩, ⟨hY', hZ', hf1', hf2', hzip'⟩, hEq⟩
            have hYeq : w.val :: Y' = Y := congrArg Prod.fst hEq
            have hZeq : v.val :: Z' = Z := congrArg Prod.snd hEq
            rw [← hYeq, ← hZeq]
            exact ⟨by simp [hY'], by simp [hZ'], by simp [w.ne_nil, hf1'],
              by simp [v.ne_nil, hf2'], by simp [← hwu, hzip']⟩
          · simp [hwu] at h3

private lemma quasishufflePairs_cons_card [DecidableEq A] (I J : Sentence A)
    (u : NonemptyWord A) (K : Sentence A) :
    (quasishufflePairs I J (u :: K)).card =
      (match I with
        | [] => 0
        | w :: I' => if w = u then (quasishufflePairs I' J K).card else 0) +
      (match J with
        | [] => 0
        | v :: J' => if v = u then (quasishufflePairs I J' K).card else 0) +
      (match I, J with
        | w :: I', v :: J' => if w ++ v = u then (quasishufflePairs I' J' K).card else 0
        | _, _ => 0) := by
  rw [quasishufflePairs_cons_split]
  let S1 : Finset (WeakSentence A × WeakSentence A) := match I with
    | [] => ∅
    | w :: I' => if w = u then (quasishufflePairs I' J K).map (consPairEmb u.val []) else ∅
  let S2 : Finset (WeakSentence A × WeakSentence A) := match J with
    | [] => ∅
    | v :: J' => if v = u then (quasishufflePairs I J' K).map (consPairEmb [] u.val) else ∅
  let S3 : Finset (WeakSentence A × WeakSentence A) := match I, J with
    | w :: I', v :: J' =>
      if w ++ v = u then (quasishufflePairs I' J' K).map (consPairEmb w.val v.val) else ∅
    | _, _ => ∅
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ⟨Y, Z⟩ h1 h2
    cases I with
    | nil => simp [S1] at h1
    | cons w I' =>
      by_cases hwu : w = u
      · simp only [S1, hwu, ↓reduceIte, Finset.mem_map, consPairEmb] at h1
        rcases h1 with ⟨⟨fst₁, snd₁⟩, _, h1eq⟩
        have h1fst : u.val :: fst₁ = Y := congrArg Prod.fst h1eq
        have hYhead : Y.head? = some u.val := by rw [← h1fst]; rfl
        cases J with
        | nil => simp [S2] at h2
        | cons v J' =>
          by_cases hvu : v = u
          · simp only [S2, hvu, ↓reduceIte, Finset.mem_map, consPairEmb] at h2
            rcases h2 with ⟨⟨fst₂, snd₂⟩, _, h2eq⟩
            have h2fst : [] :: fst₂ = Y := congrArg Prod.fst h2eq
            have hYnil : Y.head? = some [] := by rw [← h2fst]; rfl
            rw [hYhead] at hYnil
            exact u.ne_nil (Option.some.inj hYnil)
          · simp [S2, hvu] at h2
      · simp [S1, hwu] at h1
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro ⟨Y, Z⟩ h12 h3
    cases I with
    | nil => simp [S3] at h3
    | cons w I' =>
      cases J with
      | nil => simp [S3] at h3
      | cons v J' =>
        by_cases hwu : w ++ v = u
        · simp only [S3, hwu, ↓reduceIte, Finset.mem_map, consPairEmb] at h3
          rcases h3 with ⟨⟨fst₃, snd₃⟩, _, h3eq⟩
          have h3fst : w.val :: fst₃ = Y := congrArg Prod.fst h3eq
          have h3snd : v.val :: snd₃ = Z := congrArg Prod.snd h3eq
          have hYhd : Y.head? = some w.val := by rw [← h3fst]; rfl
          have hZhd : Z.head? = some v.val := by rw [← h3snd]; rfl
          rcases Finset.mem_union.mp h12 with h1 | h2
          · by_cases hw : w = u
            · simp only [S1, hw, ↓reduceIte, Finset.mem_map, consPairEmb] at h1
              rcases h1 with ⟨⟨fst₁, snd₁⟩, _, h1eq⟩
              have h1snd : [] :: snd₁ = Z := congrArg Prod.snd h1eq
              have hZnil : Z.head? = some [] := by rw [← h1snd]; rfl
              rw [hZhd] at hZnil
              exact v.ne_nil (Option.some.inj hZnil)
            · simp [S1, hw] at h1
          · by_cases hv : v = u
            · simp only [S2, hv, ↓reduceIte, Finset.mem_map, consPairEmb] at h2
              rcases h2 with ⟨⟨fst₂, snd₂⟩, _, h2eq⟩
              have h2fst : [] :: fst₂ = Y := congrArg Prod.fst h2eq
              have hYnil : Y.head? = some [] := by rw [← h2fst]; rfl
              rw [hYhd] at hYnil
              exact w.ne_nil (Option.some.inj hYnil)
            · simp [S2, hv] at h2
        · simp [S3, hwu] at h3
  have hc1 : S1.card = match I with
      | [] => 0
      | w :: I' => if w = u then (quasishufflePairs I' J K).card else 0 := by
    cases I with
    | nil => rfl
    | cons w I' => by_cases hw : w = u <;> simp [S1, hw]
  have hc2 : S2.card = match J with
      | [] => 0
      | v :: J' => if v = u then (quasishufflePairs I J' K).card else 0 := by
    cases J with
    | nil => rfl
    | cons v J' => by_cases hv : v = u <;> simp [S2, hv]
  have hc3 : S3.card = match I, J with
      | w :: I', v :: J' => if w ++ v = u then (quasishufflePairs I' J' K).card else 0
      | _, _ => 0 := by
    cases I with
    | nil => rfl
    | cons w I' =>
      cases J with
      | nil => rfl
      | cons v J' => by_cases h : w ++ v = u <;> simp [S3, h]
  have hunion : (S1 ∪ S2 ∪ S3).card = S1.card + S2.card + S3.card := by
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  change (S1 ∪ S2 ∪ S3).card = _
  rw [hunion, hc1, hc2, hc3]
  cases I <;> cases J <;> rfl

/-- Combinatorial interpretation of quasishuffle multiplicities: the multiplicity of `K` in
`I ⧢_Q J` equals the cardinality of `quasishufflePairs I J K`. -/
theorem quasishuffle_count_eq_card_quasishufflePairs [DecidableEq A] (I J K : Sentence A) :
    (quasishuffle I J).count K = (quasishufflePairs I J K).card := by
  induction K generalizing I J with
  | nil =>
    rw [quasishufflePairs_nil]
    cases I with
    | nil =>
      cases J with
      | nil => simp
      | cons v J' =>
        simp only [quasishuffle_nil_left, Multiset.count_singleton]
        have hne : (v :: J') ≠ [] := List.cons_ne_nil _ _
        simp [hne]
    | cons w I =>
      cases J with
      | nil => simp
      | cons v J =>
        simp only [quasishuffle_cons_cons, Multiset.count_add, Multiset.count_map]
        have h0 (M : Multiset (Sentence A)) (x : NonemptyWord A) :
            Multiset.card (Multiset.filter (fun s ↦ [] = x :: s) M) = 0 := by
          have hflt : Multiset.filter (fun s ↦ [] = x :: s) M = 0 :=
            Multiset.filter_eq_nil.mpr (fun _ _ h ↦ by simp at h)
          rw [hflt, Multiset.card_zero]
        simp only [h0, Nat.add_zero]
        rfl
  | cons u K ih =>
    rw [quasishufflePairs_cons_card]
    cases I with
    | nil =>
      cases J with
      | nil => simp
      | cons v J' =>
        simp only [quasishuffle_nil_left, Multiset.count_singleton]
        by_cases hvu : v = u
        · subst hvu
          by_cases hJK : J' = K
          · subst hJK; simp [← ih [] J']
          · simp [Ne.symm hJK, ← ih [] J']
        · simp [hvu, Ne.symm hvu]
    | cons w I' =>
      cases J with
      | nil =>
        simp only [quasishuffle_nil_right, Multiset.count_singleton]
        by_cases hwu : w = u
        · subst hwu
          by_cases hIK : I' = K
          · subst hIK; simp [← ih I' []]
          · simp [Ne.symm hIK, ← ih I' []]
        · simp [hwu, Ne.symm hwu]
      | cons v J' =>
        simp only [quasishuffle_cons_cons, Multiset.count_add, Multiset.count_map]
        have hcnt (M : Multiset (Sentence A)) (x : NonemptyWord A) :
            Multiset.card (Multiset.filter (fun s ↦ u :: K = x :: s) M) =
              if x = u then M.count K else 0 := by
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte, List.cons.injEq, true_and]
            rw [← Multiset.countP_eq_card_filter]
            simp only [Multiset.count]
          · have hflt : Multiset.filter (fun s ↦ u :: K = x :: s) M = 0 :=
              Multiset.filter_eq_nil.mpr (fun _ _ h ↦ hxu (List.cons.inj h).1.symm)
            rw [hflt, Multiset.card_zero]
            simp [hxu]
        rw [hcnt _ w, hcnt _ v, hcnt _ (w ++ v)]
        simp only [ih]

end Sentence

namespace PSentence

variable [LinearOrder A]

/-- The finite set of weak-sentence pairs `(Y, Z)` realizing the colored monomial multiplication
coefficient `r^Q_{P, S}`: `Y.length = Q.length`, `Z.length = Q.length`, `Y.sort = P`, `Z.sort = S`,
and slotwise concatenation `Y[k] ++ Z[k]` equals `Q.toSentence[k].val`. -/
def coeffRPairs (P S Q : PSentence A) : Finset (WeakSentence A × WeakSentence A) :=
  (WeakSentence.rightContainedFinset Q.toSentence).image
      (fun Z ↦ (WeakSentence.rightDiv Q.toSentence Z, Z)) |>.filter
    fun yz ↦ WeakSentence.sort yz.1 = P ∧ WeakSentence.sort yz.2 = S

@[simp, grind =]
theorem mem_coeffRPairs_iff {P S Q : PSentence A} {yz : WeakSentence A × WeakSentence A} :
    yz ∈ coeffRPairs P S Q ↔
      yz.1.length = Q.length ∧ yz.2.length = Q.length ∧
        WeakSentence.sort yz.1 = P ∧ WeakSentence.sort yz.2 = S ∧
        List.zipWith (· ++ ·) yz.1 yz.2 = Q.toSentence.map NonemptyWord.val := by
  simp only [coeffRPairs, Finset.mem_filter, Finset.mem_image,
    WeakSentence.mem_rightContainedFinset_iff, length_def, Sentence.length_eq_list_length]
  constructor
  · rintro ⟨⟨Z, hZ, rfl⟩, hs1, hs2⟩
    exact ⟨WeakSentence.length_rightDiv hZ.1, hZ.1, hs1, hs2,
      WeakSentence.rightDiv_append_eq_of_rightContained hZ⟩
  · rintro ⟨h1, h2, hs1, hs2, hzip⟩
    obtain ⟨hrc, hdiv⟩ := WeakSentence.rightDiv_unique h1 h2 hzip
    exact ⟨⟨yz.2, hrc, Prod.ext hdiv.symm rfl⟩, hs1, hs2⟩

/-- The colored monomial multiplication coefficient `r^Q_{P, S}`: the number of pairs `(Y, Z)` of
weak sentences of length `Q.length` such that `sort(Y) = P`, `sort(Z) = S`, and
`(y₁ z₁, ..., y_m z_m) = Q`. -/
def coeffR (P S Q : PSentence A) : ℕ :=
  (coeffRPairs P S Q).card

theorem coeffR_def (P S Q : PSentence A) : coeffR P S Q = (coeffRPairs P S Q).card := rfl

theorem coeffR_eq_ncard (P S Q : PSentence A) :
    coeffR P S Q =
      ((coeffRPairs P S Q : Finset (WeakSentence A × WeakSentence A)).attach).card := by
  rw [coeffR_def, Finset.card_attach]

theorem size_eq_of_coeffR_ne_zero {P S Q : PSentence A} (h : coeffR P S Q ≠ 0) :
    Q.size = P.size + S.size := by
  obtain ⟨yz, hyz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [mem_coeffRPairs_iff] at hyz
  obtain ⟨h1, h2, hs1, hs2, hzip⟩ := hyz
  have hq : Q.size = (List.map List.length (Q.toSentence.map NonemptyWord.val)).sum := by
    change (Q.toSentence.map NonemptyWord.size).sum = _
    rw [List.map_map]
    rfl
  rw [← hzip] at hq
  have hsum : ∀ (Y Z : WeakSentence A), Y.length = Z.length →
      ((List.zipWith (· ++ ·) Y Z).map List.length).sum =
        (Y.map List.length).sum + (Z.map List.length).sum := by
    intro Y Z hYZ
    induction Y generalizing Z with
    | nil => cases Z with | nil => rfl | cons _ _ => simp at hYZ
    | cons y Y ih =>
      cases Z with
      | nil => simp at hYZ
      | cons z Z =>
        have hYZ' : Y.length = Z.length := by simpa [List.length_cons] using hYZ
        simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.length_append,
          ih Z hYZ']
        omega
  rw [hq, hsum yz.1 yz.2 (h1.trans h2.symm), ← WeakSentence.size_flatten,
    ← WeakSentence.size_flatten]
  rw [← hs1, WeakSentence.sort_def, size_sort, ← hs2, WeakSentence.sort_def, size_sort]

/-- Finite support `mulSupport P S` containing every `Q` with `coeffR P S Q ≠ 0`. -/
def mulSupport (P S : PSentence A) : Finset (PSentence A) :=
  (P.toSentence.permutations.toFinset ×ˢ S.toSentence.permutations.toFinset).biUnion fun IJ ↦
    ((Sentence.quasishuffle IJ.1 IJ.2).map Sentence.sort).toFinset

theorem mem_mulSupport_of_coeffR_ne_zero {P S Q : PSentence A} (h : coeffR P S Q ≠ 0) :
    Q ∈ mulSupport P S := by
  obtain ⟨⟨Y, Z⟩, hyz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [mem_coeffRPairs_iff] at hyz
  obtain ⟨hY, hZ, hYs, hZs, hzip⟩ := hyz
  have hq : Q.toSentence ∈
      Sentence.quasishuffle (WeakSentence.flatten Y) (WeakSentence.flatten Z) := by
    have hcnt := Sentence.quasishuffle_count_eq_card_quasishufflePairs
      (WeakSentence.flatten Y) (WeakSentence.flatten Z) Q.toSentence
    have hmem : (Y, Z) ∈ Sentence.quasishufflePairs
        (WeakSentence.flatten Y) (WeakSentence.flatten Z) Q.toSentence :=
      Sentence.mem_quasishufflePairs_iff.mpr ⟨hY, hZ, rfl, rfl, hzip⟩
    exact Multiset.count_pos.mp (hcnt ▸ Finset.card_pos.mpr ⟨(Y, Z), hmem⟩)
  have hYs' : Sentence.sort (WeakSentence.flatten Y) = Sentence.sort P.toSentence := by
    rw [← WeakSentence.sort_def, hYs, PSentence.sort_toSentence]
  have hZs' : Sentence.sort (WeakSentence.flatten Z) = Sentence.sort S.toSentence := by
    rw [← WeakSentence.sort_def, hZs, PSentence.sort_toSentence]
  have hYperm : WeakSentence.flatten Y ∈ P.toSentence.permutations :=
    List.mem_permutations.mpr (Sentence.sort_eq_iff_perm.mp hYs')
  have hZperm : WeakSentence.flatten Z ∈ S.toSentence.permutations :=
    List.mem_permutations.mpr (Sentence.sort_eq_iff_perm.mp hZs')
  simp only [mulSupport, Finset.mem_biUnion, Finset.mem_product, List.mem_toFinset,
    Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨(WeakSentence.flatten Y, WeakSentence.flatten Z), ⟨hYperm, hZperm⟩, Q.toSentence,
    hq, Q.sort_toSentence⟩

omit [LinearOrder A] in
private lemma zipWith_append_eq_right_of_forall_nil :
    ∀ {Y Z : WeakSentence A}, Y.length = Z.length → (∀ y ∈ Y, y = []) →
      List.zipWith (· ++ ·) Y Z = Z
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | y :: Y, z :: Z, h, hy => by
    have hy0 : y = [] := hy y List.mem_cons_self
    subst hy0
    simp only [List.zipWith_cons_cons, List.nil_append, List.cons.injEq, true_and]
    exact zipWith_append_eq_right_of_forall_nil (Nat.succ.inj h)
      fun w hw ↦ hy w (List.mem_cons_of_mem _ hw)

omit [LinearOrder A] in
private lemma zipWith_append_eq_left_of_forall_nil :
    ∀ {Y Z : WeakSentence A}, Y.length = Z.length → (∀ z ∈ Z, z = []) →
      List.zipWith (· ++ ·) Y Z = Y
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | y :: Y, z :: Z, h, hz => by
    have hz0 : z = [] := hz z List.mem_cons_self
    subst hz0
    simp only [List.zipWith_cons_cons, List.append_nil, List.cons.injEq, true_and]
    exact zipWith_append_eq_left_of_forall_nil (Nat.succ.inj h)
      fun w hw ↦ hz w (List.mem_cons_of_mem _ hw)

@[simp]
theorem coeffR_empty_left (S Q : PSentence A) :
    coeffR empty S Q = if Q = S then 1 else 0 := by
  by_cases hQS : Q = S
  · subst hQS
    have hset : coeffRPairs empty Q Q =
        {(List.replicate Q.length [], Q.toSentence.map NonemptyWord.val)} := by
      ext ⟨Y, Z⟩
      simp only [mem_coeffRPairs_iff, Finset.mem_singleton, Prod.ext_iff, WeakSentence.sort_def]
      constructor
      · rintro ⟨hY, hZ, hYs, _, hzip⟩
        have hYf : WeakSentence.flatten Y = [] := by
          have hp : (WeakSentence.flatten Y).Perm [] := by
            rw [← Sentence.sort_eq_iff_perm, PSentence.sort_nil]
            exact hYs
          exact List.Perm.eq_nil hp
        have hYnil := WeakSentence.forall_nil_of_flatten_eq_nil hYf
        have hZeq : Z = Q.toSentence.map NonemptyWord.val := by
          rwa [zipWith_append_eq_right_of_forall_nil (hY.trans hZ.symm) hYnil] at hzip
        exact ⟨List.eq_replicate_iff.mpr ⟨hY, hYnil⟩, hZeq⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨List.length_replicate, by simp [length], ?_, by simp, ?_⟩
        · simp [WeakSentence.flatten_replicate_nil, PSentence.sort_nil]
        · exact zipWith_append_eq_right_of_forall_nil (by simp [length])
            (fun y hy ↦ List.eq_of_mem_replicate hy)
    rw [coeffR_def, hset, Finset.card_singleton]
    simp
  · have hset : coeffRPairs empty S Q = ∅ := by
      ext ⟨Y, Z⟩
      simp only [mem_coeffRPairs_iff, Finset.notMem_empty, iff_false, not_and,
        WeakSentence.sort_def]
      intro hY hZ hYs hZs hzip
      have hYf : WeakSentence.flatten Y = [] := by
        have hp : (WeakSentence.flatten Y).Perm [] := by
          rw [← Sentence.sort_eq_iff_perm, PSentence.sort_nil]
          exact hYs
        exact List.Perm.eq_nil hp
      have hYnil := WeakSentence.forall_nil_of_flatten_eq_nil hYf
      have hZeq : Z = Q.toSentence.map NonemptyWord.val := by
        rwa [zipWith_append_eq_right_of_forall_nil (hY.trans hZ.symm) hYnil] at hzip
      rw [hZeq, WeakSentence.flatten_map_val, sort_toSentence] at hZs
      exact hQS hZs
    rw [coeffR_def, hset, Finset.card_empty]
    simp [hQS]

@[simp]
theorem coeffR_empty_right (P Q : PSentence A) :
    coeffR P empty Q = if Q = P then 1 else 0 := by
  by_cases hQP : Q = P
  · subst hQP
    have hset : coeffRPairs Q empty Q =
        {(Q.toSentence.map NonemptyWord.val, List.replicate Q.length [])} := by
      ext ⟨Y, Z⟩
      simp only [mem_coeffRPairs_iff, Finset.mem_singleton, Prod.ext_iff, WeakSentence.sort_def]
      constructor
      · rintro ⟨hY, hZ, _, hZs, hzip⟩
        have hZf : WeakSentence.flatten Z = [] := by
          have hp : (WeakSentence.flatten Z).Perm [] := by
            rw [← Sentence.sort_eq_iff_perm, PSentence.sort_nil]
            exact hZs
          exact List.Perm.eq_nil hp
        have hZnil := WeakSentence.forall_nil_of_flatten_eq_nil hZf
        have hYeq : Y = Q.toSentence.map NonemptyWord.val := by
          rwa [zipWith_append_eq_left_of_forall_nil (hY.trans hZ.symm) hZnil] at hzip
        exact ⟨hYeq, List.eq_replicate_iff.mpr ⟨hZ, hZnil⟩⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨by simp [length], List.length_replicate, by simp, ?_, ?_⟩
        · simp [WeakSentence.flatten_replicate_nil, PSentence.sort_nil]
        · exact zipWith_append_eq_left_of_forall_nil (by simp [length])
            (fun z hz ↦ List.eq_of_mem_replicate hz)
    rw [coeffR_def, hset, Finset.card_singleton]
    simp
  · have hset : coeffRPairs P empty Q = ∅ := by
      ext ⟨Y, Z⟩
      simp only [mem_coeffRPairs_iff, Finset.notMem_empty, iff_false, not_and,
        WeakSentence.sort_def]
      intro hY hZ hYs hZs hzip
      have hZf : WeakSentence.flatten Z = [] := by
        have hp : (WeakSentence.flatten Z).Perm [] := by
          rw [← Sentence.sort_eq_iff_perm, PSentence.sort_nil]
          exact hZs
        exact List.Perm.eq_nil hp
      have hZnil := WeakSentence.forall_nil_of_flatten_eq_nil hZf
      have hYeq : Y = Q.toSentence.map NonemptyWord.val := by
        rwa [zipWith_append_eq_left_of_forall_nil (hY.trans hZ.symm) hZnil] at hzip
      rw [hYeq, WeakSentence.flatten_map_val, sort_toSentence] at hYs
      exact hQP hYs
    rw [coeffR_def, hset, Finset.card_empty]
    simp [hQP]

end PSentence

end QuasishuffleAndCoeffR

end Papers.arxiv_2412_11013
