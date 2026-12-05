module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.BiSC

/-!
# 1-Quicksortable Permutations and BiSC Basis

Formalization in Lean under standard Lean axioms of Claesson's single-pass quicksort operator
`quickPass` (`bisc_subm.tex`, Section 2.2, "$1$-quicksortable permutations", lines 649–669), its
unconditional all-`n` characterization by Hannah's three-pattern basis
`{321, 2413, (2143, {(2, 2)})}`, its minimal mesh-pattern basis property (`IsMeshBasis`), and the
exact `BiSC(A_{≤ 5}, 4)` rediscovery. Hannah's regular-expression bijection with
`(a + (ab^*)(cc^*))^*` and exact OEIS `A034943` enumeration live in
`Papers.arxiv_2411_17778.QuicksortRegex`.

## Main declarations

- **Single-pass quicksort**: `IsStrongFixedPointInWord`, `IsStrongFixedPoint`, `finPermWord`,
  `rightmostSfp?`, `quickPass`, `IsOneQuicksortable`, `isOneQuicksortable_def`.
- **Basis & `BiSC` verification**: `quicksortPerm2413`, `quicksortPerm2143`, `quicksortMesh2143`,
  `quicksortBasis`, `isOneQuicksortable_iff_avoidsMesh`, `isMeshBasis_quicksortBasis`,
  `biscOnSet_oneQuicksortable_five_four`, `oneQuicksortableSet_eq_avoidsSet_biscOnSet`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`):
- Section 2.2, "$1$-quicksortable permutations" (lines 649–669): `quickPass`,
  `IsOneQuicksortable`, `quicksortBasis`, `isOneQuicksortable_iff_avoidsMesh`,
  `biscOnSet_oneQuicksortable_five_four` (with regex bijection and `A034943` enumeration in
  `Papers.arxiv_2411_17778.QuicksortRegex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17778

/-! ### 1. Strong Fixed Points, `quickPass`, and `IsOneQuicksortable` -/

/-- Index `idx` is a strong fixed point in word `w` when every preceding letter is smaller than
`w[idx]` and every following letter is larger than `w[idx]`. -/
def IsStrongFixedPointInWord (w : List ℕ) (idx : Fin w.length) : Prop :=
  (∀ j : Fin w.length, j < idx → w[j.val] < w[idx.val]) ∧
    (∀ j : Fin w.length, idx < j → w[idx.val] < w[j.val])

theorem isStrongFixedPointInWord_def (w : List ℕ) (idx : Fin w.length) :
    IsStrongFixedPointInWord w idx ↔
      (∀ j : Fin w.length, j < idx → w[j.val] < w[idx.val]) ∧
        (∀ j : Fin w.length, idx < j → w[idx.val] < w[j.val]) := Iff.rfl

instance instDecidableIsStrongFixedPointInWord (w : List ℕ) (idx : Fin w.length) :
    Decidable (IsStrongFixedPointInWord w idx) :=
  decidable_of_iff
    ((∀ j : Fin w.length, j < idx → w[j.val] < w[idx.val]) ∧
      (∀ j : Fin w.length, idx < j → w[idx.val] < w[j.val]))
    (isStrongFixedPointInWord_def w idx).symm

/-- Index `i` is a strong fixed point in `π : FinPerm` when every preceding element is smaller than
`π.perm i` and every following element is larger than `π.perm i`. -/
def IsStrongFixedPoint (π : FinPerm) (i : Fin π.len) : Prop :=
  (∀ j : Fin π.len, j < i → π.perm j < π.perm i) ∧
    (∀ j : Fin π.len, i < j → π.perm i < π.perm j)

theorem isStrongFixedPoint_iff (π : FinPerm) (i : Fin π.len) :
    IsStrongFixedPoint π i ↔
      (∀ j : Fin π.len, j < i → π.perm j < π.perm i) ∧
        (∀ j : Fin π.len, i < j → π.perm i < π.perm j) := Iff.rfl

instance instDecidableIsStrongFixedPoint (π : FinPerm) (i : Fin π.len) :
    Decidable (IsStrongFixedPoint π i) :=
  decidable_of_iff
    ((∀ j : Fin π.len, j < i → π.perm j < π.perm i) ∧
      (∀ j : Fin π.len, i < j → π.perm i < π.perm j))
    (isStrongFixedPoint_iff π i).symm

/-- The one-line `ℕ`-word representation `i ↦ (π.perm i).val` of a `FinPerm`. -/
def finPermWord (π : FinPerm) : List ℕ := (List.finRange π.len).map fun i ↦ (π.perm i).val

@[simp] theorem length_finPermWord (π : FinPerm) : (finPermWord π).length = π.len := by
  simp [finPermWord]

@[simp] theorem getElem_finPermWord (π : FinPerm) {i : ℕ} (hi : i < (finPermWord π).length) :
    (finPermWord π)[i] = (π.perm ⟨i, by simpa using hi⟩).val := by simp [finPermWord]

theorem nodup_finPermWord (π : FinPerm) : (finPermWord π).Nodup :=
  (List.nodup_finRange π.len).map fun _ _ hij ↦ π.perm.injective (Fin.ext hij)

theorem mem_finPermWord_lt {π : FinPerm} {x : ℕ} (hx : x ∈ finPermWord π) : x < π.len := by
  simp only [finPermWord, List.mem_map, List.mem_finRange, true_and] at hx
  rcases hx with ⟨i, rfl⟩; exact (π.perm i).isLt

theorem mem_finPermWord_iff {π : FinPerm} {x : ℕ} : x ∈ finPermWord π ↔ x < π.len := by
  refine ⟨mem_finPermWord_lt, fun hx ↦ ?_⟩
  simp only [finPermWord, List.mem_map, List.mem_finRange, true_and]
  exact ⟨π.perm.symm ⟨x, hx⟩, by simp⟩

theorem isStrongFixedPointInWord_finPermWord_iff (π : FinPerm) (i : Fin π.len) :
    IsStrongFixedPointInWord (finPermWord π) (i.cast (length_finPermWord π).symm) ↔
      IsStrongFixedPoint π i := by
  simp only [isStrongFixedPointInWord_def, isStrongFixedPoint_iff]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h1 := hl (j.cast (length_finPermWord π).symm) hj
      simp only [getElem_finPermWord, Fin.val_cast, Fin.eta] at h1; exact Fin.lt_def.mpr h1
    · have h1 := hr (j.cast (length_finPermWord π).symm) hj
      simp only [getElem_finPermWord, Fin.val_cast, Fin.eta] at h1; exact Fin.lt_def.mpr h1
  · rintro ⟨hl, hr⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h1 := hl (j.cast (length_finPermWord π)) hj
      simp only [getElem_finPermWord]; exact Fin.lt_def.mp h1
    · have h1 := hr (j.cast (length_finPermWord π)) hj
      simp only [getElem_finPermWord]; exact Fin.lt_def.mp h1

/-- Find the rightmost strong fixed point index in `w`, if one exists. -/
def rightmostSfp? (w : List ℕ) : Option (Fin w.length) :=
  ((List.finRange w.length).filter fun i ↦ decide (IsStrongFixedPointInWord w i)).getLast?

private lemma rightmostSfp_some_spec {w : List ℕ} {idx : Fin w.length}
    (h : rightmostSfp? w = some idx) :
    IsStrongFixedPointInWord w idx ∧
      ∀ j : Fin w.length, idx < j → ¬ IsStrongFixedPointInWord w j := by
  dsimp only [rightmostSfp?] at h
  rcases List.getLast?_eq_some_iff.mp h with ⟨ys, hys⟩
  have hmem : idx ∈ (List.finRange w.length).filter
      fun i ↦ decide (IsStrongFixedPointInWord w i) := by rw [hys]; simp
  refine ⟨of_decide_eq_true (List.mem_filter.mp hmem).2, fun j hj hjsfp ↦ ?_⟩
  have hjmem : j ∈ ys ++ [idx] := by
    rw [← hys]; exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjsfp⟩
  have hpw : (ys ++ [idx]).Pairwise (· < ·) := by
    rw [← hys]; exact (List.pairwise_lt_finRange w.length).filter _
  rw [List.pairwise_append] at hpw
  rcases List.mem_append.mp hjmem with hjys | hjlast
  · exact not_lt_of_gt hj (hpw.2.2 j hjys idx (List.mem_singleton_self idx))
  · exact hj.ne (List.mem_singleton.mp hjlast).symm

private lemma rightmostSfp_none_spec {w : List ℕ} (h : rightmostSfp? w = none) :
    ∀ i : Fin w.length, ¬ IsStrongFixedPointInWord w i := by
  dsimp only [rightmostSfp?] at h; have hnil := List.getLast?_eq_none_iff.mp h
  intro i hi
  have hm : i ∈ (List.finRange w.length).filter
      fun i ↦ decide (IsStrongFixedPointInWord w i) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
  rw [hnil] at hm; simp at hm

/-- `rightmostSfp? w = some idx` if and only if `idx` is a strong fixed point in `w` and no
strictly larger index is a strong fixed point. -/
theorem rightmostSfp?_eq_some_iff {w : List ℕ} {idx : Fin w.length} :
    rightmostSfp? w = some idx ↔
      IsStrongFixedPointInWord w idx ∧
        ∀ j : Fin w.length, idx < j → ¬ IsStrongFixedPointInWord w j := by
  refine ⟨rightmostSfp_some_spec, fun ⟨hsfp, hmax⟩ ↦ ?_⟩
  let L := (List.finRange w.length).filter fun i ↦ decide (IsStrongFixedPointInWord w i)
  have hmem : idx ∈ L := List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true hsfp⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  rcases List.getLast?_eq_some_iff.mpr ⟨L.dropLast, (List.dropLast_append_getLast hne).symm⟩
    with hlast
  have hm := rightmostSfp_some_spec hlast
  have hle₁ : idx ≤ L.getLast hne := by
    by_contra hlt; exact hm.2 idx (not_le.mp hlt) hsfp
  have hle₂ : L.getLast hne ≤ idx := by
    by_contra hlt; exact hmax (L.getLast hne) (not_le.mp hlt) hm.1
  exact hlast.trans (congrArg some (le_antisymm hle₂ hle₁))

/-- `rightmostSfp? w = none` if and only if `w` contains no strong fixed point. -/
theorem rightmostSfp?_eq_none_iff {w : List ℕ} :
    rightmostSfp? w = none ↔ ∀ i : Fin w.length, ¬ IsStrongFixedPointInWord w i := by
  refine ⟨rightmostSfp_none_spec, fun hno ↦ ?_⟩
  dsimp only [rightmostSfp?]; rw [List.getLast?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  intro i hi; simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hi
  exact hno i hi

/-- Claesson's single-pass quicksort operator on words `List ℕ` (`\cite{AC}`, `bisc_subm.tex`
lines 650–658). -/
def quickPass : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let w := x :: xs
    match rightmostSfp? w with
    | some idx =>
      have : (w.take idx.val).length < w.length := by
        rw [List.length_take]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) idx.isLt
      have : (w.drop (idx.val + 1)).length < w.length := by
        rw [List.length_drop]; have := idx.isLt; omega
      quickPass (w.take idx.val) ++ [w[idx.val]] ++ quickPass (w.drop (idx.val + 1))
    | none => xs.filter (· < x) ++ [x] ++ xs.filter (fun y ↦ ¬ y < x)
termination_by w => w.length

/-- `quickPass` fixes the empty word `[]`. -/
@[simp] theorem quickPass_nil : quickPass [] = [] := by rw [quickPass]

/-- Unfolding equation for `quickPass` at a nonempty word with a rightmost strong fixed point. -/
theorem quickPass_cons_some (x : ℕ) (xs : List ℕ) {idx : Fin (x :: xs).length}
    (h : rightmostSfp? (x :: xs) = some idx) :
    quickPass (x :: xs) = quickPass ((x :: xs).take idx.val) ++ [(x :: xs)[idx.val]] ++
        quickPass ((x :: xs).drop (idx.val + 1)) := by
  conv_lhs => rw [quickPass]
  dsimp only; rw [h]

/-- Unfolding equation for `quickPass` at a nonempty word with no strong fixed points. -/
theorem quickPass_cons_none (x : ℕ) (xs : List ℕ) (h : rightmostSfp? (x :: xs) = none) :
    quickPass (x :: xs) = xs.filter (· < x) ++ [x] ++ xs.filter (fun y ↦ ¬ y < x) := by
  conv_lhs => rw [quickPass]
  dsimp only; rw [h]

/-- A permutation `π : FinPerm` is `1`-quicksortable when one pass of `quickPass` produces a
strictly increasing list (`bisc_subm.tex`, lines 658–659). -/
def IsOneQuicksortable (π : FinPerm) : Prop := (quickPass (finPermWord π)).Pairwise (· < ·)

theorem isOneQuicksortable_def (π : FinPerm) :
    IsOneQuicksortable π ↔ (quickPass (finPermWord π)).Pairwise (· < ·) := Iff.rfl

private def isSfpIdxFast (w : List ℕ) (idx : ℕ) : Bool :=
  match w[idx]? with
  | none => false
  | some v =>
    (List.range idx).all (fun j ↦ match w[j]? with | some x => natLtBool x v | none => false) &&
    (List.range (w.length - (idx + 1))).all fun d ↦
      match w[idx + 1 + d]? with | some x => natLtBool v x | none => false

private lemma isSfpIdxFast_eq_true_iff (w : List ℕ) (idx : ℕ) :
    isSfpIdxFast w idx = true ↔
      ∃ h : idx < w.length, IsStrongFixedPointInWord w ⟨idx, h⟩ := by
  dsimp only [isSfpIdxFast]; by_cases hlt : idx < w.length
  · rw [List.getElem?_eq_getElem hlt]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, isStrongFixedPointInWord_def]
    refine ⟨fun ⟨hl, hr⟩ ↦ ⟨hlt, fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
        fun ⟨_, hl, hr⟩ ↦ ⟨fun j hj ↦ ?_, fun d hd ↦ ?_⟩⟩
    · have h1 := hl j.val (Fin.lt_def.mp hj)
      rwa [List.getElem?_eq_getElem j.isLt, natLtBool_eq_true_iff] at h1
    · have hd : j.val - (idx + 1) < w.length - (idx + 1) := by
        have := j.isLt; change idx < j.val at hj; omega
      have h1 := hr (j.val - (idx + 1)) hd
      have heq : idx + 1 + (j.val - (idx + 1)) = j.val := by change idx < j.val at hj; omega
      rwa [heq, List.getElem?_eq_getElem j.isLt, natLtBool_eq_true_iff] at h1
    · rw [List.getElem?_eq_getElem (hj.trans hlt), natLtBool_eq_true_iff]
      exact hl ⟨j, hj.trans hlt⟩ hj
    · have hjd : idx + 1 + d < w.length := by omega
      rw [List.getElem?_eq_getElem hjd, natLtBool_eq_true_iff]
      exact hr ⟨idx + 1 + d, hjd⟩ (by change idx < idx + 1 + d; omega)
  · rw [List.getElem?_eq_none (not_lt.mp hlt)]; simp [hlt]

private def rightmostSfpIdxFast (w : List ℕ) : Option ℕ :=
  ((List.range w.length).filter (isSfpIdxFast w)).getLast?

private lemma rightmostSfpIdxFast_eq_map (w : List ℕ) :
    rightmostSfpIdxFast w = (rightmostSfp? w).map Fin.val := by
  dsimp only [rightmostSfpIdxFast, rightmostSfp?]
  have hmap : (List.range w.length).filter (isSfpIdxFast w) =
      ((List.finRange w.length).filter fun i ↦ decide (IsStrongFixedPointInWord w i)).map
        Fin.val := by
    have hr : List.range w.length = (List.finRange w.length).map Fin.val :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rw [hr, List.filter_map]; congr 1; apply List.filter_congr; intro i _
    rw [Bool.eq_iff_iff, Function.comp_apply, decide_eq_true_eq, isSfpIdxFast_eq_true_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨i.isLt, h⟩⟩
  rw [hmap, List.getLast?_map]

private def quickPassFast : ℕ → List ℕ → List ℕ
  | 0, w => w
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    let w := x :: xs
    match rightmostSfpIdxFast w with
    | some idx =>
      quickPassFast fuel (w.take idx) ++ (match w[idx]? with | some v => [v] | none => []) ++
        quickPassFast fuel (w.drop (idx + 1))
    | none => xs.filter (natLtBool · x) ++ [x] ++ xs.filter (fun y ↦ !natLtBool y x)

private lemma quickPassFast_eq_quickPass :
    ∀ (fuel : ℕ) (w : List ℕ), w.length ≤ fuel → quickPassFast fuel w = quickPass w
  | 0, [], _ => by simp [quickPassFast]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [quickPassFast]
  | fuel + 1, x :: xs, hlen => by
    dsimp only [quickPassFast]; rw [rightmostSfpIdxFast_eq_map]
    rcases hs : rightmostSfp? (x :: xs) with _ | idx
    · rw [quickPass_cons_none x xs hs]
      change xs.filter (natLtBool · x) ++ [x] ++ xs.filter (fun y ↦ !natLtBool y x) = _
      have h1 : xs.filter (natLtBool · x) = xs.filter (· < x) :=
        List.filter_congr fun y _ ↦ by
          rw [Bool.eq_iff_iff, natLtBool_eq_true_iff, decide_eq_true_eq]
      have h2 : xs.filter (fun y ↦ !natLtBool y x) = xs.filter (fun y ↦ ¬ y < x) :=
        List.filter_congr fun y _ ↦ by
          rw [Bool.eq_iff_iff, Bool.not_eq_true', natLtBool_eq_false_iff, decide_eq_true_eq]
      rw [h1, h2]
    · rw [quickPass_cons_some x xs hs]
      change quickPassFast fuel ((x :: xs).take idx.val) ++
        (match (x :: xs)[idx.val]? with | some v => [v] | none => []) ++
        quickPassFast fuel ((x :: xs).drop (idx.val + 1)) = _
      have htake : ((x :: xs).take idx.val).length ≤ fuel := by
        rw [List.length_take]; have := idx.isLt; simp at *; omega
      have hdrop : ((x :: xs).drop (idx.val + 1)).length ≤ fuel := by
        rw [List.length_drop]; have := idx.isLt; simp at *; omega
      rw [quickPassFast_eq_quickPass fuel _ htake,
        quickPassFast_eq_quickPass fuel _ hdrop, List.getElem?_eq_getElem idx.isLt]

private def isStrictIncBool : List ℕ → Bool
  | [] | [_] => true
  | x :: y :: rest => natLtBool x y && isStrictIncBool (y :: rest)

private lemma isStrictIncBool_eq_true_iff (l : List ℕ) :
    isStrictIncBool l = true ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [isStrictIncBool]
  | cons x xs ih =>
    cases xs with
    | nil => simp [isStrictIncBool]
    | cons y rest =>
      simp only [isStrictIncBool, Bool.and_eq_true, natLtBool_eq_true_iff, ih, List.pairwise_cons,
        List.mem_cons]
      exact ⟨fun ⟨hxy, hpw⟩ ↦ ⟨fun z hz ↦ hz.elim (· ▸ hxy) (hxy.trans ∘ hpw.1 z), hpw⟩,
        fun ⟨hx, hpw⟩ ↦ ⟨hx y (Or.inl rfl), hpw⟩⟩

/-- Fast boolean decision procedure for `IsOneQuicksortable π`. -/
def isOneQuicksortableBool (π : FinPerm) : Bool :=
  isStrictIncBool (quickPassFast π.len (finPermWord π))

theorem isOneQuicksortableBool_eq_true_iff (π : FinPerm) :
    isOneQuicksortableBool π = true ↔ IsOneQuicksortable π := by
  dsimp only [isOneQuicksortableBool]
  rw [quickPassFast_eq_quickPass π.len (finPermWord π) (length_finPermWord π).le,
    isStrictIncBool_eq_true_iff, isOneQuicksortable_def]

instance instDecidablePredIsOneQuicksortable : DecidablePred IsOneQuicksortable := fun π ↦
  decidable_of_iff (isOneQuicksortableBool π = true) (isOneQuicksortableBool_eq_true_iff π)

/-! ### 2. Structural Properties of `quickPass` and Word-Level Basis Characterization -/

private lemma count_filter_partition {α : Type*} [BEq α] (a : α) (xs : List α)
    (p : α → Bool) :
    (xs.filter p).count a + (xs.filter (fun y ↦ !p y)).count a = xs.count a := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases hp : p y = true <;> by_cases hya : y == a
    · simp only [List.filter_cons_of_pos hp, hp, Bool.not_true, List.filter_cons_of_neg,
        Bool.false_eq_true, not_false_eq_true, List.count_cons, hya]; omega
    · simp only [List.filter_cons_of_pos hp, hp, Bool.not_true, List.filter_cons_of_neg,
        Bool.false_eq_true, not_false_eq_true, List.count_cons, hya]; omega
    · have hp' : p y = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons_of_neg hp, hp', Bool.not_false, List.filter_cons_of_pos,
        List.count_cons, hya]; omega
    · have hp' : p y = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons_of_neg hp, hp', Bool.not_false, List.filter_cons_of_pos,
        List.count_cons, hya]; omega

/-- `quickPass w` is a permutation of `w`. -/
theorem quickPass_perm (w : List ℕ) : (quickPass w).Perm w := by
  match w with
  | [] => simp
  | x :: xs =>
    rcases h : rightmostSfp? (x :: xs) with _ | idx
    · rw [quickPass_cons_none x xs h, List.perm_iff_count]; intro a
      have hpart := count_filter_partition a xs (fun y ↦ decide (y < x))
      have hcongr : xs.filter (fun y ↦ !decide (y < x)) = xs.filter (fun y ↦ decide (¬y < x)) :=
        List.filter_congr fun y _ ↦ by by_cases hlt : y < x <;> simp [hlt]
      simp only [List.count_append, List.count_cons, List.count_nil]; rw [← hcongr]; omega
    · rw [quickPass_cons_some x xs h]
      have : ((x :: xs).take idx.val).length < (x :: xs).length := by
        rw [List.length_take]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) idx.isLt
      have : ((x :: xs).drop (idx.val + 1)).length < (x :: xs).length := by
        rw [List.length_drop]; have := idx.isLt; omega
      have hsplit : (x :: xs).take idx.val ++ [(x :: xs)[idx.val]] ++
          (x :: xs).drop (idx.val + 1) = x :: xs := by simp
      exact (((quickPass_perm _).append_right _).append (quickPass_perm _)).trans (by rw [hsplit])
termination_by w.length

/-- Membership in `quickPass w` coincides with membership in `w`. -/
theorem mem_quickPass_iff {w : List ℕ} {a : ℕ} : a ∈ quickPass w ↔ a ∈ w :=
  (quickPass_perm w).mem_iff

/-- Strict increasingness of a pivoted concatenation `α ++ [p] ++ β` when `α < p < β`. -/
theorem pairwise_split_iff {α : List ℕ} {p : ℕ} {β : List ℕ}
    (hα : ∀ x ∈ α, x < p) (hβ : ∀ y ∈ β, p < y) :
    (α ++ [p] ++ β).Pairwise (· < ·) ↔ α.Pairwise (· < ·) ∧ β.Pairwise (· < ·) := by
  rw [List.append_assoc, List.pairwise_append]
  change (α.Pairwise (· < ·) ∧ (p :: β).Pairwise (· < ·) ∧ ∀ a ∈ α, ∀ b ∈ p :: β, a < b) ↔ _
  rw [List.pairwise_cons]
  refine ⟨fun ⟨h1, ⟨_, h2⟩, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
      ⟨h1, ⟨fun y hy ↦ hβ y hy, h2⟩, fun x hx y hy ↦ ?_⟩⟩
  rcases List.mem_cons.mp hy with rfl | hyβ
  · exact hα x hx
  · exact (hα x hx).trans (hβ y hyβ)

/-- Word-level pattern predicate for `321`. -/
def WordContains321 (w : List ℕ) : Prop :=
  ∃ i j k : Fin w.length, i < j ∧ j < k ∧ w[k.val] < w[j.val] ∧ w[j.val] < w[i.val]

/-- Word-level pattern predicate for `2413`. -/
def WordContains2413 (w : List ℕ) : Prop :=
  ∃ a b c d : Fin w.length, a < b ∧ b < c ∧ c < d ∧
    w[c.val] < w[a.val] ∧ w[a.val] < w[d.val] ∧ w[d.val] < w[b.val]

/-- Word-level pattern predicate for `(2143, {(2, 2)})`. -/
def WordContains2143Mesh22 (w : List ℕ) : Prop :=
  ∃ a b c d : Fin w.length, a < b ∧ b < c ∧ c < d ∧
    w[b.val] < w[a.val] ∧ w[a.val] < w[d.val] ∧ w[d.val] < w[c.val] ∧
    ∀ z : Fin w.length, b < z → z < c → ¬ (w[a.val] < w[z.val] ∧ w[z.val] < w[d.val])

private lemma filter_pairwise_iff_getElem {xs : List ℕ} (p : ℕ → Bool) :
    (xs.filter p).Pairwise (· < ·) ↔
      ∀ (i j : Fin xs.length), i < j → p xs[i.val] = true → p xs[j.val] = true →
        xs[i.val] < xs[j.val] := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : p y = true
    · rw [List.filter_cons_of_pos hy, List.pairwise_cons, ih]
      refine ⟨fun ⟨hh, ht⟩ i j hij hi hj ↦ ?_, fun h ↦ ⟨fun z hz ↦ ?_, fun i j hij hi hj ↦
          h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi hj⟩⟩
      · cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' => exact hh ys[j'.val] (List.mem_filter.mpr ⟨List.getElem_mem _, hj⟩)
        | succ i' => cases j using Fin.cases with
          | zero => exact absurd hij (not_lt_of_gt (Fin.succ_pos _))
          | succ j' => exact ht i' j' (Fin.succ_lt_succ_iff.mp hij) hi hj
      · rcases List.mem_filter.mp hz with ⟨hzys, hzp⟩
        rcases List.mem_iff_getElem.mp hzys with ⟨j, hj, rfl⟩
        exact h 0 (Fin.succ ⟨j, hj⟩) (Fin.succ_pos _) hy hzp
    · rw [List.filter_cons_of_neg hy, ih]
      refine ⟨fun h i j hij hi hj ↦ ?_, fun h i j hij hi hj ↦
          h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi hj⟩
      cases i using Fin.cases with
      | zero => exact absurd hi hy
      | succ i' => cases j using Fin.cases with
        | zero => exact absurd hij (not_lt_of_gt (Fin.succ_pos _))
        | succ j' => exact h i' j' (Fin.succ_lt_succ_iff.mp hij) hi hj

private lemma split_take_drop_api (w : List ℕ) (idx : Fin w.length) :
    (w.take idx.val).length = idx.val ∧
      (w.drop (idx.val + 1)).length = w.length - (idx.val + 1) ∧
      (∀ {i : ℕ} (hi : i < (w.take idx.val).length),
        (w.take idx.val)[i] = w[i]'(by rw [List.length_take] at hi; omega)) ∧
      (∀ {i : ℕ} (hi : i < (w.drop (idx.val + 1)).length),
        (w.drop (idx.val + 1))[i] = w[idx.val + 1 + i]'(by rw [List.length_drop] at hi; omega)) :=
  ⟨List.length_take_of_le idx.isLt.le, List.length_drop, fun _ ↦ List.getElem_take,
    fun _ ↦ List.getElem_drop⟩

private lemma wordContains321_split_iff {w : List ℕ} {idx : Fin w.length}
    (hsfp : IsStrongFixedPointInWord w idx) :
    WordContains321 w ↔
      WordContains321 (w.take idx.val) ∨ WordContains321 (w.drop (idx.val + 1)) := by
  obtain ⟨htl, hdl, ht, hd⟩ := split_take_drop_api w idx
  constructor
  · rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
    rcases lt_trichotomy k idx with hklt | rfl | hkgt
    · have := hklt; have := hij; have := hjk
      exact Or.inl ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ⟨k.val, by omega⟩, hij, hjk,
        by simpa only [ht] using hkj, by simpa only [ht] using hji⟩
    · exact absurd (hkj.trans hji) (not_lt_of_gt (hsfp.1 i (hij.trans hjk)))
    · rcases lt_trichotomy idx i with hilt | rfl | higt
      · have : idx.val < i.val := hilt; have : i.val < j.val := hij; have : j.val < k.val := hjk
        have := k.isLt
        refine Or.inr ⟨⟨i.val - (idx.val + 1), by omega⟩, ⟨j.val - (idx.val + 1), by omega⟩,
          ⟨k.val - (idx.val + 1), by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
          Fin.lt_def.mpr (by dsimp; omega), ?_, ?_⟩ <;>
          simp only [hd, show idx.val + 1 + (i.val - (idx.val + 1)) = i.val by omega,
            show idx.val + 1 + (j.val - (idx.val + 1)) = j.val by omega,
            show idx.val + 1 + (k.val - (idx.val + 1)) = k.val by omega] <;>
          [exact hkj; exact hji]
      · exact absurd (hkj.trans hji) (not_lt_of_gt (hsfp.2 k (hij.trans hjk)))
      · exact absurd (hkj.trans hji) (not_lt_of_gt ((hsfp.1 i higt).trans (hsfp.2 k hkgt)))
  · rintro (⟨i, j, k, hij, hjk, hkj, hji⟩ | ⟨i, j, k, hij, hjk, hkj, hji⟩)
    · have := i.isLt; have := j.isLt; have := k.isLt; have := idx.isLt
      exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ⟨k.val, by omega⟩, hij, hjk,
        by simpa only [ht] using hkj, by simpa only [ht] using hji⟩
    · have := i.isLt; have := j.isLt; have := k.isLt
      exact ⟨⟨idx.val + 1 + i.val, by omega⟩, ⟨idx.val + 1 + j.val, by omega⟩,
        ⟨idx.val + 1 + k.val, by omega⟩, Fin.lt_def.mpr (Nat.add_lt_add_left hij _),
        Fin.lt_def.mpr (Nat.add_lt_add_left hjk _),
        by simpa only [hd] using hkj, by simpa only [hd] using hji⟩

private lemma wordContains2413_split_iff {w : List ℕ} {idx : Fin w.length}
    (hsfp : IsStrongFixedPointInWord w idx) :
    WordContains2413 w ↔
      WordContains2413 (w.take idx.val) ∨ WordContains2413 (w.drop (idx.val + 1)) := by
  obtain ⟨htl, hdl, ht, hd⟩ := split_take_drop_api w idx
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hca, had, hdb⟩
    rcases lt_trichotomy d idx with hdlt | rfl | hdgt
    · have := hdlt; have := hab; have := hbc; have := hcd
      exact Or.inl ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, ⟨d.val, by omega⟩,
        hab, hbc, hcd, by simpa only [ht] using hca, by simpa only [ht] using had,
        by simpa only [ht] using hdb⟩
    · exact absurd hdb (not_lt_of_gt (hsfp.1 b (hbc.trans hcd)))
    · rcases lt_trichotomy idx a with halt | rfl | hagt
      · have : idx.val < a.val := halt; have : a.val < b.val := hab
        have : b.val < c.val := hbc; have : c.val < d.val := hcd; have := d.isLt
        refine Or.inr ⟨⟨a.val - (idx.val + 1), by omega⟩, ⟨b.val - (idx.val + 1), by omega⟩,
          ⟨c.val - (idx.val + 1), by omega⟩, ⟨d.val - (idx.val + 1), by omega⟩,
          Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega),
          Fin.lt_def.mpr (by dsimp; omega), ?_, ?_, ?_⟩ <;>
          simp only [hd, show idx.val + 1 + (a.val - (idx.val + 1)) = a.val by omega,
            show idx.val + 1 + (b.val - (idx.val + 1)) = b.val by omega,
            show idx.val + 1 + (c.val - (idx.val + 1)) = c.val by omega,
            show idx.val + 1 + (d.val - (idx.val + 1)) = d.val by omega] <;>
          [exact hca; exact had; exact hdb]
      · exact absurd hca (not_lt_of_gt (hsfp.2 c (hab.trans hbc)))
      · rcases lt_trichotomy c idx with hclt | rfl | hcgt
        · exact absurd hdb (not_lt_of_gt ((hsfp.1 b (hbc.trans hclt)).trans (hsfp.2 d hdgt)))
        · exact absurd hca (not_lt_of_gt (hsfp.1 a (hab.trans hbc)))
        · exact absurd hca (not_lt_of_gt ((hsfp.1 a hagt).trans (hsfp.2 c hcgt)))
  · rintro (⟨a, b, c, d, hab, hbc, hcd, hca, had, hdb⟩ |
        ⟨a, b, c, d, hab, hbc, hcd, hca, had, hdb⟩)
    · have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := idx.isLt
      exact ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, ⟨d.val, by omega⟩,
        hab, hbc, hcd, by simpa only [ht] using hca, by simpa only [ht] using had,
        by simpa only [ht] using hdb⟩
    · have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
      exact ⟨⟨idx.val + 1 + a.val, by omega⟩, ⟨idx.val + 1 + b.val, by omega⟩,
        ⟨idx.val + 1 + c.val, by omega⟩, ⟨idx.val + 1 + d.val, by omega⟩,
        Fin.lt_def.mpr (Nat.add_lt_add_left hab _), Fin.lt_def.mpr (Nat.add_lt_add_left hbc _),
        Fin.lt_def.mpr (Nat.add_lt_add_left hcd _),
        by simpa only [hd] using hca, by simpa only [hd] using had, by simpa only [hd] using hdb⟩

private lemma wordContains2143Mesh22_split_iff {w : List ℕ} {idx : Fin w.length}
    (hsfp : IsStrongFixedPointInWord w idx) :
    WordContains2143Mesh22 w ↔
      WordContains2143Mesh22 (w.take idx.val) ∨ WordContains2143Mesh22 (w.drop (idx.val + 1)) := by
  obtain ⟨htl, hdl, ht, hd⟩ := split_take_drop_api w idx
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hba, had, hdc, hbox⟩
    rcases lt_trichotomy d idx with hdlt | rfl | hdgt
    · have := hdlt; have := hab; have := hbc; have := hcd
      refine Or.inl ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, ⟨d.val, by omega⟩,
        hab, hbc, hcd, by simpa only [ht] using hba, by simpa only [ht] using had,
        by simpa only [ht] using hdc, fun z hbz hzc ⟨haz, hzd⟩ ↦ ?_⟩
      have := z.isLt; have := idx.isLt
      exact hbox ⟨z.val, by omega⟩ hbz hzc
        ⟨by simpa only [ht] using haz, by simpa only [ht] using hzd⟩
    · exact absurd hdc (not_lt_of_gt (hsfp.1 c hcd))
    · rcases lt_trichotomy idx a with halt | rfl | hagt
      · have : idx.val < a.val := halt; have : a.val < b.val := hab
        have : b.val < c.val := hbc; have : c.val < d.val := hcd; have := d.isLt
        refine Or.inr ⟨⟨a.val - (idx.val + 1), by omega⟩, ⟨b.val - (idx.val + 1), by omega⟩,
          ⟨c.val - (idx.val + 1), by omega⟩, ⟨d.val - (idx.val + 1), by omega⟩,
          Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega),
          Fin.lt_def.mpr (by dsimp; omega), ?_, ?_, ?_, fun z hbz hzc ⟨haz, hzd⟩ ↦ ?_⟩
        · simp only [hd, show idx.val + 1 + (b.val - (idx.val + 1)) = b.val by omega,
            show idx.val + 1 + (a.val - (idx.val + 1)) = a.val by omega]; exact hba
        · simp only [hd, show idx.val + 1 + (a.val - (idx.val + 1)) = a.val by omega,
            show idx.val + 1 + (d.val - (idx.val + 1)) = d.val by omega]; exact had
        · simp only [hd, show idx.val + 1 + (d.val - (idx.val + 1)) = d.val by omega,
            show idx.val + 1 + (c.val - (idx.val + 1)) = c.val by omega]; exact hdc
        · have := z.isLt
          have hbz' : b < ⟨idx.val + 1 + z.val, by omega⟩ := Fin.lt_def.mpr (by
            have : b.val - (idx.val + 1) < z.val := hbz; dsimp; omega)
          have hzc' : ⟨idx.val + 1 + z.val, by omega⟩ < c := Fin.lt_def.mpr (by
            have : z.val < c.val - (idx.val + 1) := hzc; dsimp; omega)
          simp only [hd, show idx.val + 1 + (a.val - (idx.val + 1)) = a.val by omega,
            show idx.val + 1 + (d.val - (idx.val + 1)) = d.val by omega] at haz hzd
          exact hbox ⟨idx.val + 1 + z.val, by omega⟩ hbz' hzc' ⟨haz, hzd⟩
      · exact absurd hba (not_lt_of_gt (hsfp.2 b hab))
      · rcases lt_trichotomy b idx with hblt | rfl | hbgt
        · rcases lt_trichotomy idx c with hclt | rfl | hcgt
          · exact absurd ⟨hsfp.1 a hagt, hsfp.2 d hdgt⟩ (hbox idx hblt hclt)
          · exact absurd hdc (not_lt_of_gt (hsfp.2 d hcd))
          · exact absurd hdc (not_lt_of_gt ((hsfp.1 c hcgt).trans (hsfp.2 d hdgt)))
        · exact absurd hba (not_lt_of_gt (hsfp.1 a hab))
        · exact absurd hba (not_lt_of_gt ((hsfp.1 a hagt).trans (hsfp.2 b hbgt)))
  · rintro (⟨a, b, c, d, hab, hbc, hcd, hba, had, hdc, hbox⟩ |
        ⟨a, b, c, d, hab, hbc, hcd, hba, had, hdc, hbox⟩)
    · have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := idx.isLt
      refine ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, ⟨d.val, by omega⟩,
        hab, hbc, hcd, by simpa only [ht] using hba, by simpa only [ht] using had,
        by simpa only [ht] using hdc, fun z hbz hzc ⟨haz, hzd⟩ ↦ ?_⟩
      have : z.val < c.val := hzc
      exact hbox ⟨z.val, by omega⟩ hbz hzc
        ⟨by simpa only [ht] using haz, by simpa only [ht] using hzd⟩
    · have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
      refine ⟨⟨idx.val + 1 + a.val, by omega⟩, ⟨idx.val + 1 + b.val, by omega⟩,
        ⟨idx.val + 1 + c.val, by omega⟩, ⟨idx.val + 1 + d.val, by omega⟩,
        Fin.lt_def.mpr (Nat.add_lt_add_left hab _), Fin.lt_def.mpr (Nat.add_lt_add_left hbc _),
        Fin.lt_def.mpr (Nat.add_lt_add_left hcd _),
        by simpa only [hd] using hba, by simpa only [hd] using had, by simpa only [hd] using hdc,
        fun z hbz hzc ⟨haz, hzd⟩ ↦ ?_⟩
      have : idx.val + 1 + b.val < z.val := hbz; have : z.val < idx.val + 1 + c.val := hzc
      have := z.isLt
      exact hbox ⟨z.val - (idx.val + 1), by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
        ⟨by simpa only [hd, show idx.val + 1 + (z.val - (idx.val + 1)) = z.val by omega] using haz,
         by simpa only [hd, show idx.val + 1 + (z.val - (idx.val + 1)) = z.val by omega] using hzd⟩

private lemma noSfp_avoids_to_sorted (x : ℕ) (xs : List ℕ) (hnd : (x :: xs).Nodup)
    (hnosfp : ∀ i : Fin (x :: xs).length, ¬ IsStrongFixedPointInWord (x :: xs) i)
    (hav321 : ¬ WordContains321 (x :: xs)) (hav2413 : ¬ WordContains2413 (x :: xs))
    (hav2143 : ¬ WordContains2143Mesh22 (x :: xs)) :
    (∀ j k : Fin (x :: xs).length, 0 < j.val → j < k →
      (x :: xs)[j.val] < x → (x :: xs)[k.val] < x → (x :: xs)[j.val] < (x :: xs)[k.val]) ∧
    (∀ j k : Fin (x :: xs).length, 0 < j.val → j < k →
      x < (x :: xs)[j.val] → x < (x :: xs)[k.val] → (x :: xs)[j.val] < (x :: xs)[k.val]) := by
  let w := x :: xs
  have hne : ∀ {i j : Fin w.length}, i ≠ j → w[i.val] ≠ w[j.val] := fun hij hEq ↦
    hij (Fin.ext (hnd.getElem_inj_iff.mp hEq))
  have hne0 : ∀ {j : Fin w.length}, 0 < j.val → w[j.val] ≠ x := fun {j} hj0 ↦
    hne (i := j) (j := ⟨0, Nat.succ_pos _⟩) (Fin.ne_of_gt hj0)
  refine ⟨fun j k hj hjk hjx _ ↦ ?_, fun c₀ d₀ hc₀ hcd₀ hcx hdx ↦ ?_⟩
  · rcases lt_trichotomy w[j.val] w[k.val] with hlt | hEq | hgt
    · exact hlt
    · exact absurd (Fin.ext (hnd.getElem_inj_iff.mp hEq)) hjk.ne
    · exact absurd ⟨⟨0, Nat.succ_pos _⟩, j, k, hj, hjk, hgt, hjx⟩ hav321
  · rcases lt_trichotomy w[c₀.val] w[d₀.val] with hlt | hEq | hdc₀
    · exact hlt
    · exact absurd (Fin.ext (hnd.getElem_inj_iff.mp hEq)) hcd₀.ne
    · exfalso
      let ltFin := (Finset.univ : Finset (Fin w.length)).filter fun i ↦ 0 < i.val ∧ w[i.val] < x
      have hlt_ne : ltFin.Nonempty := by
        by_contra hnone; apply hnosfp ⟨0, Nat.succ_pos _⟩
        refine ⟨fun j hj ↦ absurd hj (by change ¬ j.val < 0; omega), fun j hj ↦ ?_⟩
        have hm : j ∉ ltFin := fun hm ↦ hnone ⟨j, hm⟩
        simp only [ltFin, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hm
        exact lt_of_le_of_ne (hm hj) (hne0 hj).symm
      obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image ltFin (fun i ↦ i.val) hlt_ne
      rcases Finset.mem_filter.mp hb_mem with ⟨_, hb0, hbx⟩
      have hw_gt_after_b : ∀ j : Fin w.length, b < j → x < w[j.val] := fun j hbj ↦ by
        by_contra hjle
        have hjlt : w[j.val] < x :=
          lt_of_le_of_ne (not_lt.mp hjle) (hne0 (lt_trans hb0 hbj))
        exact not_lt_of_ge (hb_max j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_trans hb0 hbj, hjlt⟩)) hbj
      have hbc₀ : b < c₀ := by
        rcases lt_trichotomy b c₀ with hlt | rfl | hcb
        · exact hlt
        · exact absurd hbx (not_lt_of_gt hcx)
        · rcases lt_trichotomy b d₀ with hbd | rfl | hdb
          · exact absurd ⟨⟨0, Nat.succ_pos _⟩, c₀, b, d₀, hc₀, hcb, hbd, hbx, hdx, hdc₀⟩ hav2413
          · exact absurd hbx (not_lt_of_gt hdx)
          · exact absurd ⟨c₀, d₀, b, hcd₀, hdb, hbx.trans hdx, hdc₀⟩ hav321
      let invC := (Finset.univ : Finset (Fin w.length)).filter
        fun c' ↦ b < c' ∧ ∃ d' : Fin w.length, c' < d' ∧ w[d'.val] < w[c'.val]
      obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image invC (fun i ↦ i.val)
        ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc₀, d₀, hcd₀, hdc₀⟩⟩
      rcases Finset.mem_filter.mp hc_mem with ⟨_, hbc, d, hcd, hdc⟩
      have hmin_prop : ∀ j u : Fin w.length, b < j → j < c → j < u → w[j.val] < w[u.val] := by
        intro j u hbj hjc hju; by_contra hnot
        have huj : w[u.val] < w[j.val] :=
          lt_of_le_of_ne (not_lt.mp hnot) (hne (Fin.ne_of_gt hju))
        exact not_lt_of_ge (hc_min j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbj, u, hju, huj⟩)) hjc
      let leB := (Finset.univ : Finset (Fin w.length)).filter fun i ↦ i ≤ b
      obtain ⟨aStar, haStar_mem, haStar_max⟩ := Finset.exists_max_image leB (fun i ↦ w[i.val])
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      have haStar_le_b : aStar ≤ b := (Finset.mem_filter.mp haStar_mem).2
      have hx_le_aStar : x ≤ w[aStar.val] :=
        haStar_max ⟨0, Nat.succ_pos _⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩)
      have haStar_lt_b : aStar < b :=
        lt_of_le_of_ne haStar_le_b fun hEq ↦ not_lt_of_ge (hEq ▸ hx_le_aStar) hbx
      have hxd : x < w[d.val] := hw_gt_after_b d (hbc.trans hcd)
      have haStar_lt_d : w[aStar.val] < w[d.val] := by
        by_contra hnot
        have hda : w[d.val] < w[aStar.val] := lt_of_le_of_ne (not_lt.mp hnot)
          (hne (Fin.ne_of_gt (haStar_lt_b.trans (hbc.trans hcd))))
        have haStar0 : (⟨0, Nat.succ_pos _⟩ : Fin w.length) < aStar := by
          rcases eq_or_lt_of_le (Nat.zero_le aStar.val) with h0 | h0
          · exfalso; have : w[aStar.val] = x := by simp [w, ← h0]
            exact not_lt_of_gt hxd (this ▸ hda)
          · exact h0
        exact hav2413 ⟨⟨0, Nat.succ_pos _⟩, aStar, b, d, haStar0, haStar_lt_b,
          hbc.trans hcd, hbx, hxd, hda⟩
      apply hav2143
      refine ⟨aStar, b, c, d, haStar_lt_b, hbc, hcd, hbx.trans_le hx_le_aStar,
        haStar_lt_d, hdc, fun z hbz hzc ⟨haz, hzd⟩ ↦ hnosfp z ⟨fun j hjz ↦ ?_, fun u hzu ↦ ?_⟩⟩
      · by_cases hjb : j ≤ b
        · exact lt_of_le_of_lt
            (haStar_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩)) haz
        · exact hmin_prop j z (not_le.mp hjb) (hjz.trans hzc) hjz
      · exact hmin_prop z u hbz hzc hzu

private lemma noSfp_sorted_to_avoids (x : ℕ) (xs : List ℕ) (hnd : (x :: xs).Nodup)
    (hlt : ∀ j k : Fin (x :: xs).length, 0 < j.val → j < k →
      (x :: xs)[j.val] < x → (x :: xs)[k.val] < x → (x :: xs)[j.val] < (x :: xs)[k.val])
    (hgt : ∀ j k : Fin (x :: xs).length, 0 < j.val → j < k →
      x < (x :: xs)[j.val] → x < (x :: xs)[k.val] → (x :: xs)[j.val] < (x :: xs)[k.val]) :
    ¬ WordContains321 (x :: xs) ∧ ¬ WordContains2413 (x :: xs) ∧
      ¬ WordContains2143Mesh22 (x :: xs) := by
  let w := x :: xs
  have hne : ∀ {i : Fin w.length}, 0 < i.val → w[i.val] ≠ x := fun {i} hi0 hEq ↦ by
    have h0 : w[(0 : Fin w.length).val] = x := rfl
    have heq' := (List.Nodup.getElem_inj_iff hnd).mp (hEq.trans h0.symm)
    change i.val = 0 at heq'; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
    have hj0 : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
    have hk0 : 0 < k.val := hj0.trans hjk
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi0
    · have hix : w[i.val] = x := by simp [w, ← hi0]
      rw [hix] at hji; exact not_lt_of_gt hkj (hlt j k hj0 hjk hji (hkj.trans hji))
    · rcases lt_or_gt_of_ne (hne hj0) with hjlt | hjgt
      · exact not_lt_of_gt hkj (hlt j k hj0 hjk hjlt (hkj.trans hjlt))
      · rcases lt_or_gt_of_ne (hne hk0) with hklt | hkgt
        · rcases lt_or_gt_of_ne (hne hi0) with hilt | higt
          · exact not_lt_of_gt (Nat.lt_trans hjgt hji) hilt
          · exact not_lt_of_gt hji (hgt i j hi0 hij higt hjgt)
        · exact not_lt_of_gt hkj (hgt j k hj0 hjk hjgt hkgt)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hca, had, hdb⟩
    have hb0 : 0 < b.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
    rcases eq_or_lt_of_le (Nat.zero_le a.val) with ha0 | ha0
    · have hax : w[a.val] = x := by simp [w, ← ha0]
      rw [hax] at had; exact not_lt_of_gt hdb (hgt b d hb0 (hbc.trans hcd) (had.trans hdb) had)
    · rcases lt_or_gt_of_ne (hne ha0) with halt | hagt
      · exact not_lt_of_gt hca (hlt a c ha0 (hab.trans hbc) halt (hca.trans halt))
      · exact not_lt_of_gt hdb (hgt b d hb0 (hbc.trans hcd) (hagt.trans (had.trans hdb))
          (hagt.trans had))
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hba, had, hdc, _⟩
    have hb0 : 0 < b.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
    have hc0 : 0 < c.val := hb0.trans hbc
    rcases eq_or_lt_of_le (Nat.zero_le a.val) with ha0 | ha0
    · have hax : w[a.val] = x := by simp [w, ← ha0]
      rw [hax] at had; exact not_lt_of_gt hdc (hgt c d hc0 hcd (had.trans hdc) had)
    · rcases lt_or_gt_of_ne (hne ha0) with halt | hagt
      · exact not_lt_of_gt hba (hlt a b ha0 hab halt (hba.trans halt))
      · exact not_lt_of_gt hdc (hgt c d hc0 hcd (hagt.trans (had.trans hdc)) (hagt.trans had))

private lemma getElem_cons_pos {x : ℕ} {xs : List ℕ} {j : Fin (x :: xs).length} (hj : 0 < j.val) :
    (x :: xs)[j.val] = xs[j.val - 1]'(by have := j.isLt; simp at *; omega) := by
  cases j with | mk jv _ => cases jv with | zero => simp at hj | succ k => rfl

private lemma filter_cons_pairwise_iff {x : ℕ} {xs : List ℕ} {p : ℕ → Bool} {Q : ℕ → Prop}
    (hp : ∀ j : Fin xs.length, p xs[j.val] = true ↔ Q (x :: xs)[j.succ.val]) :
    (xs.filter p).Pairwise (· < ·) ↔
      ∀ j k : Fin (x :: xs).length, 0 < j.val → j < k →
        Q (x :: xs)[j.val] → Q (x :: xs)[k.val] → (x :: xs)[j.val] < (x :: xs)[k.val] := by
  rw [filter_pairwise_iff_getElem]
  refine ⟨fun h j k hj hjk hjl hkl ↦ ?_, fun h j k hjk hjl hkl ↦
      h j.succ k.succ (Nat.succ_pos _) (Fin.succ_lt_succ_iff.mpr hjk)
        ((hp j).mp hjl) ((hp k).mp hkl)⟩
  have hj1 : j.val - 1 < xs.length := by have := j.isLt; simp at *; omega
  have hk1 : k.val - 1 < xs.length := by have := k.isLt; simp at *; omega
  have hjp := (hp ⟨j.val - 1, hj1⟩).mpr
    (by convert hjl using 2; simp only [Fin.val_succ]; omega)
  have hkp := (hp ⟨k.val - 1, hk1⟩).mpr
    (by convert hkl using 2; simp only [Fin.val_succ]; omega)
  rw [getElem_cons_pos hj, getElem_cons_pos (hj.trans hjk)]
  exact h ⟨j.val - 1, hj1⟩ ⟨k.val - 1, hk1⟩
    (Fin.lt_def.mpr (by have : j.val < k.val := hjk; dsimp; omega)) hjp hkp

/-- A duplicate-free word `w` is sorted by one pass of `quickPass` if and only if it avoids
`321`, `2413`, and `(2143, {(2, 2)})`. -/
theorem quickPass_sorted_iff_wordAvoids (w : List ℕ) (hnd : w.Nodup) :
    (quickPass w).Pairwise (· < ·) ↔
      ¬ WordContains321 w ∧ ¬ WordContains2413 w ∧ ¬ WordContains2143Mesh22 w := by
  match w with
  | [] => simp [WordContains321, WordContains2413, WordContains2143Mesh22]
  | x :: xs =>
    have htl : ∀ idx : Fin (x :: xs).length, ((x :: xs).take idx.val).length = idx.val :=
      fun idx ↦ List.length_take_of_le idx.isLt.le
    have hdl : ∀ idx : Fin (x :: xs).length,
        ((x :: xs).drop (idx.val + 1)).length = (x :: xs).length - (idx.val + 1) :=
      fun _ ↦ List.length_drop
    rcases hs : rightmostSfp? (x :: xs) with _ | idx
    · rw [quickPass_cons_none x xs hs]
      have hnosfp := rightmostSfp_none_spec hs
      have hlt_x : ∀ y ∈ xs.filter (· < x), y < x := fun _ hy ↦
        of_decide_eq_true (List.mem_filter.mp hy).2
      have hgt_x : ∀ y ∈ xs.filter (fun y ↦ ¬ y < x), x < y := fun y hy ↦ by
        rcases List.mem_filter.mp hy with ⟨hyxs, hny⟩
        exact lt_of_le_of_ne (le_of_not_gt (by simpa using hny))
          (fun hEq ↦ (List.nodup_cons.mp hnd).1 (hEq.symm ▸ hyxs))
      rw [pairwise_split_iff hlt_x hgt_x]
      have hxs_ne : ∀ j : Fin xs.length, xs[j.val] ≠ x := fun j hEq ↦
        (List.nodup_cons.mp hnd).1 (hEq ▸ List.getElem_mem j.isLt)
      rw [filter_cons_pairwise_iff (x := x) (Q := (· < x)) (fun j ↦ by simp),
        filter_cons_pairwise_iff (x := x) (Q := (x < ·)) (fun j ↦ by
          simp only [decide_eq_true_eq]
          exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hxs_ne j).symm, fun h ↦ not_lt.mpr h.le⟩)]
      exact ⟨fun ⟨hlt, hgt⟩ ↦ noSfp_sorted_to_avoids x xs hnd hlt hgt,
        fun ⟨h1, h2, h3⟩ ↦ noSfp_avoids_to_sorted x xs hnd hnosfp h1 h2 h3⟩
    · rw [quickPass_cons_some x xs hs]
      obtain ⟨hsfp, _⟩ := rightmostSfp_some_spec hs
      set α := (x :: xs).take idx.val; set p := (x :: xs)[idx.val]
      set β := (x :: xs).drop (idx.val + 1)
      have : α.length < (x :: xs).length := by rw [htl]; exact idx.isLt
      have : β.length < (x :: xs).length := by rw [hdl]; have := idx.isLt; omega
      have hα_mem : ∀ y ∈ α, y < p := fun y hy ↦ by
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hj' : j < idx.val := by simpa [α, htl] using hj
        simpa [α, List.getElem_take] using hsfp.1 ⟨j, hj'.trans idx.isLt⟩ hj'
      have hβ_mem : ∀ y ∈ β, p < y := fun y hy ↦ by
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hj' : idx.val + 1 + j < (x :: xs).length := by rw [hdl] at hj; omega
        simpa only [β, List.getElem_drop] using
          hsfp.2 ⟨idx.val + 1 + j, hj'⟩ (Fin.lt_def.mpr (by dsimp; omega))
      rw [pairwise_split_iff (fun y hy ↦ hα_mem y (mem_quickPass_iff.mp hy))
          (fun y hy ↦ hβ_mem y (mem_quickPass_iff.mp hy)),
        quickPass_sorted_iff_wordAvoids α (hnd.sublist (List.take_sublist _ _)),
        quickPass_sorted_iff_wordAvoids β (hnd.sublist (List.drop_sublist _ _)),
        wordContains321_split_iff hsfp, wordContains2413_split_iff hsfp,
        wordContains2143Mesh22_split_iff hsfp]
      tauto
termination_by w.length

/-! ### 3. Hannah's Three-Pattern Basis and `BiSC(A_{≤ 5}, 4)` -/

/-- The classical permutation `2413` as a `FinPerm`. -/
@[expose] def quicksortPerm2413 : FinPerm := ofOneLine [2, 4, 1, 3] (by decide) (by decide)
/-- The classical permutation `2143` as a `FinPerm` (prefixed to avoid namespace collision). -/
@[expose] def quicksortPerm2143 : FinPerm := ofOneLine [2, 1, 4, 3] (by decide) (by decide)
/-- The mesh pattern `(2143, {(2, 2)})` (`bisc_subm.tex`, line 664). -/
@[expose] def quicksortMesh2143 : MeshPattern := mkMesh quicksortPerm2143 [(2, 2)]

/-- Hannah's 3-pattern mesh basis `{321, 2413, (2143, {(2, 2)})}` (`bisc_subm.tex`,
lines 661–665). -/
def quicksortBasis : Finset MeshPattern :=
  {classicalMesh perm321, classicalMesh quicksortPerm2413, quicksortMesh2143}

@[simp] theorem len_quicksortPerm2413 : quicksortPerm2413.len = 4 := rfl
@[simp] theorem len_quicksortPerm2143 : quicksortPerm2143.len = 4 := rfl

private def embTripleQ {n : ℕ} {i₀ i₁ i₂ : Fin n} (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂)
    (by rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> assumption)

private def embQuadQ {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n} (h01 : i₀ < i₁) (h12 : i₁ < i₂)
    (h23 : i₂ < i₃) : Fin 4 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃)
    (by rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> assumption)

private lemma subpermAt_eq_of_len_three_iff_q {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : FinPerm) (hp : p.len = 3) (a b c : Fin 3)
    (hs0 : p.perm.symm (Fin.cast hp.symm 0) = Fin.cast hp.symm a)
    (hs1 : p.perm.symm (Fin.cast hp.symm 1) = Fin.cast hp.symm b)
    (hs2 : p.perm.symm (Fin.cast hp.symm 2) = Fin.cast hp.symm c)
    (e : Fin p.len ↪o Fin n) :
    (ofPerm σ).subpermAt e = p ↔
      σ (e (Fin.cast hp.symm a)) < σ (e (Fin.cast hp.symm b)) ∧
        σ (e (Fin.cast hp.symm b)) < σ (e (Fin.cast hp.symm c)) := by
  cases p with | mk l q =>
    dsimp only at hp hs0 hs1 hs2; subst hp; simp only [Fin.cast_refl, id_eq] at hs0 hs1 hs2 ⊢
    have hq_ab : q a < q b := by rw [← hs0, ← hs1, q.apply_symm_apply, q.apply_symm_apply]; decide
    have hq_bc : q b < q c := by rw [← hs1, ← hs2, q.apply_symm_apply, q.apply_symm_apply]; decide
    refine ⟨fun hsub ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ?_⟩
    · have hiso := isOrderIsomorphic_of_subpermAt_eq (π := ofPerm σ) (p := ⟨3, q⟩) e hsub
      exact ⟨(hiso a b).mpr hq_ab, (hiso b c).mpr hq_bc⟩
    · have hsm : StrictMono (fun x : Fin 3 ↦ σ (e (q.symm x))) := by
        rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> simp [hs0, hs1, hs2, hv1, hv2]
      refine (flattenTuple_eq_of_isOrderIsomorphic (π := ⟨3, q⟩)
        (σ.injective.comp e.injective) rfl fun u w ↦ ?_).symm
      have := (hsm.lt_iff_lt (a := q u) (b := q w)).symm
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

private lemma subpermAt_eq_of_len_four_iff_q {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : FinPerm) (hp : p.len = 4) (a b c d : Fin 4)
    (hs0 : p.perm.symm (Fin.cast hp.symm 0) = Fin.cast hp.symm a)
    (hs1 : p.perm.symm (Fin.cast hp.symm 1) = Fin.cast hp.symm b)
    (hs2 : p.perm.symm (Fin.cast hp.symm 2) = Fin.cast hp.symm c)
    (hs3 : p.perm.symm (Fin.cast hp.symm 3) = Fin.cast hp.symm d)
    (e : Fin p.len ↪o Fin n) :
    (ofPerm σ).subpermAt e = p ↔
      σ (e (Fin.cast hp.symm a)) < σ (e (Fin.cast hp.symm b)) ∧
        σ (e (Fin.cast hp.symm b)) < σ (e (Fin.cast hp.symm c)) ∧
        σ (e (Fin.cast hp.symm c)) < σ (e (Fin.cast hp.symm d)) := by
  cases p with | mk l q =>
    dsimp only at hp hs0 hs1 hs2 hs3; subst hp
    simp only [Fin.cast_refl, id_eq] at hs0 hs1 hs2 hs3 ⊢
    have hq_ab : q a < q b := by rw [← hs0, ← hs1, q.apply_symm_apply, q.apply_symm_apply]; decide
    have hq_bc : q b < q c := by rw [← hs1, ← hs2, q.apply_symm_apply, q.apply_symm_apply]; decide
    have hq_cd : q c < q d := by rw [← hs2, ← hs3, q.apply_symm_apply, q.apply_symm_apply]; decide
    refine ⟨fun hsub ↦ ?_, fun ⟨hv1, hv2, hv3⟩ ↦ ?_⟩
    · have hiso := isOrderIsomorphic_of_subpermAt_eq (π := ofPerm σ) (p := ⟨4, q⟩) e hsub
      exact ⟨(hiso a b).mpr hq_ab, (hiso b c).mpr hq_bc, (hiso c d).mpr hq_cd⟩
    · have hsm : StrictMono (fun x : Fin 4 ↦ σ (e (q.symm x))) := by
        rw [Fin.strictMono_iff_lt_succ]; intro r
        fin_cases r <;> simp [hs0, hs1, hs2, hs3, hv1, hv2, hv3]
      refine (flattenTuple_eq_of_isOrderIsomorphic (π := ⟨4, q⟩)
        (σ.injective.comp e.injective) rfl fun u w ↦ ?_).symm
      have := (hsm.lt_iff_lt (a := q u) (b := q w)).symm
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

private lemma card_fin4_filter_q (P : Fin 4 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
        (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide, Finset.filter_insert,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]; split_ifs <;> simp

private lemma fin_sum4_eq_two_iff_q {n : ℕ} {a b c d x : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hxc : c ≠ x) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) +
      (if c < x then 1 else 0) + (if d < x then 1 else 0) = 2 ↔ b < x ∧ x < c := by
  have : a.val < b.val := hab; have : b.val < c.val := hbc
  have : c.val < d.val := hcd; have : c.val ≠ x.val := Fin.val_ne_of_ne hxc
  simp only [Fin.lt_def]; split_ifs <;> exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ by omega⟩

private abbrev wordCast {π : FinPerm} (i : Fin (finPermWord π).length) : Fin π.len :=
  i.cast (length_finPermWord π)

private lemma wordCast_perm_lt {π : FinPerm} {i j : Fin (finPermWord π).length} :
    π.perm (wordCast i) < π.perm (wordCast j) ↔
      (finPermWord π)[i.val] < (finPermWord π)[j.val] := by
  simp only [Fin.lt_def, getElem_finPermWord]; rfl

private lemma containsClassical_perm321_iff_word (π : FinPerm) :
    ContainsClassical π perm321 ↔ WordContains321 (finPermWord π) := by
  rw [containsClassical_def]
  change (∃ e : Fin 3 ↪o Fin π.len, π.subpermAt e = perm321) ↔ _
  constructor
  · rintro ⟨e, he⟩
    have he' := (subpermAt_eq_of_len_three_iff_q π.perm perm321 rfl 2 1 0
      (by decide) (by decide) (by decide) e).mp (by simpa [ofPerm_perm] using he)
    refine ⟨(e 0).cast (length_finPermWord π).symm, (e 1).cast (length_finPermWord π).symm,
      (e 2).cast (length_finPermWord π).symm, e.strictMono (by decide : (0 : Fin 3) < 1),
      e.strictMono (by decide : (1 : Fin 3) < 2), ?_, ?_⟩ <;>
      simp only [Fin.val_cast, getElem_finPermWord, Fin.eta, Fin.lt_def] at he' ⊢ <;>
      [exact he'.1; exact he'.2]
  · rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
    let e : Fin 3 ↪o Fin π.len := embTripleQ (show wordCast i < wordCast j from hij)
      (show wordCast j < wordCast k from hjk)
    exact ⟨e, by
      simpa [ofPerm_perm] using (subpermAt_eq_of_len_three_iff_q π.perm perm321 rfl 2 1 0
        (by decide) (by decide) (by decide) e).mpr
        ⟨wordCast_perm_lt.mpr hkj, wordCast_perm_lt.mpr hji⟩⟩

private lemma containsClassical_quicksortPerm2413_iff_word (π : FinPerm) :
    ContainsClassical π quicksortPerm2413 ↔ WordContains2413 (finPermWord π) := by
  rw [containsClassical_def]
  change (∃ e : Fin 4 ↪o Fin π.len, π.subpermAt e = quicksortPerm2413) ↔ _
  constructor
  · rintro ⟨e, he⟩
    have he' := (subpermAt_eq_of_len_four_iff_q π.perm quicksortPerm2413 rfl 2 0 3 1
      (by decide) (by decide) (by decide) (by decide) e).mp (by simpa [ofPerm_perm] using he)
    refine ⟨(e 0).cast (length_finPermWord π).symm, (e 1).cast (length_finPermWord π).symm,
      (e 2).cast (length_finPermWord π).symm, (e 3).cast (length_finPermWord π).symm,
      e.strictMono (by decide : (0 : Fin 4) < 1), e.strictMono (by decide : (1 : Fin 4) < 2),
      e.strictMono (by decide : (2 : Fin 4) < 3), ?_, ?_, ?_⟩ <;>
      simp only [Fin.val_cast, getElem_finPermWord, Fin.eta, Fin.lt_def] at he' ⊢ <;>
      [exact he'.1; exact he'.2.1; exact he'.2.2]
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hca, had, hdb⟩
    let e : Fin 4 ↪o Fin π.len := embQuadQ (show wordCast a < wordCast b from hab)
      (show wordCast b < wordCast c from hbc) (show wordCast c < wordCast d from hcd)
    exact ⟨e, by
      simpa [ofPerm_perm] using (subpermAt_eq_of_len_four_iff_q π.perm quicksortPerm2413 rfl
        2 0 3 1 (by decide) (by decide) (by decide) (by decide) e).mpr
        ⟨wordCast_perm_lt.mpr hca, wordCast_perm_lt.mpr had, wordCast_perm_lt.mpr hdb⟩⟩

private lemma containsMesh_quicksortMesh2143_iff_word (π : FinPerm) :
    ContainsMesh π quicksortMesh2143 ↔ WordContains2143Mesh22 (finPermWord π) := by
  have hbox22 : ∀ (e : Fin 4 ↪o Fin π.len),
      π.perm (e 1) < π.perm (e 0) → π.perm (e 0) < π.perm (e 3) →
      π.perm (e 3) < π.perm (e 2) → ∀ {z : Fin π.len}, (∀ r : Fin 4, e r ≠ z) →
      (((gridBox π e z).1.val = 2 ∧ (gridBox π e z).2.val = 2) ↔
        e 1 < z ∧ z < e 2 ∧ π.perm (e 0) < π.perm z ∧ π.perm z < π.perm (e 3)) := by
    intro e hv10 hv03 hv32 z hz
    have hfst : (gridBox π e z).1.val = 2 ↔ e 1 < z ∧ z < e 2 := by
      rw [gridBox_fst_val, card_fin4_filter_q]
      exact fin_sum4_eq_two_iff_q (e.strictMono (by decide : (0 : Fin 4) < 1))
        (e.strictMono (by decide : (1 : Fin 4) < 2)) (e.strictMono (by decide : (2 : Fin 4) < 3))
        (hz 2)
    have hsnd : (gridBox π e z).2.val = 2 ↔ π.perm (e 0) < π.perm z ∧ π.perm z < π.perm (e 3) := by
      rw [gridBox_snd_val, card_fin4_filter_q]
      have hcomm : (if π.perm (e 0) < π.perm z then 1 else 0) +
          (if π.perm (e 1) < π.perm z then 1 else 0) +
          (if π.perm (e 2) < π.perm z then 1 else 0) +
          (if π.perm (e 3) < π.perm z then 1 else 0) =
          (if π.perm (e 1) < π.perm z then 1 else 0) +
          (if π.perm (e 0) < π.perm z then 1 else 0) +
          (if π.perm (e 3) < π.perm z then 1 else 0) +
          (if π.perm (e 2) < π.perm z then 1 else 0) := by omega
      rw [hcomm]; exact fin_sum4_eq_two_iff_q hv10 hv03 hv32 (fun h ↦ hz 3 (π.perm.injective h))
    rw [hfst, hsnd, and_assoc]
  rw [containsMesh_def]
  change (∃ e : Fin 4 ↪o Fin π.len, IsMeshOccurrence π quicksortMesh2143 e) ↔ _
  constructor
  · rintro ⟨e, hocc⟩
    rcases (isMeshOccurrence_def π quicksortMesh2143 e).mp hocc with ⟨hsub, hbox⟩
    have hsub' : (ofPerm π.perm).subpermAt e = quicksortPerm2143 := by
      change π.subpermAt e = quicksortPerm2143 at hsub; simpa [ofPerm_perm] using hsub
    rcases (subpermAt_eq_of_len_four_iff_q π.perm quicksortPerm2143 rfl 1 0 3 2
      (by decide) (by decide) (by decide) (by decide) e).mp hsub' with ⟨hv10, hv03, hv32⟩
    have hv10' : π.perm (e 1) < π.perm (e 0) := by
      convert hv10 using 2 <;> apply congrArg <;> ext <;> rfl
    have hv03' : π.perm (e 0) < π.perm (e 3) := by
      convert hv03 using 2 <;> apply congrArg <;> ext <;> rfl
    have hv32' : π.perm (e 3) < π.perm (e 2) := by
      convert hv32 using 2 <;> apply congrArg <;> ext <;> rfl
    refine ⟨(e 0).cast (length_finPermWord π).symm, (e 1).cast (length_finPermWord π).symm,
      (e 2).cast (length_finPermWord π).symm, (e 3).cast (length_finPermWord π).symm,
      e.strictMono (by decide : (0 : Fin 4) < 1), e.strictMono (by decide : (1 : Fin 4) < 2),
      e.strictMono (by decide : (2 : Fin 4) < 3), ?_, ?_, ?_, fun z hbz hzc ⟨hz1, hz2⟩ ↦ ?_⟩
    · simpa only [Fin.val_cast, getElem_finPermWord, Fin.eta] using Fin.lt_def.mp hv10'
    · simpa only [Fin.val_cast, getElem_finPermWord, Fin.eta] using Fin.lt_def.mp hv03'
    · simpa only [Fin.val_cast, getElem_finPermWord, Fin.eta] using Fin.lt_def.mp hv32'
    · let z' : Fin π.len := wordCast z
      have hz : ∀ r : Fin 4, e r ≠ z' := fun r hEq ↦ by
        have hbz' : e 1 < z' := hbz; have hzc' : z' < e 2 := hzc
        fin_cases r
        · exact ((e.strictMono (by decide : (0 : Fin 4) < 1)).trans hbz').ne hEq
        · exact absurd hEq hbz'.ne
        · exact absurd hEq hzc'.ne'
        · exact (hzc'.trans (e.strictMono (by decide : (2 : Fin 4) < 3))).ne' hEq
      simp only [Fin.val_cast, getElem_finPermWord, Fin.eta] at hz1 hz2
      have h22 := (hbox22 e hv10' hv03' hv32' hz).mpr
        ⟨hbz, hzc, Fin.lt_def.mpr hz1, Fin.lt_def.mpr hz2⟩
      exact hbox z' hz ((mem_shading_mkMesh (p := quicksortPerm2143) (boxes := [(2, 2)])).mpr
        (List.mem_singleton.mpr (Prod.ext h22.1 h22.2)))
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hba, had, hdc, hbox⟩
    let e : Fin 4 ↪o Fin π.len := embQuadQ (show wordCast a < wordCast b from hab)
      (show wordCast b < wordCast c from hbc) (show wordCast c < wordCast d from hcd)
    have he0 : e 0 = wordCast a := rfl
    have he1 : e 1 = wordCast b := rfl
    have he2 : e 2 = wordCast c := rfl
    have he3 : e 3 = wordCast d := rfl
    have hba' : π.perm (e 1) < π.perm (e 0) := wordCast_perm_lt.mpr hba
    have had' : π.perm (e 0) < π.perm (e 3) := wordCast_perm_lt.mpr had
    have hdc' : π.perm (e 3) < π.perm (e 2) := wordCast_perm_lt.mpr hdc
    have hsub : π.subpermAt e = quicksortMesh2143.patt := by
      have h0 : (ofPerm π.perm).subpermAt e = quicksortPerm2143 :=
        (subpermAt_eq_of_len_four_iff_q π.perm quicksortPerm2143 rfl 1 0 3 2
          (by decide) (by decide) (by decide) (by decide) e).mpr (by simpa using ⟨hba', had', hdc'⟩)
      exact (by simpa [ofPerm_perm] using h0 : π.subpermAt e = quicksortPerm2143).trans
        (patt_mkMesh quicksortPerm2143 [(2, 2)]).symm
    refine ⟨e, (isMeshOccurrence_def π quicksortMesh2143 e).mpr ⟨hsub, fun z hz hmem ↦ ?_⟩⟩
    have h22 := (mem_shading_mkMesh (p := quicksortPerm2143) (boxes := [(2, 2)])).mp hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at h22
    rcases (hbox22 e hba' had' hdc' hz).mp h22 with ⟨hz1, hz2, hza, hzd⟩
    rw [he0] at hza; rw [he1] at hz1; rw [he2] at hz2; rw [he3] at hzd
    refine hbox (z.cast (length_finPermWord π).symm) hz1 hz2 ⟨?_, ?_⟩
    · exact wordCast_perm_lt.mp (by simpa [wordCast] using hza)
    · exact wordCast_perm_lt.mp (by simpa [wordCast] using hzd)

/-- Unconditional all-`n` characterization of `1`-quicksortable permutations (`bisc_subm.tex`,
lines 661–666): `π` is `1`-quicksortable if and only if `π` avoids
`{321, 2413, (2143, {(2, 2)})}`. -/
theorem isOneQuicksortable_iff_avoidsMesh (π : FinPerm) :
    IsOneQuicksortable π ↔ ∀ mp ∈ quicksortBasis, AvoidsMesh π mp := by
  rw [isOneQuicksortable_def, quickPass_sorted_iff_wordAvoids (finPermWord π) (nodup_finPermWord π),
    ← containsClassical_perm321_iff_word, ← containsClassical_quicksortPerm2413_iff_word,
    ← containsMesh_quicksortMesh2143_iff_word]
  simp only [quicksortBasis, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    avoidsMesh_iff, containsMesh_classicalMesh_iff]

/-- Set-level equality between `1`-quicksortable permutations and `avoidsSet quicksortBasis`. -/
theorem oneQuicksortableSet_eq_avoidsSet :
    {π : FinPerm | IsOneQuicksortable π} = avoidsSet (quicksortBasis : Set MeshPattern) := by
  ext π; exact isOneQuicksortable_iff_avoidsMesh π

/-- Hannah's 3-pattern set `{321, 2413, (2143, {(2, 2)})}` is a minimal (irredundant) mesh-pattern
basis for the `1`-quicksortable permutations. -/
theorem isMeshBasis_quicksortBasis :
    IsMeshBasis (quicksortBasis : Set MeshPattern) {π : FinPerm | IsOneQuicksortable π} := by
  refine ⟨oneQuicksortableSet_eq_avoidsSet, fun P' ⟨hsub, hne⟩ hEq ↦ ?_⟩
  have basis_mem : ∀ mp ∈ P', mp = classicalMesh perm321 ∨
      mp = classicalMesh quicksortPerm2413 ∨ mp = quicksortMesh2143 := fun mp hm ↦ by
    simpa [quicksortBasis] using hsub hm
  by_cases h1 : classicalMesh perm321 ∈ P'
  · by_cases h2 : classicalMesh quicksortPerm2413 ∈ P'
    · have h3 : quicksortMesh2143 ∉ P' := fun h3 ↦ hne fun mp hmp ↦ by
        simp only [quicksortBasis, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hmp; rcases hmp with rfl | rfl | rfl <;> assumption
      have hw : quicksortPerm2143 ∈ avoidsSet P' := fun mp hm ↦ by
        rcases basis_mem mp hm with rfl | rfl | rfl
        · decide
        · decide
        · exact absurd hm h3
      exact (fun h ↦ h quicksortMesh2143 (by simp [quicksortBasis]) (containsMesh_self _))
        (oneQuicksortableSet_eq_avoidsSet ▸ (hEq ▸ hw))
    · have hw : quicksortPerm2413 ∈ avoidsSet P' := fun mp hm ↦ by
        rcases basis_mem mp hm with rfl | rfl | rfl
        · decide
        · exact absurd hm h2
        · decide
      exact (fun h ↦ h (classicalMesh quicksortPerm2413) (by simp [quicksortBasis])
        (containsMesh_self _)) (oneQuicksortableSet_eq_avoidsSet ▸ (hEq ▸ hw))
  · have hw : perm321 ∈ avoidsSet P' := fun mp hm ↦ by
      rcases basis_mem mp hm with rfl | rfl | rfl
      · exact absurd hm h1
      · decide
      · decide
    exact (fun h ↦ h (classicalMesh perm321) (by simp [quicksortBasis]) (containsMesh_self _))
      (oneQuicksortableSet_eq_avoidsSet ▸ (hEq ▸ hw))

private lemma toFinset_eq_triple_of_eq {α : Type*} [DecidableEq α] {l : List α} {a b c : α}
    (h : l = [a, b, c]) : l.toFinset = {a, c, b} := by
  subst h; ext x; simp [or_comm]

/-- `BiSC` on `1`-quicksortable permutations up to length `5` (`m = 4`) rediscovers
`quicksortBasis = {321, 2413, (2143, {(2, 2)})}` (`bisc_subm.tex`, lines 659–665). -/
theorem biscOnSet_oneQuicksortable_five_four :
    biscOnSet {π : FinPerm | IsOneQuicksortable π} 5 4 = quicksortBasis := by
  rw [biscOnSet_eq_biscPredList_toFinset isOneQuicksortableBool_eq_true_iff, quicksortBasis]
  exact toFinset_eq_triple_of_eq (by decide)

/-- Global equality: `1`-quicksortable permutations coincide with `avoidsSet quicksortBasis`. -/
theorem oneQuicksortableSet_eq_avoidsSet_biscOnSet :
    {π : FinPerm | IsOneQuicksortable π} =
      avoidsSet (biscOnSet {π : FinPerm | IsOneQuicksortable π} 5 4 : Set MeshPattern) := by
  rw [biscOnSet_oneQuicksortable_five_four]; exact oneQuicksortableSet_eq_avoidsSet

end Papers.arxiv_2411_17778
