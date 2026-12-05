module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16405.TailPartitioned

/-!
# Section 2 (Equations (2)–(3) and Guard Analysis): Recursive Tail-Block Concatenation

This module complements `TailPartitioned` with the converse of Equations (2)–(3), the same-length
guard from Definition 2.1, and counterexamples documenting boundary conditions in Section 2 of
Hassler, Vajnovszki, and Wong (*Greedy Gray Codes for some Restricted Classes of Binary Words*,
`arXiv:2406.16405`, EPTCS 403, 2024, pp. 108–112):

1. **Definition 2.1 with explicit same-length guard**: `IsSameLength`,
   `IsSameLength.eraseTailSublist`, `IsSameLengthRecursiveTailPartitioned`, and
   `isSameLengthRecursiveTailPartitioned_iff`.
2. **Equations (2)–(3) converse and fixed-weight characterization**:
   `exists_tailBlockConcat_of_isRecursiveTailPartitioned`,
   `isRecursiveTailPartitioned_iff_tailBlockConcat_of_hasTail`,
   `isRecursiveTailPartitioned_iff_tailBlockConcat_of_weight_lt`,
   `counterexample_tailBlocks_all_ones`, and `remark_tailBlockConcat_not_reverse`.
3. **Line 149 counterexamples without constant weight**:
   `counterexample_tailPartitioned_not_suffixPartitioned` and
   `counterexample_tailPartitioned_all_have_tail_not_suffixPartitioned`.
-/

public section

namespace Papers.arxiv_2406_16405

/-! ## Private Helpers -/

private lemma increasingTailBlockConcat_nil (u : ℕ) :
    increasingTailBlockConcat u [] = [] := rfl

private lemma decreasingTailBlockConcat_nil (u : ℕ) :
    decreasingTailBlockConcat u [] = [] := rfl

private lemma tailWord_zero : tailWord 0 = [false] := rfl

private lemma tailWord_one : tailWord 1 = [false, true] := rfl

private lemma mem_eraseTailSublist_iff {u : ℕ} {L : List (List Bool)} {w' : List Bool} :
    w' ∈ eraseTailSublist u L ↔
      ∃ w ∈ L, HasTail u w ∧ w.take (w.length - (u + 1)) = w' := by
  induction L with
  | nil => rw [eraseTailSublist_nil]; simp
  | cons x xs ih =>
    rw [eraseTailSublist_cons]; split_ifs with hx
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun h' => ⟨x, Or.inl rfl, hx, h'.symm⟩)
        (fun ⟨w, hw, htw, heq⟩ => ⟨w, Or.inr hw, htw, heq⟩),
        fun ⟨w, hw, htw, heq⟩ => hw.elim (fun h' => Or.inl (h' ▸ heq.symm))
          (fun hw' => Or.inr ⟨w, hw', htw, heq⟩)⟩
    · simp only [ih, List.mem_cons]
      exact ⟨fun ⟨w, hw, htw, heq⟩ => ⟨w, Or.inr hw, htw, heq⟩,
        fun ⟨w, hw, htw, heq⟩ => hw.elim (fun h' => False.elim (hx (h' ▸ htw)))
          (fun hw' => ⟨w, hw', htw, heq⟩)⟩

private lemma map_append_tailWord_eraseTailSublist (u : ℕ) (L : List (List Bool)) :
    (eraseTailSublist u L).map (· ++ tailWord u) = L.filter (fun w => decide (HasTail u w)) := by
  induction L with
  | nil => rw [eraseTailSublist_nil, List.map_nil, List.filter_nil]
  | cons x xs ih =>
    rw [eraseTailSublist_cons]; split_ifs with hx
    · rw [List.map_cons, take_append_tailWord_of_hasTail hx, ih, List.filter_cons]; simp [hx]
    · rw [ih, List.filter_cons]; simp [hx]

private lemma eraseTailSublist_eq_nil_of_forall_not_hasTail {v : ℕ} {L : List (List Bool)}
    (h : ∀ w ∈ L, ¬ HasTail v w) : eraseTailSublist v L = [] := by
  induction L with
  | nil => exact eraseTailSublist_nil v
  | cons x xs ih =>
    rw [eraseTailSublist_cons]; split_ifs with hx
    · exact False.elim (h x List.mem_cons_self hx)
    · exact ih fun w hw => h w (List.mem_cons_of_mem x hw)

private lemma eq_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ (L : List α),
      (∀ i j (hi : i < L.length) (hj : j < L.length),
        i < j → p L[j] = true → p L[i] = true) →
      L = L.filter p ++ L.filter (fun x => !p x)
  | [], _ => rfl
  | x :: xs, h => by
    cases hpx : p x
    · have hxs_false : ∀ y ∈ xs, p y = false := fun y hy => by
        rcases List.getElem_of_mem hy with ⟨k, hk, rfl⟩
        by_contra hpt
        have h0 := h 0 (k + 1) (by simp) (by simp [hk]) (Nat.zero_lt_succ k)
          (Bool.eq_true_of_ne_false hpt)
        simp [hpx] at h0
      rw [List.filter_cons_of_neg (by simp [hpx]), List.filter_cons_of_pos (by simp [hpx]),
        List.filter_eq_nil_iff.mpr (fun y hy => by simp [hxs_false y hy]),
        List.filter_eq_self.mpr (fun y hy => by simp [hxs_false y hy]), List.nil_append]
    · have ih := eq_filter_append_filter_not p xs fun i j hi hj hij hpj =>
        h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hpj
      rw [List.filter_cons_of_pos hpx, List.filter_cons_of_neg (by simp [hpx]), List.cons_append]
      exact congrArg (x :: ·) ih

private lemma isIncreasingTailPartitioned_right_of_append {L₁ L₂ : List (List Bool)}
    (h : IsIncreasingTailPartitioned (L₁ ++ L₂)) : IsIncreasingTailPartitioned L₂ := by
  intro i j u₁ u₂ hi hj hu₁ hu₂ hlt
  have h1 : (L₁ ++ L₂)[L₁.length + i]'(by simp [hi]) = L₂[i] := by simp
  have h2 : (L₁ ++ L₂)[L₁.length + j]'(by simp [hj]) = L₂[j] := by simp
  have := h (L₁.length + i) (L₁.length + j) u₁ u₂ (by simp [hi]) (by simp [hj])
    (h1 ▸ hu₁) (h2 ▸ hu₂) hlt
  omega

private lemma isDecreasingTailPartitioned_right_of_append {L₁ L₂ : List (List Bool)}
    (h : IsDecreasingTailPartitioned (L₁ ++ L₂)) : IsDecreasingTailPartitioned L₂ := by
  intro i j u₁ u₂ hi hj hu₁ hu₂ hlt
  have h1 : (L₁ ++ L₂)[L₁.length + i]'(by simp [hi]) = L₂[i] := by simp
  have h2 : (L₁ ++ L₂)[L₁.length + j]'(by simp [hj]) = L₂[j] := by simp
  have := h (L₁.length + i) (L₁.length + j) u₁ u₂ (by simp [hi]) (by simp [hj])
    (h1 ▸ hu₁) (h2 ▸ hu₂) hlt
  omega

private lemma isRecursiveTailPartitioned_singleton :
    ∀ (w : List Bool), IsRecursiveTailPartitioned [w] := by
  intro w
  induction hlen : w.length using Nat.strongRecOn generalizing w with
  | ind m ih =>
    rw [isRecursiveTailPartitioned_iff]
    refine Or.inr ⟨Or.inl ?_, fun u => ?_⟩
    · intro i j u₁ u₂ hi hj hu₁ hu₂ hlt
      have hi0 : i = 0 := by simp at hi; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi0 hj0
      have := eq_of_hasTail hu₁ hu₂; omega
    · rw [eraseTailSublist_cons, eraseTailSublist_nil]; split_ifs with hu
      · have hlen_lt : (w.take (w.length - (u + 1))).length < m := by
          have := length_le_of_hasTail hu; simp only [List.length_take]; omega
        exact ih _ hlen_lt _ rfl
      · exact isRecursiveTailPartitioned_nil

private lemma exists_hasTail_of_mem_increasingTailBlockConcat :
    ∀ (u : ℕ) (blocks : List (List (List Bool))) {w : List Bool},
      w ∈ increasingTailBlockConcat u blocks → ∃ v, HasTail v w
  | u, [], w, hw => by rw [increasingTailBlockConcat_nil] at hw; simp at hw
  | u, B :: blocks, w, hw => by
    rw [increasingTailBlockConcat_cons, List.mem_append] at hw
    rcases hw with hw1 | hw2
    · rcases List.mem_map.mp hw1 with ⟨x, _, rfl⟩
      exact ⟨u, hasTail_append_tailWord x u⟩
    · exact exists_hasTail_of_mem_increasingTailBlockConcat (u + 1) blocks hw2

private lemma exists_hasTail_of_mem_decreasingTailBlockConcat :
    ∀ (u : ℕ) (blocks : List (List (List Bool))) {w : List Bool},
      w ∈ decreasingTailBlockConcat u blocks → ∃ v, HasTail v w
  | u, [], w, hw => by rw [decreasingTailBlockConcat_nil] at hw; simp at hw
  | u, B :: blocks, w, hw => by
    rw [decreasingTailBlockConcat_cons, List.mem_append] at hw
    rcases hw with hw1 | hw2
    · rcases List.mem_map.mp hw1 with ⟨x, _, rfl⟩
      exact ⟨u + blocks.length, hasTail_append_tailWord x (u + blocks.length)⟩
    · exact exists_hasTail_of_mem_decreasingTailBlockConcat u blocks hw2

/-! ## 1. Definition 2.1 with Explicit Same-Length Guard -/

/-- Predicate asserting that all binary words in `L` have the same length. -/
def IsSameLength (L : List (List Bool)) : Prop :=
  ∃ n : ℕ, ∀ w ∈ L, w.length = n

lemma isSameLength_def (L : List (List Bool)) :
    IsSameLength L ↔ ∃ n : ℕ, ∀ w ∈ L, w.length = n := Iff.rfl

@[simp]
lemma isSameLength_nil : IsSameLength [] :=
  ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩

@[simp]
lemma isSameLength_singleton (w : List Bool) : IsSameLength [w] :=
  ⟨w.length, fun _ h => by simp only [List.mem_singleton] at h; rw [h]⟩

/-- Erasing a fixed tail `01^u` from the sublist of words with that tail preserves `IsSameLength`.
-/
lemma IsSameLength.eraseTailSublist {L : List (List Bool)} (hL : IsSameLength L) (u : ℕ) :
    IsSameLength (eraseTailSublist u L) := by
  rcases (isSameLength_def L).mp hL with ⟨n, hn⟩
  refine (isSameLength_def _).mpr ⟨n - (u + 1), fun w' hw' => ?_⟩
  rcases mem_eraseTailSublist_iff.mp hw' with ⟨w, hwL, _, rfl⟩
  simp [hn w hwL]

/-- **Definition 2.1** (explicit same-length guard): `L` has constant word length and is recursive
tail partitioned. -/
def IsSameLengthRecursiveTailPartitioned (L : List (List Bool)) : Prop :=
  IsSameLength L ∧ IsRecursiveTailPartitioned L

lemma isSameLengthRecursiveTailPartitioned_def (L : List (List Bool)) :
    IsSameLengthRecursiveTailPartitioned L ↔ IsSameLength L ∧ IsRecursiveTailPartitioned L :=
  Iff.rfl

@[simp]
lemma isSameLengthRecursiveTailPartitioned_nil : IsSameLengthRecursiveTailPartitioned [] :=
  ⟨isSameLength_nil, isRecursiveTailPartitioned_nil⟩

/-- Fixed-point characterization of `IsSameLengthRecursiveTailPartitioned`. -/
theorem isSameLengthRecursiveTailPartitioned_iff (L : List (List Bool)) :
    IsSameLengthRecursiveTailPartitioned L ↔
      L = [] ∨
        (IsSameLength L ∧ (IsIncreasingTailPartitioned L ∨ IsDecreasingTailPartitioned L) ∧
          ∀ u, IsSameLengthRecursiveTailPartitioned (eraseTailSublist u L)) := by
  rw [isSameLengthRecursiveTailPartitioned_def]
  constructor
  · rintro ⟨hSL, hRT⟩
    rcases (isRecursiveTailPartitioned_iff L).mp hRT with rfl | ⟨hpart, hrec⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hSL, hpart, fun u =>
        (isSameLengthRecursiveTailPartitioned_def _).mpr ⟨hSL.eraseTailSublist u, hrec u⟩⟩
  · rintro (rfl | ⟨hSL, hpart, hrec⟩)
    · exact ⟨isSameLength_nil, isRecursiveTailPartitioned_nil⟩
    · exact ⟨hSL, (isRecursiveTailPartitioned_iff L).mpr
        (Or.inr ⟨hpart, fun u => ((isSameLengthRecursiveTailPartitioned_def _).mp (hrec u)).2⟩)⟩

/-- **Theorem 2.2 (`\label{main}`, explicit same-length guard)**: If `L` is a homogeneous and
suffix-partitioned Gray code for a set `S` of same-length and same-weight binary words, then `L` is
same-length recursive tail partitioned. -/
theorem isSameLengthRecursiveTailPartitioned_of_isHomogeneousGrayCode
    {S : Finset (List Bool)} {L : List (List Bool)} {n k : ℕ}
    (hS : ∀ w ∈ S, w.length = n ∧ weight w = k)
    (hGray : IsHomogeneousGrayCode S L) (hSuff : IsSuffixPartitioned L) :
    IsSameLengthRecursiveTailPartitioned L :=
  ⟨⟨n, fun w hw => (hS w ((hGray.2.1 w).mp hw)).1⟩,
    isRecursiveTailPartitioned_of_isHomogeneousGrayCode hS hGray hSuff⟩

/-! ## 2. Equations (2)–(3) Converse and Fixed-Weight Characterization -/

private lemma eq_increasingTailBlockConcat_of_bounded :
    ∀ (n a : ℕ) (L : List (List Bool)),
      IsIncreasingTailPartitioned L →
      (∀ w ∈ L, ∃ v, a ≤ v ∧ v ≤ a + n ∧ HasTail v w) →
      L = increasingTailBlockConcat a
        ((List.range (n + 1)).map (fun i => eraseTailSublist (a + i) L))
  | 0, a, L, _, hbd => by
    rw [List.range_one, List.map_singleton, Nat.add_zero, increasingTailBlockConcat_cons,
      increasingTailBlockConcat_nil, List.append_nil, map_append_tailWord_eraseTailSublist]
    symm; refine List.filter_eq_self.mpr fun w hw => ?_
    rcases hbd w hw with ⟨v, hv1, hv2, htv⟩
    have hva : v = a := by omega
    exact decide_eq_true (hva ▸ htv)
  | n + 1, a, L, hinc, hbd => by
    let p : List Bool → Bool := fun w => decide (HasTail a w)
    have horder : ∀ i j (hi : i < L.length) (hj : j < L.length),
        i < j → p L[j] = true → p L[i] = true := by
      intro i j hi hj hij hpj
      simp only [p, decide_eq_true_eq] at hpj ⊢
      rcases hbd L[i] (List.getElem_mem hi) with ⟨v, hva, _, hvi⟩
      rcases eq_or_lt_of_le hva with rfl | hlt
      · exact hvi
      · have hji := hinc j i a v hj hi hpj hvi hlt; omega
    have hsplit : L = L.filter p ++ L.filter (fun w => !p w) :=
      eq_filter_append_filter_not p L horder
    set L₁ := L.filter p
    set L₂ := L.filter (fun w => !p w)
    have hL₁ : (eraseTailSublist a L).map (· ++ tailWord a) = L₁ :=
      map_append_tailWord_eraseTailSublist a L
    have hinc₂ : IsIncreasingTailPartitioned L₂ :=
      isIncreasingTailPartitioned_right_of_append (hsplit ▸ hinc)
    have hbd₂ : ∀ w ∈ L₂, ∃ v, a + 1 ≤ v ∧ v ≤ (a + 1) + n ∧ HasTail v w := by
      intro w hw
      have hw' : w ∈ L ∧ ¬ HasTail a w := by simpa [L₂, p] using hw
      rcases hbd w hw'.1 with ⟨v, hva, hvn, hv⟩
      have hvne : v ≠ a := fun h => hw'.2 (h ▸ hv)
      exact ⟨v, by omega, by omega, hv⟩
    have hIH := eq_increasingTailBlockConcat_of_bounded n (a + 1) L₂ hinc₂ hbd₂
    have hcongr : (List.range (n + 1)).map (fun i => eraseTailSublist ((a + 1) + i) L₂) =
        (List.range (n + 1)).map (fun i => eraseTailSublist (a + (i + 1)) L) := by
      refine List.map_congr_left fun i _ => ?_
      have heq_idx : (a + 1) + i = a + (i + 1) := by omega
      rw [heq_idx]
      have hnil : eraseTailSublist (a + (i + 1)) L₁ = [] := by
        refine eraseTailSublist_eq_nil_of_forall_not_hasTail fun w hw htw => ?_
        have hwa : HasTail a w := by simpa [L₁, p] using (List.mem_filter.mp hw).2
        have := eq_of_hasTail htw hwa; omega
      conv_rhs => rw [hsplit, eraseTailSublist_append, hnil, List.nil_append]
    have hrange : (List.range (n + 2)).map (fun i => eraseTailSublist (a + i) L) =
        eraseTailSublist a L ::
          (List.range (n + 1)).map (fun i => eraseTailSublist (a + (i + 1)) L) := by
      rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]; rfl
    rw [hrange, increasingTailBlockConcat_cons, hL₁, ← hcongr, ← hIH]
    exact hsplit

private lemma eq_decreasingTailBlockConcat_of_bounded :
    ∀ (n a : ℕ) (L : List (List Bool)),
      IsDecreasingTailPartitioned L →
      (∀ w ∈ L, ∃ v, a ≤ v ∧ v ≤ a + n ∧ HasTail v w) →
      L = decreasingTailBlockConcat a
        ((List.range (n + 1)).reverse.map (fun i => eraseTailSublist (a + i) L))
  | 0, a, L, _, hbd => by
    rw [List.range_one, List.reverse_singleton, List.map_singleton, Nat.add_zero,
      decreasingTailBlockConcat_cons, decreasingTailBlockConcat_nil, List.length_nil,
      Nat.add_zero, List.append_nil, map_append_tailWord_eraseTailSublist]
    symm; refine List.filter_eq_self.mpr fun w hw => ?_
    rcases hbd w hw with ⟨v, hv1, hv2, htv⟩
    have hva : v = a := by omega
    exact decide_eq_true (hva ▸ htv)
  | n + 1, a, L, hdec, hbd => by
    let p : List Bool → Bool := fun w => decide (HasTail (a + (n + 1)) w)
    have horder : ∀ i j (hi : i < L.length) (hj : j < L.length),
        i < j → p L[j] = true → p L[i] = true := by
      intro i j hi hj hij hpj
      simp only [p, decide_eq_true_eq] at hpj ⊢
      rcases hbd L[i] (List.getElem_mem hi) with ⟨v, _, hvn, hvi⟩
      rcases eq_or_lt_of_le hvn with rfl | hlt
      · exact hvi
      · have hji := hdec j i (a + (n + 1)) v hj hi hpj hvi hlt; omega
    have hsplit : L = L.filter p ++ L.filter (fun w => !p w) :=
      eq_filter_append_filter_not p L horder
    set L₁ := L.filter p
    set L₂ := L.filter (fun w => !p w)
    have hL₁ : (eraseTailSublist (a + (n + 1)) L).map (· ++ tailWord (a + (n + 1))) = L₁ :=
      map_append_tailWord_eraseTailSublist (a + (n + 1)) L
    have hdec₂ : IsDecreasingTailPartitioned L₂ :=
      isDecreasingTailPartitioned_right_of_append (hsplit ▸ hdec)
    have hbd₂ : ∀ w ∈ L₂, ∃ v, a ≤ v ∧ v ≤ a + n ∧ HasTail v w := by
      intro w hw
      have hw' : w ∈ L ∧ ¬ HasTail (a + (n + 1)) w := by simpa [L₂, p] using hw
      rcases hbd w hw'.1 with ⟨v, hva, hvn, hv⟩
      have hvne : v ≠ a + (n + 1) := fun h => hw'.2 (h ▸ hv)
      exact ⟨v, hva, by omega, hv⟩
    have hIH := eq_decreasingTailBlockConcat_of_bounded n a L₂ hdec₂ hbd₂
    have hcongr : (List.range (n + 1)).reverse.map (fun i => eraseTailSublist (a + i) L₂) =
        (List.range (n + 1)).reverse.map (fun i => eraseTailSublist (a + i) L) := by
      refine List.map_congr_left fun i hi => ?_
      have hi_lt : i < n + 1 := List.mem_range.mp (List.mem_reverse.mp hi)
      have hnil : eraseTailSublist (a + i) L₁ = [] := by
        refine eraseTailSublist_eq_nil_of_forall_not_hasTail fun w hw htw => ?_
        have hwa : HasTail (a + (n + 1)) w := by simpa [L₁, p] using (List.mem_filter.mp hw).2
        have := eq_of_hasTail htw hwa; omega
      conv_rhs => rw [hsplit, eraseTailSublist_append, hnil, List.nil_append]
    have hrange : (List.range (n + 2)).reverse.map (fun i => eraseTailSublist (a + i) L) =
        eraseTailSublist (a + (n + 1)) L ::
          (List.range (n + 1)).reverse.map (fun i => eraseTailSublist (a + i) L) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
    have hlen : ((List.range (n + 1)).reverse.map
        (fun i => eraseTailSublist (a + i) L)).length = n + 1 := by simp
    rw [hrange, decreasingTailBlockConcat_cons, hlen, hL₁, ← hcongr, ← hIH]
    exact hsplit

/-- **Converse of Equations (2)–(3)**: every recursive tail-partitioned list whose words all have a
tail is empty or decomposes as `increasingTailBlockConcat` or `decreasingTailBlockConcat`. -/
theorem exists_tailBlockConcat_of_isRecursiveTailPartitioned {L : List (List Bool)}
    (h_has : ∀ w ∈ L, ∃ v, HasTail v w) (hrt : IsRecursiveTailPartitioned L) :
    L = [] ∨ ∃ u : ℕ, ∃ blocks : List (List (List Bool)),
      blocks ≠ [] ∧ (∀ B ∈ blocks, IsRecursiveTailPartitioned B) ∧
      (L = increasingTailBlockConcat u blocks ∨ L = decreasingTailBlockConcat u blocks) := by
  rcases (isRecursiveTailPartitioned_iff L).mp hrt with rfl | ⟨hpart, hrec⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨0, ?_⟩
    set n := maxWordLength L
    have hbd : ∀ w ∈ L, ∃ v, 0 ≤ v ∧ v ≤ 0 + n ∧ HasTail v w := fun w hw => by
      rcases h_has w hw with ⟨v, hv⟩
      have := length_le_of_hasTail hv; have := length_le_maxWordLength hw
      exact ⟨v, Nat.zero_le v, by omega, hv⟩
    rcases hpart with hinc | hdec
    · refine ⟨(List.range (n + 1)).map (fun i => eraseTailSublist (0 + i) L),
        List.ne_nil_of_length_pos (by simp), fun B hB => ?_,
        Or.inl (eq_increasingTailBlockConcat_of_bounded n 0 L hinc hbd)⟩
      rcases List.mem_map.mp hB with ⟨i, _, rfl⟩; exact hrec (0 + i)
    · refine ⟨(List.range (n + 1)).reverse.map (fun i => eraseTailSublist (0 + i) L),
        List.ne_nil_of_length_pos (by simp), fun B hB => ?_,
        Or.inr (eq_decreasingTailBlockConcat_of_bounded n 0 L hdec hbd)⟩
      rcases List.mem_map.mp hB with ⟨i, _, rfl⟩; exact hrec (0 + i)

/-- Equivalence between Definition 2.1 and Equations (2)–(3) when every word in `L` has a tail. -/
theorem isRecursiveTailPartitioned_iff_tailBlockConcat_of_hasTail {L : List (List Bool)}
    (h_has : ∀ w ∈ L, ∃ v, HasTail v w) :
    IsRecursiveTailPartitioned L ↔
      L = [] ∨ ∃ u : ℕ, ∃ blocks : List (List (List Bool)),
        blocks ≠ [] ∧ (∀ B ∈ blocks, IsRecursiveTailPartitioned B) ∧
        (L = increasingTailBlockConcat u blocks ∨ L = decreasingTailBlockConcat u blocks) := by
  refine ⟨exists_tailBlockConcat_of_isRecursiveTailPartitioned h_has, ?_⟩
  rintro (rfl | ⟨u, blocks, _, hblocks, rfl | rfl⟩)
  · exact isRecursiveTailPartitioned_nil
  · exact isRecursiveTailPartitioned_increasingTailBlockConcat u blocks hblocks
  · exact isRecursiveTailPartitioned_decreasingTailBlockConcat u blocks hblocks

/-- Equivalence between Definition 2.1 and Equations (2)–(3) for fixed length `n` and fixed weight
`k < n`. -/
theorem isRecursiveTailPartitioned_iff_tailBlockConcat_of_weight_lt {L : List (List Bool)}
    {n k : ℕ} (hL : ∀ w ∈ L, w.length = n ∧ weight w = k) (hkn : k < n) :
    IsRecursiveTailPartitioned L ↔
      L = [] ∨ ∃ u : ℕ, ∃ blocks : List (List (List Bool)),
        blocks ≠ [] ∧ (∀ B ∈ blocks, IsRecursiveTailPartitioned B) ∧
        (L = increasingTailBlockConcat u blocks ∨ L = decreasingTailBlockConcat u blocks) :=
  isRecursiveTailPartitioned_iff_tailBlockConcat_of_hasTail fun w hw =>
    exists_hasTail_of_weight_lt (by rw [(hL w hw).1, (hL w hw).2]; exact hkn)

/-- Counterexample showing `k < n` is necessary for the Equations (2)–(3) converse: the
all-ones singleton `[1]` is recursive tail partitioned and suffix partitioned, yet cannot be
written as `increasingTailBlockConcat` or `decreasingTailBlockConcat`. -/
theorem counterexample_tailBlocks_all_ones :
    let L : List (List Bool) := [[true]]
    (∀ w ∈ L, w.length = 1 ∧ weight w = 1) ∧
    L.Nodup ∧
    IsRecursiveTailPartitioned L ∧
    IsSuffixPartitioned L ∧
    L ≠ [] ∧
    ∀ u blocks,
      L ≠ increasingTailBlockConcat u blocks ∧ L ≠ decreasingTailBlockConcat u blocks := by
  intro L
  refine ⟨fun w hw => by simp only [L, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by simp⟩,
    by decide, isRecursiveTailPartitioned_singleton [true],
    isSuffixPartitioned_singleton [true], List.cons_ne_nil _ _, ?_⟩
  intro u blocks; constructor <;> intro heq
  · have hmem : [true] ∈ increasingTailBlockConcat u blocks := by rw [← heq]; simp [L]
    rcases exists_hasTail_of_mem_increasingTailBlockConcat u blocks hmem with ⟨v, hv⟩
    have hf : false ∈ [true] := exists_hasTail_iff.mp ⟨v, hv⟩; simp at hf
  · have hmem : [true] ∈ decreasingTailBlockConcat u blocks := by rw [← heq]; simp [L]
    rcases exists_hasTail_of_mem_decreasingTailBlockConcat u blocks hmem with ⟨v, hv⟩
    have hf : false ∈ [true] := exists_hasTail_iff.mp ⟨v, hv⟩; simp at hf

/-- Remark (`abstract_tail_partitioned.tex`, line 148): `increasingTailBlockConcat 0 blocks₁` is
not necessarily the reverse of `decreasingTailBlockConcat 0 blocks₁.reverse`, even when both are
homogeneous Gray codes for `weightWords 3 1`. -/
theorem remark_tailBlockConcat_not_reverse :
    let blocks₁ : List (List (List Bool)) := [[[false, true], [true, false]], [[false]]]
    let blocks₂ : List (List (List Bool)) := blocks₁.reverse
    (∀ B ∈ blocks₁, IsSameLengthRecursiveTailPartitioned B) ∧
    (∀ B ∈ blocks₂, IsSameLengthRecursiveTailPartitioned B) ∧
    IsHomogeneousGrayCode (weightWords 3 1) (increasingTailBlockConcat 0 blocks₁) ∧
    IsHomogeneousGrayCode (weightWords 3 1) (decreasingTailBlockConcat 0 blocks₂) ∧
    increasingTailBlockConcat 0 blocks₁ ≠ (decreasingTailBlockConcat 0 blocks₂).reverse ∧
    (∀ w, w ∈ increasingTailBlockConcat 0 blocks₁ ↔ w ∈ decreasingTailBlockConcat 0 blocks₂) := by
  intro blocks₁ blocks₂
  have hB0_rt : IsRecursiveTailPartitioned [[false, true], [true, false]] := by
    rw [isRecursiveTailPartitioned_iff]
    refine Or.inr ⟨Or.inr ?_, fun u => ?_⟩
    · intro i j u₁ u₂ hi hj hu₁ hu₂ hlt
      have hi2 : i < 2 := hi; have hj2 : j < 2 := hj
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have := eq_of_hasTail hu₁ hu₂; omega
      · exact Nat.zero_lt_one
      · have := eq_of_hasTail hu₁ (by decide : HasTail 0 [true, false])
        have := eq_of_hasTail hu₂ (by decide : HasTail 1 [false, true]); omega
      · have := eq_of_hasTail hu₁ hu₂; omega
    · rcases lt_or_ge u 2 with hu2 | hu2
      · rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
        · have heq : eraseTailSublist 0 [[false, true], [true, false]] = [[true]] := by
            rw [eraseTailSublist_cons, eraseTailSublist_cons, eraseTailSublist_nil]
            simp [(by decide : ¬ HasTail 0 [false, true]), (by decide : HasTail 0 [true, false])]
          rw [heq]; exact isRecursiveTailPartitioned_singleton [true]
        · have heq : eraseTailSublist 1 [[false, true], [true, false]] = [[]] := by
            rw [eraseTailSublist_cons, eraseTailSublist_cons, eraseTailSublist_nil]
            simp [(by decide : HasTail 1 [false, true]), (by decide : ¬ HasTail 1 [true, false])]
          rw [heq]; exact isRecursiveTailPartitioned_singleton []
      · have hnil : eraseTailSublist u [[false, true], [true, false]] = [] :=
          eraseTailSublist_eq_nil_of_forall_not_hasTail fun w hw htw => by
            have hlen := length_le_of_hasTail htw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> simp at hlen <;> omega
        rw [hnil]; exact isRecursiveTailPartitioned_nil
  have hB0 : IsSameLengthRecursiveTailPartitioned [[false, true], [true, false]] :=
    (isSameLengthRecursiveTailPartitioned_def _).mpr ⟨⟨2, fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl⟩, hB0_rt⟩
  have hB1 : IsSameLengthRecursiveTailPartitioned [[false]] :=
    (isSameLengthRecursiveTailPartitioned_def _).mpr
      ⟨isSameLength_singleton [false], isRecursiveTailPartitioned_singleton [false]⟩
  have hblocks₁ : ∀ B ∈ blocks₁, IsSameLengthRecursiveTailPartitioned B := fun B hB => by
    simp only [blocks₁, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> assumption
  have hblocks₂ : ∀ B ∈ blocks₂, IsSameLengthRecursiveTailPartitioned B := fun B hB =>
    hblocks₁ B (List.mem_reverse.mp hB)
  have hL₁_eq : increasingTailBlockConcat 0 blocks₁ =
      [[false, true, false], [true, false, false], [false, false, true]] := by
    dsimp [blocks₁]
    rw [increasingTailBlockConcat_cons, increasingTailBlockConcat_cons,
      increasingTailBlockConcat_nil, tailWord_zero, tailWord_one]; rfl
  have hL₂_eq : decreasingTailBlockConcat 0 blocks₂ =
      [[false, false, true], [false, true, false], [true, false, false]] := by
    have hb₂ : blocks₂ = [[[false]], [[false, true], [true, false]]] := rfl
    rw [hb₂, decreasingTailBlockConcat_cons, decreasingTailBlockConcat_cons,
      decreasingTailBlockConcat_nil, List.length_singleton, List.length_nil, Nat.add_zero,
      tailWord_one, tailWord_zero]; rfl
  have hmem_wt31 : ∀ w, w ∈ weightWords 3 1 ↔
      w = [false, true, false] ∨ w = [true, false, false] ∨ w = [false, false, true] := by
    intro w; rw [mem_weightWords]; constructor
    · rintro ⟨hlen, hwt⟩
      rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at hwt <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨rfl, by simp⟩
  have hGray₁ : IsHomogeneousGrayCode (weightWords 3 1) (increasingTailBlockConcat 0 blocks₁) := by
    rw [hL₁_eq, isHomogeneousGrayCode_def]; refine ⟨by decide, fun w => ?_, ?_⟩
    · rw [hmem_wt31]; simp [or_comm, or_left_comm]
    · exact List.IsChain.cons_cons ⟨1, 0, by decide, rfl⟩
        (List.IsChain.cons_cons ⟨0, 2, by decide, rfl⟩ (List.IsChain.singleton _))
  have hGray₂ : IsHomogeneousGrayCode (weightWords 3 1) (decreasingTailBlockConcat 0 blocks₂) := by
    rw [hL₂_eq, isHomogeneousGrayCode_def]; refine ⟨by decide, fun w => ?_, ?_⟩
    · rw [hmem_wt31]; simp [or_comm, or_left_comm]
    · exact List.IsChain.cons_cons ⟨2, 1, by decide, rfl⟩
        (List.IsChain.cons_cons ⟨1, 0, by decide, rfl⟩ (List.IsChain.singleton _))
  refine ⟨hblocks₁, hblocks₂, hGray₁, hGray₂, by rw [hL₁_eq, hL₂_eq]; decide, fun w => ?_⟩
  rw [((isHomogeneousGrayCode_def _ _).mp hGray₁).2.1 w,
    ((isHomogeneousGrayCode_def _ _).mp hGray₂).2.1 w]

/-! ## 3. Line 149 Counterexamples (Without Constant Weight) -/

/-- Counterexample showing Definition 2.1 (same length, without constant weight) does not imply
`IsSuffixPartitioned` when words without a tail (`11`) are present. -/
theorem counterexample_tailPartitioned_not_suffixPartitioned :
    let L : List (List Bool) := [[true, true], [false, false], [false, true]]
    (∀ w ∈ L, w.length = 2) ∧
    L.Nodup ∧
    IsSameLengthRecursiveTailPartitioned L ∧
    ¬ IsSuffixPartitioned L := by
  intro L
  have hlen : ∀ w ∈ L, w.length = 2 := fun w hw => by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> rfl
  have hnot11 : ∀ v, ¬ HasTail v [true, true] := fun v h => by
    have hf : false ∈ [true, true] := exists_hasTail_iff.mp ⟨v, h⟩; simp at hf
  have hrt : IsRecursiveTailPartitioned L := by
    rw [isRecursiveTailPartitioned_iff]; refine Or.inr ⟨Or.inl ?_, fun u => ?_⟩
    · intro i j u₁ u₂ hi hj hu₁ hu₂ hlt
      have hi3 : i < 3 := hi; have hj3 : j < 3 := hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact False.elim (hnot11 u₁ hu₁)
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact False.elim (hnot11 u₂ hu₂)
        · have := eq_of_hasTail hu₁ hu₂; omega
        · exact Nat.one_lt_two
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact False.elim (hnot11 u₂ hu₂)
        · have := eq_of_hasTail hu₁ (by decide : HasTail 1 [false, true])
          have := eq_of_hasTail hu₂ (by decide : HasTail 0 [false, false]); omega
        · have := eq_of_hasTail hu₁ hu₂; omega
    · rcases lt_or_ge u 2 with hu2 | hu2
      · rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
        · have heq : eraseTailSublist 0 L = [[false]] := by
            dsimp [L]; rw [eraseTailSublist_cons, eraseTailSublist_cons, eraseTailSublist_cons,
              eraseTailSublist_nil]
            simp [(by decide : ¬ HasTail 0 [true, true]), (by decide : HasTail 0 [false, false]),
              (by decide : ¬ HasTail 0 [false, true])]
          rw [heq]; exact isRecursiveTailPartitioned_singleton [false]
        · have heq : eraseTailSublist 1 L = [[]] := by
            dsimp [L]; rw [eraseTailSublist_cons, eraseTailSublist_cons, eraseTailSublist_cons,
              eraseTailSublist_nil]
            simp [(by decide : ¬ HasTail 1 [true, true]), (by decide : ¬ HasTail 1 [false, false]),
              (by decide : HasTail 1 [false, true])]
          rw [heq]; exact isRecursiveTailPartitioned_singleton []
      · have hnil : eraseTailSublist u L = [] :=
          eraseTailSublist_eq_nil_of_forall_not_hasTail fun w hw htw => by
            have := hlen w hw; have := length_le_of_hasTail htw; omega
        rw [hnil]; exact isRecursiveTailPartitioned_nil
  refine ⟨hlen, by decide, (isSameLengthRecursiveTailPartitioned_def L).mpr ⟨⟨2, hlen⟩, hrt⟩, ?_⟩
  intro hSuff
  exact absurd (hSuff [true] 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide)

/-- Counterexample showing Definition 2.1 does not imply `IsSuffixPartitioned` even when every
word in `L` has a tail and `L` satisfies Equation (2): `[110, 000, 010]`. -/
theorem counterexample_tailPartitioned_all_have_tail_not_suffixPartitioned :
    let L : List (List Bool) := [[true, true, false], [false, false, false], [false, true, false]]
    (∀ w ∈ L, w.length = 3) ∧
    L.Nodup ∧
    (∀ w ∈ L, ∃ v, HasTail v w) ∧
    IsSameLengthRecursiveTailPartitioned L ∧
    (∃ u blocks, blocks ≠ [] ∧ (∀ B ∈ blocks, IsRecursiveTailPartitioned B) ∧
      L = increasingTailBlockConcat u blocks) ∧
    ¬ IsSuffixPartitioned L := by
  intro L
  have hlen : ∀ w ∈ L, w.length = 3 := fun w hw => by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> rfl
  have hhas : ∀ w ∈ L, ∃ v, HasTail v w := fun w hw => by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact ⟨0, by decide⟩
  let B₀ : List (List Bool) := [[true, true], [false, false], [false, true]]
  have hB₀_rt : IsRecursiveTailPartitioned B₀ :=
    ((isSameLengthRecursiveTailPartitioned_def B₀).mp
      counterexample_tailPartitioned_not_suffixPartitioned.2.2.1).2
  have hL_eq : L = increasingTailBlockConcat 0 [B₀] := by
    rw [increasingTailBlockConcat_cons, increasingTailBlockConcat_nil, tailWord_zero]; rfl
  have hblocks : ∀ B ∈ [B₀], IsRecursiveTailPartitioned B := fun B hB => by
    simp only [List.mem_singleton] at hB; exact hB ▸ hB₀_rt
  have hrt : IsRecursiveTailPartitioned L := by
    rw [hL_eq]; exact isRecursiveTailPartitioned_increasingTailBlockConcat 0 [B₀] hblocks
  refine ⟨hlen, by decide, hhas,
    (isSameLengthRecursiveTailPartitioned_def L).mpr ⟨⟨3, hlen⟩, hrt⟩,
    ⟨0, [B₀], List.cons_ne_nil _ _, hblocks, hL_eq⟩, ?_⟩
  intro hSuff
  exact absurd (hSuff [true, false] 0 1 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide)

end Papers.arxiv_2406_16405
