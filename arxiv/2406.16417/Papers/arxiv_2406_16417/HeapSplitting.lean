module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.DimerHeaps

/-!
# General Lattice Animals and Cartier–Foata Heap Splitting

Formalizes the mapping from general square lattice animals to connected heaps of dimers,
Cartier–Foata trace equivalence for `dropOnTop`, upper cones in heaps, and the decomposition of a
strict connected heap into its rightmost pyramidal factor and upper sub-heap (`arXiv:2406.16417v2`,
Definition 11 and Section 1.3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16417

open Combinatorics.Grid

/-! ### Dropping Onto a Heap and Cartier–Foata Trace Equivalence -/

/-- Drop a list of dimer columns sequentially onto an existing heap `H`. -/
def dropOnTop (H : Finset (ℤ × ℕ)) (xs : List ℤ) : Finset (ℤ × ℕ) := xs.foldl dropOneDimer H
theorem dropOnTop_def (H : Finset (ℤ × ℕ)) (xs : List ℤ) :
    dropOnTop H xs = xs.foldl dropOneDimer H := by rfl
@[simp, grind =] theorem dropOnTop_empty (xs : List ℤ) : dropOnTop ∅ xs = dropDimers xs := by
  rw [dropOnTop_def, dropDimers_def]
@[simp, grind =] theorem dropOnTop_nil (H : Finset (ℤ × ℕ)) : dropOnTop H [] = H := by rfl
@[simp, grind =] theorem dropOnTop_cons (H : Finset (ℤ × ℕ)) (x : ℤ) (xs : List ℤ) :
    dropOnTop H (x :: xs) = dropOnTop (dropOneDimer H x) xs := by rfl
@[simp, grind =] theorem dropOnTop_append (H : Finset (ℤ × ℕ)) (xs ys : List ℤ) :
    dropOnTop H (xs ++ ys) = dropOnTop (dropOnTop H xs) ys := by
  simp [dropOnTop_def, List.foldl_append]
@[simp, grind =] theorem dropOnTop_card (H : Finset (ℤ × ℕ)) (xs : List ℤ) :
    (dropOnTop H xs).card = H.card + xs.length := by
  induction xs generalizing H with | nil => simp | cons x xs ih => simp [ih]; omega

theorem subset_dropOneDimer (H : Finset (ℤ × ℕ)) (x : ℤ) : H ⊆ dropOneDimer H x := by
  intro p hp; exact mem_dropOneDimer.mpr (Or.inr hp)

theorem subset_dropOnTop (H : Finset (ℤ × ℕ)) (xs : List ℤ) : H ⊆ dropOnTop H xs := by
  induction xs generalizing H with
  | nil => exact Finset.Subset.rfl
  | cons x xs ih => exact (subset_dropOneDimer H x).trans (ih (dropOneDimer H x))

theorem heapCols_dropOneDimer (H : Finset (ℤ × ℕ)) (x : ℤ) :
    heapCols (dropOneDimer H x) = insert x (heapCols H) := by
  ext z; simp only [mem_heapCols, mem_dropOneDimer, Finset.mem_insert, Prod.mk.injEq]
  exact ⟨fun ⟨y, h⟩ ↦ h.elim (fun ⟨hx, _⟩ ↦ Or.inl hx) fun hH ↦ Or.inr ⟨y, hH⟩,
    fun h ↦ h.elim (fun hx ↦ ⟨dropHeight H x, Or.inl ⟨hx, rfl⟩⟩) fun ⟨y, hH⟩ ↦ ⟨y, Or.inr hH⟩⟩

theorem heapCols_dropOnTop (H : Finset (ℤ × ℕ)) (xs : List ℤ) :
    heapCols (dropOnTop H xs) = heapCols H ∪ xs.toFinset := by
  induction xs generalizing H with
  | nil => simp
  | cons x xs ih => rw [dropOnTop_cons, ih, heapCols_dropOneDimer, List.toFinset_cons]; ext z; simp

@[simp] theorem heapCols_dropDimers (xs : List ℤ) : heapCols (dropDimers xs) = xs.toFinset := by
  rw [← dropOnTop_empty, heapCols_dropOnTop, heapCols_empty, Finset.empty_union]

theorem IsDimerHeap.dropOnTop {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) (xs : List ℤ) :
    IsDimerHeap (Papers.arxiv_2406_16417.dropOnTop H xs) := by
  induction xs generalizing H with
  | nil => exact hH | cons x xs ih => rw [dropOnTop_cons]; exact ih (hH.dropOneDimer x)

private theorem dropOnTop_dropOneDimer_comm {x : ℤ} {ys : List ℤ}
    (h : ∀ y ∈ ys, 2 ≤ (x - y).natAbs) (H : Finset (ℤ × ℕ)) :
    dropOnTop (dropOneDimer H x) ys = dropOneDimer (dropOnTop H ys) x := by
  induction ys generalizing H with
  | nil => rfl
  | cons y ys ih =>
    rw [dropOnTop_cons, dropOnTop_cons, dropOneDimer_comm (h y (List.mem_cons_self ..)),
      ih fun z hz ↦ h z (List.mem_cons_of_mem y hz)]

private theorem dropOnTop_partition {α : Type*} (col : α → ℤ) (P : α → Bool) :
    ∀ (l : List α), (l.Pairwise fun a b ↦ P a = true → P b = false → 2 ≤ (col a - col b).natAbs) →
      ∀ H : Finset (ℤ × ℕ), dropOnTop H (l.map col) =
        dropOnTop (dropOnTop H ((l.filter fun a ↦ !P a).map col)) ((l.filter P).map col)
  | [], _, H => by simp
  | a :: l, hp, H => by
    rw [List.pairwise_cons] at hp; cases hPa : P a
    · simp only [List.map_cons, dropOnTop_cons, List.filter_cons, hPa, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
      exact dropOnTop_partition col P l hp.2 (dropOneDimer H (col a))
    · simp only [List.map_cons, dropOnTop_cons, List.filter_cons, hPa, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [dropOnTop_partition col P l hp.2 (dropOneDimer H (col a)), dropOnTop_dropOneDimer_comm]
      intro y hy; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hbl, hPb⟩ := List.mem_filter.mp hb
      exact hp.1 b hbl hPa ((Bool.not_eq_true' _).mp hPb)

private theorem filter_eq_singleton_of_nodup {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → a ∈ l → l.filter (fun p ↦ !decide (p ≠ a)) = [a]
  | [], _, ha => absurd ha List.not_mem_nil
  | b :: l, hnod, ha => by
    rw [List.nodup_cons] at hnod; rw [List.filter_cons]
    by_cases hba : b = a
    · subst hba
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte,
        List.cons.injEq, true_and]
      exact List.filter_eq_nil_iff.mpr fun p hp ↦ by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
        exact fun h ↦ hnod.1 (h ▸ hp)
    · simp only [ne_eq, hba, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact filter_eq_singleton_of_nodup hnod.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hba))

theorem dropOnTop_eq_of_relOrder {α : Type*} (col : α → ℤ) (ht : α → ℤ) :
    ∀ {l₂ l₁ : List α}, l₁.Nodup → l₂.Nodup → (∀ p, p ∈ l₁ ↔ p ∈ l₂) →
      (l₁.Pairwise fun p q ↦ (col p - col q).natAbs ≤ 1 → ht p < ht q) →
      (l₂.Pairwise fun p q ↦ (col p - col q).natAbs ≤ 1 → ht p < ht q) →
      ∀ P : Finset (ℤ × ℕ), dropOnTop P (l₁.map col) = dropOnTop P (l₂.map col)
  | [], l₁, _, _, hmem, _, _, P => by
    have : l₁ = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp ↦ by simp [hmem p] at hp
    simp [this]
  | a :: l₂, l₁, hn₁, hn₂, hmem, hp₁, hp₂, P => by
    classical
    rw [List.nodup_cons] at hn₂; rw [List.pairwise_cons] at hp₂
    have ha₁ : a ∈ l₁ := (hmem a).mpr (List.mem_cons_self ..)
    have hpart := dropOnTop_partition col (fun p ↦ decide (p ≠ a)) l₁ (by
      refine hp₁.imp_of_mem fun {p q} hp_mem _ hpq hpa hqa ↦ ?_
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at hpa hqa; subst hqa
      have hp₂' : p ∈ l₂ := (List.mem_cons.mp ((hmem p).mp hp_mem)).resolve_left hpa
      by_contra hlt; have h1 := hpq (by omega); have h2 := hp₂.1 p hp₂' (by omega); omega) P
    rw [hpart, filter_eq_singleton_of_nodup hn₁ ha₁, List.map_singleton, dropOnTop_cons,
      dropOnTop_nil, List.map_cons, dropOnTop_cons]
    refine dropOnTop_eq_of_relOrder col ht (hn₁.filter _) hn₂.2 (fun p ↦ ?_)
      (hp₁.filter _) hp₂.2 (dropOneDimer P (col a))
    simp only [List.mem_filter, decide_eq_true_eq, hmem, List.mem_cons]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hp ↦ ⟨Or.inr hp, fun h ↦ hn₂.1 (h ▸ hp)⟩⟩

private theorem traceDropRec_spec (xs : List ℤ) :
    let l := (xs.foldl (fun (st : Finset (ℤ × ℕ) × List (ℤ × ℕ)) x ↦
      (dropOneDimer st.1 x, st.2 ++ [(x, dropHeight st.1 x)])) (∅, [])).2
    l.map Prod.fst = xs ∧ l.Nodup ∧ (∀ p, p ∈ l ↔ p ∈ dropDimers xs) ∧
      l.Pairwise (fun p q ↦ (p.1 - q.1).natAbs ≤ 1 → (p.2 : ℤ) < (q.2 : ℤ)) := by
  have hfst : ∀ ys : List ℤ, (ys.foldl (fun (st : Finset (ℤ × ℕ) × List (ℤ × ℕ)) x ↦
      (dropOneDimer st.1 x, st.2 ++ [(x, dropHeight st.1 x)])) (∅, [])).1 = dropDimers ys := by
    intro ys; induction ys using List.reverseRecOn with
    | nil => simp | append_singleton ys y ih => simp [List.foldl_append, ih]
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    obtain ⟨hmap, hnod, hmem, hpair⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hfst xs]
    refine ⟨by simp [hmap], List.nodup_append.mpr ⟨hnod, List.nodup_singleton _, fun p hp q hq heq ↦
      notMem_dropHeight (dropDimers xs) x
        (by rw [← List.mem_singleton.mp hq, ← heq]; exact (hmem p).mp hp)⟩,
      fun p ↦ by simp [hmem, or_comm], List.pairwise_append.mpr ⟨hpair, List.pairwise_singleton _ _,
        fun p hp q hq hx ↦ by
          rw [List.mem_singleton.mp hq] at hx ⊢; dsimp at hx ⊢
          have := le_dropHeight_of_mem ((hmem p).mp hp) (x := x) (by omega); omega⟩⟩

/-- Layer-by-layer sorted list of dimers `(x, y)` in a heap `H`. -/
def heapSortedPairs (H : Finset (ℤ × ℕ)) : List (ℤ × ℕ) :=
  (List.range (H.sup fun p ↦ p.2 + 1)).flatMap fun y ↦
    (heapLayerCols H y).map fun x ↦ (x, y)
theorem heapSortedPairs_def (H : Finset (ℤ × ℕ)) :
    heapSortedPairs H = (List.range (H.sup fun p ↦ p.2 + 1)).flatMap fun y ↦
      (heapLayerCols H y).map fun x ↦ (x, y) := by rfl

theorem heapSortedPairs_pairwise_le (K : Finset (ℤ × ℕ)) :
    (heapSortedPairs K).Pairwise (fun p q ↦ p.2 ≤ q.2) := by
  rw [heapSortedPairs_def, List.pairwise_flatMap]
  have hrng : (List.range (K.sup fun p ↦ p.2 + 1)).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [hij]
  refine ⟨fun y _ ↦ List.pairwise_map.mpr
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl), hrng.imp fun hlt a ha b hb ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  exact Nat.le_of_lt hlt

theorem heapSortedPairs_subset_spec {H K : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) (hK : K ⊆ H) :
    (heapSortedPairs K).map Prod.fst = heapSortedCols K ∧ (heapSortedPairs K).Nodup ∧
      (∀ p, p ∈ heapSortedPairs K ↔ p ∈ K) ∧
      (heapSortedPairs K).Pairwise (fun p q ↦ (p.1 - q.1).natAbs ≤ 1 → (p.2 : ℤ) < (q.2 : ℤ)) := by
  have hmap : (heapSortedPairs K).map Prod.fst = heapSortedCols K := by
    rw [heapSortedPairs_def, heapSortedCols_def, List.map_flatMap]; congr 1; ext y
    simp [Function.comp_def]
  have hnod : (heapSortedPairs K).Nodup := by
    rw [heapSortedPairs_def, List.nodup_flatMap]
    refine ⟨fun y _ ↦ ?_, List.nodup_range.pairwise_of_forall_ne fun y₁ _ y₂ _ hne p h1 h2 ↦ ?_⟩
    · rw [heapLayerCols_def]; exact (Finset.sort_nodup _ _).map fun _ _ h ↦ by injection h
    · obtain ⟨_, _, e1⟩ := List.mem_map.mp h1; obtain ⟨_, _, e2⟩ := List.mem_map.mp h2
      exact hne ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
  have hmem : ∀ p, p ∈ heapSortedPairs K ↔ p ∈ K := fun ⟨x, y⟩ ↦ by
    simp only [heapSortedPairs_def, List.mem_flatMap, List.mem_range, List.mem_map,
      heapLayerCols_def, Finset.mem_sort, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, _, ⟨⟨_, _⟩, ⟨hxy, rfl⟩, rfl⟩, rfl, rfl⟩ ↦ hxy, fun hxy ↦
      ⟨y, Nat.lt_of_lt_of_le (Nat.lt_succ_self y)
        (Finset.le_sup (f := fun p : ℤ × ℕ ↦ p.2 + 1) hxy),
        x, ⟨(x, y), ⟨hxy, rfl⟩, rfl⟩, rfl, rfl⟩⟩
  have hpair : (heapSortedPairs K).Pairwise
      (fun p q ↦ (p.1 - q.1).natAbs ≤ 1 → (p.2 : ℤ) < (q.2 : ℤ)) := by
    rw [heapSortedPairs_def, List.pairwise_flatMap]
    have hrng : (List.range (K.sup fun p ↦ p.2 + 1)).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [hij]
    refine ⟨fun y _ ↦ ?_, hrng.imp fun hlt a ha b hb _ ↦ ?_⟩
    · rw [List.pairwise_map, heapLayerCols_def]
      have hnd : (((K.filter fun p ↦ p.2 = y).image Prod.fst).sort (· ≤ ·)).Pairwise (· ≠ ·) :=
        Finset.sort_nodup _ _
      refine hnd.imp_of_mem fun {x₁ x₂} h1 h2 hne hle ↦ ?_
      rw [Finset.mem_sort, Finset.mem_image] at h1 h2
      obtain ⟨⟨_, _⟩, h1', rfl⟩ := h1; obtain ⟨⟨_, _⟩, h2', rfl⟩ := h2
      obtain ⟨h1K, rfl⟩ := Finset.mem_filter.mp h1'; obtain ⟨h2K, hy2⟩ := Finset.mem_filter.mp h2'
      have := (isDimerHeap_iff.mp hH).1 _ (hK h1K) _ (hK h2K)
        (fun h ↦ hne (Prod.mk.inj h).1) hy2.symm
      dsimp at hle this; omega
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact_mod_cast hlt
  exact ⟨hmap, hnod, hmem, hpair⟩

theorem dropOnTop_eq_dropOnTop_heapSortedCols (P : Finset (ℤ × ℕ)) (xs : List ℤ) :
    dropOnTop P xs = dropOnTop P (heapSortedCols (dropDimers xs)) := by
  obtain ⟨hmap₁, hnod₁, hmem₁, hpair₁⟩ := traceDropRec_spec xs
  obtain ⟨hmap₂, hnod₂, hmem₂, hpair₂⟩ :=
    heapSortedPairs_subset_spec (isDimerHeap_dropDimers xs) Finset.Subset.rfl
  have h := dropOnTop_eq_of_relOrder Prod.fst (fun p : ℤ × ℕ ↦ (p.2 : ℤ)) hnod₁ hnod₂
    (fun p ↦ (hmem₁ p).trans (hmem₂ p).symm) hpair₁ hpair₂ P
  rw [hmap₁, hmap₂] at h; exact h

theorem length_heapSortedCols_of_isDimerHeap {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) :
    (heapSortedCols H).length = H.card := by
  rw [← dropDimers_card (heapSortedCols H), dropDimers_sorted_eq_self hH]

theorem toFinset_heapSortedCols_of_isDimerHeap {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) :
    (heapSortedCols H).toFinset = heapCols H := by
  rw [← heapCols_dropDimers, dropDimers_sorted_eq_self hH]

private theorem list_pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℤ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by simp [← hmem x] at hx).symm
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exfalso; exact List.not_mem_nil ((hmem a).mp (List.mem_cons_self ..))
    | cons b l₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · rcases List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..)) with rfl | hal₂
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans hlt (h₂.1 a hal₂)) (lt_irrefl _)
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..)) with rfl | hbl₁
          · exact absurd hgt (lt_irrefl _)
          · exact absurd (lt_trans hgt (h₁.1 b hbl₁)) (lt_irrefl _)
      subst hab; congr 1
      refine ih h₁.2 h₂.2 fun x ↦ ?_
      have hne1 : ∀ y ∈ l₁, y ≠ a := fun y hy h ↦ lt_irrefl a (h ▸ h₁.1 y hy)
      have hne2 : ∀ y ∈ l₂, y ≠ a := fun y hy h ↦ lt_irrefl a (h ▸ h₂.1 y hy)
      exact ⟨fun hx ↦ (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
          (hne1 x hx),
        fun hx ↦ (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
          (hne2 x hx)⟩

theorem sort_image_add (S : Finset ℤ) (c : ℤ) :
    (S.image (· + c)).sort (· ≤ ·) = (S.sort (· ≤ ·)).map (· + c) := by
  have hlt : ∀ T : Finset ℤ, (T.sort (· ≤ ·)).Pairwise (· < ·) := fun T ↦
    ((Finset.pairwise_sort T (· ≤ ·)).and (Finset.sort_nodup T (· ≤ ·))).imp
      fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  refine list_pairwise_lt_eq_of_mem_iff (hlt _)
    (List.pairwise_map.mpr ((hlt S).imp fun h ↦ by omega)) fun x ↦ ?_
  simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]

theorem max'_image_add (S : Finset ℤ) (hS : S.Nonempty) (c : ℤ) :
    (S.image (· + c)).max' (hS.image (· + c)) = S.max' hS + c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image (· + c)) _)
    have := Finset.le_max' S x hx; omega
  · exact Finset.le_max' (S.image (· + c)) _
      (Finset.mem_image.mpr ⟨S.max' hS, Finset.max'_mem S hS, rfl⟩)

theorem min'_image_add (S : Finset ℤ) (hS : S.Nonempty) (c : ℤ) :
    (S.image (· + c)).min' (hS.image (· + c)) = S.min' hS + c := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le (S.image (· + c)) _
      (Finset.mem_image.mpr ⟨S.min' hS, Finset.min'_mem S hS, rfl⟩)
  · obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image (· + c)) _)
    have := Finset.min'_le S x hx; omega

/-! ### Translation Equivariance for Heap Operations -/

theorem heapCols_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    heapCols (translateHeap c H) = (heapCols H).image (· + c) := by
  ext x; simp only [mem_heapCols, mem_translateHeap, Finset.mem_image]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨x - c, ⟨y, hy⟩, by omega⟩,
    fun ⟨z, ⟨y, hy⟩, hzx⟩ ↦ ⟨y, by rwa [show x - c = z by omega]⟩⟩

theorem heapWidth_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    heapWidth (translateHeap c H) = heapWidth H := by
  rw [heapWidth_def, heapCols_translateHeap,
    Finset.card_image_of_injective _ (add_left_injective c), heapWidth_def]

theorem minimalDimers_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    minimalDimers (translateHeap c H) = translateHeap c (minimalDimers H) := by
  ext ⟨x, y⟩; simp [mem_minimalDimers, mem_translateHeap]

theorem minimalCols_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    minimalCols (translateHeap c H) = (minimalCols H).image (· + c) := by
  ext x; simp only [mem_minimalCols, mem_translateHeap, Finset.mem_image]
  exact ⟨fun h ↦ ⟨x - c, h, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by rwa [show x - c = y by omega]⟩

theorem isStrictHeap_translateHeap_iff (c : ℤ) (H : Finset (ℤ × ℕ)) :
    IsStrictHeap (translateHeap c H) ↔ IsStrictHeap H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := isStrictHeap_iff.mpr ⟨isDimerHeap_translateHoriz (-c) h.isDimerHeap, fun p hp hup ↦
      (isStrictHeap_iff.mp h).2 (p.1 + c, p.2) (by simpa [mem_translateHeap] using hp)
        (by simpa [mem_translateHeap] using hup)⟩
    simpa [translateHeap_translateHeap] using this
  · refine isStrictHeap_iff.mpr ⟨isDimerHeap_translateHoriz c h.isDimerHeap, fun p hp hup ↦ ?_⟩
    exact (isStrictHeap_iff.mp h).2 (p.1 - c, p.2) (mem_translateHeap.mp hp)
      (by simpa using mem_translateHeap.mp hup)

theorem isConnectedHeap_translateHeap_iff (c : ℤ) (H : Finset (ℤ × ℕ)) :
    IsConnectedHeap (translateHeap c H) ↔ IsConnectedHeap H := by
  rw [isConnectedHeap_iff_icc, isConnectedHeap_iff_icc, heapCols_translateHeap]
  constructor
  · rintro ⟨hH, a, b, hab, hcols⟩
    refine ⟨by simpa [translateHeap_translateHeap] using isDimerHeap_translateHoriz (-c) hH,
      a - c, b - c, by omega, ?_⟩
    ext x; have h := Finset.ext_iff.mp hcols (x + c)
    simp only [Finset.mem_image, Finset.mem_Icc] at h ⊢
    constructor
    · intro hx; exact (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩) (h.mp ⟨x, hx, rfl⟩)
    · rintro ⟨h1, h2⟩; obtain ⟨y, hy, hyx⟩ := h.mpr ⟨by omega, by omega⟩
      rwa [show x = y by omega]
  · rintro ⟨hH, a, b, hab, hcols⟩
    refine ⟨isDimerHeap_translateHoriz c hH, a + c, b + c, by omega, ?_⟩
    ext x; simp only [Finset.mem_image, Finset.mem_Icc, hcols]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨x - c, ⟨by omega, by omega⟩,
      by omega⟩⟩

theorem isPyramid_translateHeap_iff (c : ℤ) (H : Finset (ℤ × ℕ)) :
    IsPyramid (translateHeap c H) ↔ IsPyramid H := by
  rw [isPyramid_iff, isPyramid_iff, minimalDimers_translateHeap, card_translateHeap]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ by simpa [translateHeap_translateHeap] using isDimerHeap_translateHoriz (-c) h,
     fun h ↦ isDimerHeap_translateHoriz c h⟩

theorem rightWidth_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    rightWidth (translateHeap c H) = rightWidth H := by
  rw [rightWidth_def, rightWidth_def]
  by_cases hne : (minimalCols H).Nonempty
  · have htne : (minimalCols (translateHeap c H)).Nonempty := by
      rw [minimalCols_translateHeap]; exact hne.image _
    simp only [htne, hne, ↓reduceDIte]
    have hmax : (minimalCols (translateHeap c H)).max' htne = (minimalCols H).max' hne + c := by
      generalize htne = hp; simp_rw [minimalCols_translateHeap]
      exact max'_image_add (minimalCols H) hne c
    rw [hmax, heapCols_translateHeap]
    have himg : ((heapCols H).image (· + c)).filter (fun x ↦ (minimalCols H).max' hne + c < x) =
        ((heapCols H).filter fun x ↦ (minimalCols H).max' hne < x).image (· + c) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨y, hy, hyx⟩, hlt⟩ ↦ ⟨y, ⟨hy, by omega⟩, hyx⟩,
        fun ⟨y, ⟨hy, hlt⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, by omega⟩⟩
    rw [himg, Finset.card_image_of_injective _ (add_left_injective c)]
  · have htne : ¬(minimalCols (translateHeap c H)).Nonempty := fun h ↦
      hne (by rw [minimalCols_translateHeap, Finset.image_nonempty] at h; exact h)
    simp [hne, htne]

theorem leftWidth_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    leftWidth (translateHeap c H) = leftWidth H := by
  rw [leftWidth_def, leftWidth_def]
  by_cases hne : (minimalCols H).Nonempty
  · have htne : (minimalCols (translateHeap c H)).Nonempty := by
      rw [minimalCols_translateHeap]; exact hne.image _
    simp only [htne, hne, ↓reduceDIte]
    have hmin : (minimalCols (translateHeap c H)).min' htne = (minimalCols H).min' hne + c := by
      generalize htne = hp; simp_rw [minimalCols_translateHeap]
      exact min'_image_add (minimalCols H) hne c
    rw [hmin, heapCols_translateHeap]
    have himg : ((heapCols H).image (· + c)).filter (fun x ↦ x < (minimalCols H).min' hne + c) =
        ((heapCols H).filter fun x ↦ x < (minimalCols H).min' hne).image (· + c) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨y, hy, hyx⟩, hlt⟩ ↦ ⟨y, ⟨hy, by omega⟩, hyx⟩,
        fun ⟨y, ⟨hy, hlt⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, by omega⟩⟩
    rw [himg, Finset.card_image_of_injective _ (add_left_injective c)]
  · have htne : ¬(minimalCols (translateHeap c H)).Nonempty := fun h ↦
      hne (by rw [minimalCols_translateHeap, Finset.image_nonempty] at h; exact h)
    simp [hne, htne]

theorem heapLayerCols_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) (y : ℕ) :
    heapLayerCols (translateHeap c H) y = (heapLayerCols H y).map (· + c) := by
  rw [heapLayerCols_def, heapLayerCols_def, ← sort_image_add]
  congr 1; ext x
  simp only [Finset.mem_image, Finset.mem_filter, mem_translateHeap]
  exact ⟨fun ⟨⟨a, b⟩, ⟨hab, hby⟩, hax⟩ ↦
      ⟨a - c, ⟨(a - c, b), ⟨hab, hby⟩, rfl⟩, by dsimp at *; omega⟩,
    fun ⟨z, ⟨⟨a, b⟩, ⟨hab, hby⟩, haz⟩, hzx⟩ ↦
      ⟨(a + c, b), ⟨by simpa using hab, hby⟩, by dsimp at *; omega⟩⟩

theorem heapSortedCols_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    heapSortedCols (translateHeap c H) = (heapSortedCols H).map (· + c) := by
  have hsup : ((translateHeap c H).sup fun p ↦ p.2 + 1) = H.sup fun p ↦ p.2 + 1 := by
    refine le_antisymm
      (Finset.sup_le fun p hp ↦ by
        simpa using Finset.le_sup (f := fun q : ℤ × ℕ ↦ q.2 + 1) (mem_translateHeap.mp hp))
      (Finset.sup_le fun p hp ↦ by
        simpa using Finset.le_sup (f := fun q : ℤ × ℕ ↦ q.2 + 1) (b := (p.1 + c, p.2))
          (mem_translateHeap.mpr (by simpa using hp)))
  rw [heapSortedCols_def, heapSortedCols_def, hsup, List.map_flatMap]
  exact List.flatMap_congr fun y _ ↦ heapLayerCols_translateHeap c H y

/-! ### General Lattice Animals to Connected Heaps -/

/-- Distinct diagonal levels $p_1 + p_2$ occupied by $A$, sorted in ascending order. -/
def diagLevels (A : Finset (ℤ × ℤ)) : List ℤ := (A.image fun p ↦ p.1 + p.2).sort (· ≤ ·)
theorem diagLevels_def (A : Finset (ℤ × ℤ)) :
    diagLevels A = (A.image fun p ↦ p.1 + p.2).sort (· ≤ ·) := by rfl

/-- Dimer columns $p_1 - p_2$ on diagonal $p_1 + p_2 = d$, sorted in ascending order. -/
def diagLayerCols (A : Finset (ℤ × ℤ)) (d : ℤ) : List ℤ :=
  ((A.filter fun p ↦ p.1 + p.2 = d).image fun p ↦ p.1 - p.2).sort (· ≤ ·)
theorem diagLayerCols_def (A : Finset (ℤ × ℤ)) (d : ℤ) :
    diagLayerCols A d =
      ((A.filter fun p ↦ p.1 + p.2 = d).image fun p ↦ p.1 - p.2).sort (· ≤ ·) := by rfl

/-- Sequence of dimer columns $p_1 - p_2$ of $A$ ordered by ascending diagonal $p_1 + p_2$. -/
def animalSortedCols (A : Finset (ℤ × ℤ)) : List ℤ := (diagLevels A).flatMap (diagLayerCols A)
theorem animalSortedCols_def (A : Finset (ℤ × ℤ)) :
    animalSortedCols A = (diagLevels A).flatMap (diagLayerCols A) := by rfl

/-- Raw dimer heap obtained by rotating $A$ by $45^\circ$ CCW and dropping its dimers. -/
def animalToHeapRaw (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℕ) := dropDimers (animalSortedCols A)
theorem animalToHeapRaw_def (A : Finset (ℤ × ℤ)) :
    animalToHeapRaw A = dropDimers (animalSortedCols A) := by rfl

private def animalSortedPairs (A : Finset (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (diagLevels A).flatMap fun d ↦ (diagLayerCols A d).map fun x ↦ ((d + x) / 2, (d - x) / 2)

private theorem animalSortedPairs_spec (A : Finset (ℤ × ℤ)) :
    ((animalSortedPairs A).map fun p ↦ p.1 - p.2) = animalSortedCols A ∧
      (animalSortedPairs A).Nodup ∧ (∀ p, p ∈ animalSortedPairs A ↔ p ∈ A) ∧
      (animalSortedPairs A).Pairwise (fun p q ↦ p.1 + p.2 ≤ q.1 + q.2) ∧
      (animalSortedPairs A).Pairwise
        (fun p q ↦ ((p.1 - p.2) - (q.1 - q.2)).natAbs ≤ 1 → p.1 + p.2 < q.1 + q.2) := by
  have hmem_col : ∀ d x, x ∈ diagLayerCols A d →
      ((d + x) / 2, (d - x) / 2) ∈ A ∧ ((d + x) / 2) + ((d - x) / 2) = d ∧
        ((d + x) / 2) - ((d - x) / 2) = x := by
    intro d x hx; rw [diagLayerCols_def, Finset.mem_sort, Finset.mem_image] at hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx; obtain ⟨hA, hd⟩ := Finset.mem_filter.mp hij
    have h1 : (d + (i - j)) / 2 = i := by omega
    have h2 : (d - (i - j)) / 2 = j := by omega
    rw [h1, h2]; exact ⟨hA, hd, rfl⟩
  have hmap : ((animalSortedPairs A).map fun p ↦ p.1 - p.2) = animalSortedCols A := by
    rw [animalSortedPairs, animalSortedCols_def, List.map_flatMap]
    refine List.flatMap_congr fun d _ ↦ ?_
    rw [List.map_map]; conv_rhs => rw [← List.map_id (diagLayerCols A d)]
    exact List.map_congr_left fun x hx ↦ (hmem_col d x hx).2.2
  have hnod : (animalSortedPairs A).Nodup := by
    rw [animalSortedPairs, List.nodup_flatMap]
    refine ⟨fun d _ ↦ (Finset.sort_nodup _ _).map_on fun x₁ h1 x₂ h2 heq ↦ ?_,
      (Finset.sort_nodup _ _).pairwise_of_forall_ne fun d₁ _ d₂ _ hne p h1 h2 ↦ ?_⟩
    · have e1 := (hmem_col d x₁ h1).2.2; have e2 := (hmem_col d x₂ h2).2.2
      rw [← e1, ← e2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
    · obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp h1; obtain ⟨x₂, hx₂, heq⟩ := List.mem_map.mp h2
      have := (hmem_col d₁ x₁ hx₁).2.1; have := (hmem_col d₂ x₂ hx₂).2.1
      rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2] at this; exact hne (by omega)
  have hmem : ∀ p, p ∈ animalSortedPairs A ↔ p ∈ A := fun ⟨i, j⟩ ↦ by
    simp only [animalSortedPairs, List.mem_flatMap, List.mem_map]
    refine ⟨fun ⟨d, _, x, hx, heq⟩ ↦ heq ▸ (hmem_col d x hx).1, fun hij ↦
      ⟨i + j, by rw [diagLevels_def, Finset.mem_sort]; exact Finset.mem_image_of_mem _ hij,
        i - j, by rw [diagLayerCols_def, Finset.mem_sort, Finset.mem_image]
                  exact ⟨(i, j), Finset.mem_filter.mpr ⟨hij, rfl⟩, rfl⟩,
        Prod.ext (by omega) (by omega)⟩⟩
  have hpair : (animalSortedPairs A).Pairwise (fun p q ↦ p.1 + p.2 ≤ q.1 + q.2) := by
    rw [animalSortedPairs, List.pairwise_flatMap]
    refine ⟨fun d _ ↦ List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ ?_),
      (Finset.pairwise_sort _ _).imp fun hle a ha b hb ↦ ?_⟩
    · rw [(hmem_col d _ (List.getElem_mem hi)).2.1, (hmem_col d _ (List.getElem_mem hj)).2.1]
    · obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp ha; obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hb
      rw [(hmem_col _ _ hx₁).2.1, (hmem_col _ _ hx₂).2.1]; exact hle
  have hstrict : (animalSortedPairs A).Pairwise
      (fun p q ↦ ((p.1 - p.2) - (q.1 - q.2)).natAbs ≤ 1 → p.1 + p.2 < q.1 + q.2) :=
    (hpair.and hnod).imp fun ⟨hle, hne⟩ habs ↦ by
      rcases lt_or_eq_of_le hle with hlt | heq; · exact hlt
      exfalso; exact hne (Prod.ext (by omega) (by omega))
  exact ⟨hmap, hnod, hmem, hpair, hstrict⟩

theorem isDimerHeap_animalToHeapRaw (A : Finset (ℤ × ℤ)) : IsDimerHeap (animalToHeapRaw A) :=
  isDimerHeap_dropDimers (animalSortedCols A)

theorem card_animalToHeapRaw (A : Finset (ℤ × ℤ)) : (animalToHeapRaw A).card = A.card := by
  obtain ⟨hmap, hnod, hmem, _, _⟩ := animalSortedPairs_spec A
  rw [animalToHeapRaw_def, dropDimers_card, ← hmap, List.length_map,
    ← List.toFinset_card_of_nodup hnod]
  congr 1; ext p; simp [hmem]

theorem heapCols_animalToHeapRaw (A : Finset (ℤ × ℤ)) :
    heapCols (animalToHeapRaw A) = A.image fun p ↦ p.1 - p.2 := by
  obtain ⟨hmap, _, hmem, _, _⟩ := animalSortedPairs_spec A
  rw [animalToHeapRaw_def, heapCols_dropDimers, ← hmap]; ext x; simp [hmem]

theorem animalToHeapRaw_translateAnimal (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    animalToHeapRaw (translateAnimal t A) = translateHeap (t.1 - t.2) (animalToHeapRaw A) := by
  have hdiag : diagLevels (translateAnimal t A) = (diagLevels A).map (· + (t.1 + t.2)) := by
    rw [diagLevels_def, diagLevels_def, ← sort_image_add]; congr 1; ext d
    simp only [Finset.mem_image, mem_translateAnimal]
    exact ⟨fun ⟨v, hv, hd⟩ ↦ ⟨(v - t).1 + (v - t).2, ⟨v - t, hv, rfl⟩, by simp; omega⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hd⟩ ↦ ⟨u + t, by simpa using hu, by simp; omega⟩⟩
  have hlayer : ∀ d : ℤ, diagLayerCols (translateAnimal t A) (d + (t.1 + t.2)) =
      (diagLayerCols A d).map (· + (t.1 - t.2)) := fun d ↦ by
    rw [diagLayerCols_def, diagLayerCols_def, ← sort_image_add]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_filter, mem_translateAnimal]
    exact ⟨fun ⟨v, ⟨hv, hvd⟩, hvx⟩ ↦ ⟨(v - t).1 - (v - t).2,
        ⟨v - t, ⟨hv, by simp at *; omega⟩, rfl⟩, by simp at *; omega⟩,
      fun ⟨_, ⟨u, ⟨hu, hud⟩, rfl⟩, hux⟩ ↦
        ⟨u + t, ⟨by simpa using hu, by simp; omega⟩, by simp; omega⟩⟩
  have hcols : animalSortedCols (translateAnimal t A) =
      (animalSortedCols A).map (· + (t.1 - t.2)) := by
    rw [animalSortedCols_def, animalSortedCols_def, hdiag, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun d _ ↦ hlayer d
  rw [animalToHeapRaw_def, hcols, dropDimers_map_add, animalToHeapRaw_def]

private theorem walk_diff_interval {A : Finset (ℤ × ℤ)} {u v : A}
    (p : (polyominoGraph A).Walk u v) :
    ∀ z : ℤ, min (u.1.1 - u.1.2) (v.1.1 - v.1.2) ≤ z →
      z ≤ max (u.1.1 - u.1.2) (v.1.1 - v.1.2) → z ∈ A.image fun w ↦ w.1 - w.2 := by
  induction p with
  | @nil a => intro z h1 h2; obtain rfl : z = a.1.1 - a.1.2 := by omega
              exact Finset.mem_image_of_mem _ a.2
  | @cons a b c hadj p ih =>
    intro z h1 h2; by_cases hza : z = a.1.1 - a.1.2
    · exact hza ▸ Finset.mem_image_of_mem _ a.2
    · rw [polyominoGraph_adj, gridGraphZ2_adj] at hadj; exact ih z (by omega) (by omega)

theorem isConnectedHeap_animalToHeapRaw {A : Finset (ℤ × ℤ)} (hA : IsLatticeAnimal A) :
    IsConnectedHeap (animalToHeapRaw A) := by
  rw [isConnectedHeap_iff_icc]; refine ⟨isDimerHeap_animalToHeapRaw A, ?_⟩
  rw [heapCols_animalToHeapRaw]; set S := A.image fun p ↦ p.1 - p.2
  have hS : S.Nonempty := hA.nonempty.image _
  refine ⟨S.min' hS, S.max' hS, Finset.min'_le _ _ (Finset.max'_mem _ hS),
    Finset.Subset.antisymm (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx,
      Finset.le_max' _ x hx⟩) fun z hz ↦ ?_⟩
  obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  obtain ⟨p⟩ := (isLatticeAnimal_iff.mp hA).connected ⟨u, hu⟩ ⟨v, hv⟩
  rw [Finset.mem_Icc] at hz; exact walk_diff_interval p z (by dsimp; omega) (by dsimp; omega)

theorem animalToHeapRaw_eq_directedAnimalToPyramid {n : ℕ} (D : RootedDirectedAnimal n) :
    animalToHeapRaw D.1 = (directedAnimalToPyramid n D).1 := by
  obtain ⟨hmap, hnod, hmem, hpair, _⟩ := animalSortedPairs_spec D.1
  have hquad : ∀ p ∈ D.1, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp ↦
    ((isDirectedAnimalFrom_iff.mp D.2.1).2.2 p hp).le
  set rot : ℤ × ℤ → ℤ × ℕ := fun p ↦ (p.1 - p.2, (p.1 + p.2).toNat)
  have hfst : ((animalSortedPairs D.1).map rot).map Prod.fst = animalSortedCols D.1 := by
    rw [List.map_map]; exact hmap
  have hheap : IsDimerHeap (directedAnimalToPyramidSet D.1) := by
    rw [← directedAnimalToPyramid_val]; exact (directedAnimalToPyramid n D).2.1.isDimerHeap
  rw [animalToHeapRaw_def, ← hfst, directedAnimalToPyramid_val]
  refine dropDimers_map_fst_of_pairwise hheap ?_ ?_ ?_
  · exact hnod.map_on fun p hp q hq heq ↦ by
      have := hquad p ((hmem p).mp hp); have := hquad q ((hmem q).mp hq)
      simp only [rot, Prod.mk.injEq] at heq; ext <;> omega
  · intro q; simp only [List.mem_map, hmem, mem_directedAnimalToPyramidSet, rot]
  · exact List.pairwise_map.mpr (hpair.imp fun h ↦ Int.toNat_le_toNat h)

theorem animalToHeapRaw_union_of_sep {B C : Finset (ℤ × ℤ)} (hdisj : Disjoint B C)
    (hsep : ∀ p ∈ B, ∀ q ∈ C, ((p.1 - p.2) - (q.1 - q.2)).natAbs ≤ 1 → q.1 + q.2 < p.1 + p.2) :
    animalToHeapRaw (B ∪ C) = dropOnTop (animalToHeapRaw C) (animalSortedCols B) := by
  obtain ⟨hmap, hnod, hmem, hpair, hstr⟩ := animalSortedPairs_spec (B ∪ C)
  obtain ⟨hmapB, hnodB, hmemB, _, hstrB⟩ := animalSortedPairs_spec B
  obtain ⟨hmapC, hnodC, hmemC, _, hstrC⟩ := animalSortedPairs_spec C
  have hpart := dropOnTop_partition (fun p : ℤ × ℤ ↦ p.1 - p.2) (fun p ↦ decide (p ∈ B))
    (animalSortedPairs (B ∪ C)) (by
      refine hpair.imp_of_mem fun {p q} _ hq_mem hle hpB hqB ↦ ?_
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hpB hqB
      have hqC : q ∈ C := (Finset.mem_union.mp ((hmem q).mp hq_mem)).resolve_left hqB
      by_contra hlt; have := hsep p hpB q hqC (by omega); omega) ∅
  rw [dropOnTop_empty, hmap, dropOnTop_empty] at hpart
  have hC : dropOnTop ∅ (((animalSortedPairs (B ∪ C)).filter fun a ↦ !decide (a ∈ B)).map
      fun p ↦ p.1 - p.2) = animalToHeapRaw C := by
    rw [animalToHeapRaw_def, ← dropOnTop_empty, ← hmapC]
    refine dropOnTop_eq_of_relOrder (fun p : ℤ × ℤ ↦ p.1 - p.2) (fun p : ℤ × ℤ ↦ p.1 + p.2)
      (hnod.filter _) hnodC (fun p ↦ ?_) (hstr.filter _) hstrC ∅
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, hmem, hmemC,
      Finset.mem_union]
    exact ⟨fun ⟨h, hpB⟩ ↦ h.resolve_left hpB,
      fun hpC ↦ ⟨Or.inr hpC, Finset.disjoint_right.mp hdisj hpC⟩⟩
  rw [dropOnTop_empty] at hC; rw [animalToHeapRaw_def, hpart, hC, ← hmapB]
  refine dropOnTop_eq_of_relOrder (fun p : ℤ × ℤ ↦ p.1 - p.2) (fun p : ℤ × ℤ ↦ p.1 + p.2)
    (hnod.filter _) hnodB (fun p ↦ ?_) (hstr.filter _) hstrB (animalToHeapRaw C)
  simp only [List.mem_filter, decide_eq_true_eq, hmem, hmemB, Finset.mem_union]
  exact ⟨fun ⟨_, hpB⟩ ↦ hpB, fun hpB ↦ ⟨Or.inl hpB, hpB⟩⟩

theorem nonempty_minimalCols_of_isDimerHeap {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H)
    (hne : H.Nonempty) : (minimalCols H).Nonempty := by
  have aux : ∀ y : ℕ, ∀ x : ℤ, (x, y) ∈ H → (minimalCols H).Nonempty := by
    intro y; induction y with
    | zero => intro x hx; exact ⟨x, mem_minimalCols.mpr hx⟩
    | succ y ih =>
      intro x hx
      obtain ⟨⟨x', y'⟩, hxy', hy', _⟩ := (isDimerHeap_iff.mp hH).2 (x, y + 1) hx (Nat.succ_pos y)
      obtain rfl : y' = y := by dsimp at hy'; omega
      exact ih x' hxy'
  obtain ⟨⟨x, y⟩, hxy⟩ := hne; exact aux y x hxy

/-- Horizontally shift a heap so its rightmost minimal dimer lies at column $0$ (if nonempty). -/
def normalizeHeapRightMin (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) :=
  if h : (minimalCols H).Nonempty then translateHeap (-((minimalCols H).max' h)) H else ∅
theorem normalizeHeapRightMin_def (H : Finset (ℤ × ℕ)) :
    normalizeHeapRightMin H = if h : (minimalCols H).Nonempty then
      translateHeap (-((minimalCols H).max' h)) H else ∅ := by rfl

@[simp] theorem normalizeHeapRightMin_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    normalizeHeapRightMin (translateHeap c H) = normalizeHeapRightMin H := by
  by_cases hne : (minimalCols H).Nonempty
  · have htne : (minimalCols (translateHeap c H)).Nonempty := by
      rw [minimalCols_translateHeap]; exact hne.image _
    rw [normalizeHeapRightMin_def, normalizeHeapRightMin_def]; simp only [htne, hne, ↓reduceDIte]
    have hmax : (minimalCols (translateHeap c H)).max' htne = (minimalCols H).max' hne + c := by
      generalize htne = hp; simp_rw [minimalCols_translateHeap]
      exact max'_image_add (minimalCols H) hne c
    rw [hmax, translateHeap_translateHeap]; congr 1; omega
  · have htne : ¬(minimalCols (translateHeap c H)).Nonempty := fun h ↦
      hne (by rw [minimalCols_translateHeap, Finset.image_nonempty] at h; exact h)
    rw [normalizeHeapRightMin_def, normalizeHeapRightMin_def]; simp [hne, htne]

/-- Canonical connected heap associated to a lattice animal $A$, anchored at rightmost minimal
dimer $(0, 0)$. -/
def animalToHeap (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℕ) :=
  normalizeHeapRightMin (animalToHeapRaw A)
theorem animalToHeap_def (A : Finset (ℤ × ℤ)) :
    animalToHeap A = normalizeHeapRightMin (animalToHeapRaw A) := by rfl
theorem animalToHeap_translateAnimal (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    animalToHeap (translateAnimal t A) = animalToHeap A := by
  rw [animalToHeap_def, animalToHeapRaw_translateAnimal, normalizeHeapRightMin_translateHeap,
    ← animalToHeap_def]

/-! ### Upper Cone and Cartier–Foata Splitting for Strict Connected Heaps -/

/-- Reachability upward in a dimer heap $H$ from a base set $S_0$ along the heap order. -/
inductive ReachableInHeap (H S₀ : Finset (ℤ × ℕ)) : ℤ × ℕ → Prop
  | base {p : ℤ × ℕ} (hp : p ∈ H) (hS : p ∈ S₀) : ReachableInHeap H S₀ p
  | step {p q : ℤ × ℕ} (h : ReachableInHeap H S₀ p) (hq : q ∈ H) (hy : p.2 < q.2)
      (hx : (q.1 - p.1).natAbs ≤ 1) : ReachableInHeap H S₀ q
theorem ReachableInHeap.mem {H S₀ : Finset (ℤ × ℕ)} {p : ℤ × ℕ} (h : ReachableInHeap H S₀ p) :
    p ∈ H := by cases h <;> assumption

private theorem reachableInHeap_iff_strong {H S₀ : Finset (ℤ × ℕ)} {p : ℤ × ℕ} :
    ReachableInHeap H S₀ p ↔ p ∈ H ∧ (p ∈ S₀ ∨ ∃ q ∈ H, q.2 < p.2 ∧
      (p.1 - q.1).natAbs ≤ 1 ∧ ReachableInHeap H S₀ q) :=
  ⟨fun h ↦ by cases h with
    | base hp hS => exact ⟨hp, Or.inl hS⟩
    | step h hq hy hx => exact ⟨hq, Or.inr ⟨_, h.mem, hy, hx, h⟩⟩,
   fun ⟨hp, h⟩ ↦ h.elim (ReachableInHeap.base hp) fun ⟨_, _, hy, hx, hr⟩ ↦
     ReachableInHeap.step hr hp hy hx⟩

theorem reachableInHeap_translateHeap_iff (c : ℤ) (H S₀ : Finset (ℤ × ℕ)) (p : ℤ × ℕ) :
    ReachableInHeap (translateHeap c H) (translateHeap c S₀) p ↔
      ReachableInHeap H S₀ (p.1 - c, p.2) := by
  have hforw : ∀ {K T : Finset (ℤ × ℕ)} {c : ℤ} {q : ℤ × ℕ},
      ReachableInHeap (translateHeap c K) (translateHeap c T) q →
      ReachableInHeap K T (q.1 - c, q.2) := by
    intro K T c q h; induction h with
    | base hp hS =>
      exact .base (mem_translateHeap.mp hp) (mem_translateHeap.mp hS)
    | @step a b _ hq hy hx ih =>
      exact .step ih (mem_translateHeap.mp hq) hy (by dsimp at *; omega)
  refine ⟨hforw, fun h ↦ ?_⟩
  have h1 := hforw (K := translateHeap c H) (T := translateHeap c S₀) (c := -c)
    (q := (p.1 - c, p.2)) (by simpa [translateHeap_translateHeap] using h)
  simpa using h1

/-- Height-bounded Boolean decision procedure for `ReachableInHeap`. -/
@[expose] def reachableInHeapBool (H S₀ : Finset (ℤ × ℕ)) : ℕ → ℤ × ℕ → Bool
  | 0, p => decide (p ∈ H ∧ p ∈ S₀)
  | k + 1, p => decide (p ∈ H) &&
      (decide (p ∈ S₀) ||
        decide (∃ q ∈ H, q.2 < p.2 ∧ (p.1 - q.1).natAbs ≤ 1 ∧ reachableInHeapBool H S₀ k q = true))

theorem reachableInHeapBool_iff (H S₀ : Finset (ℤ × ℕ)) :
    ∀ (k : ℕ) (p : ℤ × ℕ), p.2 ≤ k →
      (reachableInHeapBool H S₀ k p = true ↔ ReachableInHeap H S₀ p)
  | 0, p, hk => by
    have hp0 : p.2 = 0 := Nat.eq_zero_of_le_zero hk
    rw [reachableInHeapBool, decide_eq_true_eq, reachableInHeap_iff_strong]
    exact ⟨fun ⟨hp, hS⟩ ↦ ⟨hp, Or.inl hS⟩,
      fun ⟨hp, h⟩ ↦ ⟨hp, h.elim id fun ⟨_, _, hlt, _, _⟩ ↦ by omega⟩⟩
  | k + 1, p, hk => by
    rw [reachableInHeapBool, reachableInHeap_iff_strong]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ ↦ or_congr_right (exists_congr fun q ↦ ?_)
    exact and_congr_right fun _ ↦ and_congr_right fun hlt ↦ and_congr_right fun _ ↦
      reachableInHeapBool_iff H S₀ k q (by omega)

instance instDecidableReachableInHeap (H S₀ : Finset (ℤ × ℕ)) (p : ℤ × ℕ) :
    Decidable (ReachableInHeap H S₀ p) :=
  decidable_of_iff (reachableInHeapBool H S₀ p.2 p = true)
    (reachableInHeapBool_iff H S₀ p.2 p le_rfl)

/-- Upper cone (order filter) generated by $S_0$ inside a dimer heap $H$. -/
def upperCone (H S₀ : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) :=
  H.filter fun q ↦ ReachableInHeap H S₀ q
theorem upperCone_def (H S₀ : Finset (ℤ × ℕ)) :
    upperCone H S₀ = H.filter fun q ↦ ReachableInHeap H S₀ q := by rfl
@[simp, grind =] theorem mem_upperCone {H S₀ : Finset (ℤ × ℕ)} {q : ℤ × ℕ} :
    q ∈ upperCone H S₀ ↔ q ∈ H ∧ ReachableInHeap H S₀ q := by
  rw [upperCone_def, Finset.mem_filter]
theorem upperCone_subset (H S₀ : Finset (ℤ × ℕ)) : upperCone H S₀ ⊆ H := fun _ h ↦
  (mem_upperCone.mp h).1

theorem upperCone_translateHeap (c : ℤ) (H S₀ : Finset (ℤ × ℕ)) :
    upperCone (translateHeap c H) (translateHeap c S₀) = translateHeap c (upperCone H S₀) := by
  ext p; simp [mem_upperCone, mem_translateHeap, reachableInHeap_translateHeap_iff]

/-- Re-drop a subset of dimers $K$ layer-by-layer in ascending height order. -/
def reDrop (K : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) := dropDimers (heapSortedCols K)
theorem reDrop_def (K : Finset (ℤ × ℕ)) : reDrop K = dropDimers (heapSortedCols K) := by rfl
theorem isDimerHeap_reDrop (K : Finset (ℤ × ℕ)) : IsDimerHeap (reDrop K) :=
  isDimerHeap_dropDimers (heapSortedCols K)
theorem reDrop_eq_self {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) : reDrop H = H :=
  dropDimers_sorted_eq_self hH
theorem reDrop_translateHeap (c : ℤ) (K : Finset (ℤ × ℕ)) :
    reDrop (translateHeap c K) = translateHeap c (reDrop K) := by
  rw [reDrop_def, heapSortedCols_translateHeap, dropDimers_map_add, reDrop_def]

theorem isDimerHeap_sdiff_upperCone {H S₀ : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) :
    IsDimerHeap (H \ upperCone H S₀) := by
  rw [isDimerHeap_iff] at hH ⊢
  refine ⟨fun p hp q hq hpq hyeq ↦ hH.1 p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
    hpq hyeq, fun p hp hy ↦ ?_⟩
  obtain ⟨q, hqH, hqy, hqx⟩ := hH.2 p (Finset.mem_sdiff.mp hp).1 hy
  refine ⟨q, Finset.mem_sdiff.mpr ⟨hqH, fun hqU ↦ (Finset.mem_sdiff.mp hp).2 ?_⟩, hqy, hqx⟩
  exact mem_upperCone.mpr ⟨(Finset.mem_sdiff.mp hp).1,
    .step (mem_upperCone.mp hqU).2 (Finset.mem_sdiff.mp hp).1 (by omega) hqx⟩

theorem isStrictHeap_sdiff_upperCone {H S₀ : Finset (ℤ × ℕ)} (hS : IsStrictHeap H) :
    IsStrictHeap (H \ upperCone H S₀) :=
  isStrictHeap_iff.mpr ⟨isDimerHeap_sdiff_upperCone hS.isDimerHeap,
    fun p hp hup ↦ (isStrictHeap_iff.mp hS).2 p (Finset.mem_sdiff.mp hp).1
      (Finset.mem_sdiff.mp hup).1⟩

theorem reDrop_sdiff_upperCone {H S₀ : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) :
    reDrop (H \ upperCone H S₀) = H \ upperCone H S₀ :=
  dropDimers_sorted_eq_self (isDimerHeap_sdiff_upperCone hH)

theorem minimalDimers_sdiff_upperCone {H S₀ : Finset (ℤ × ℕ)} :
    minimalDimers (H \ upperCone H S₀) = minimalDimers H \ S₀ := by
  ext ⟨x, y⟩; simp only [mem_minimalDimers, Finset.mem_sdiff, mem_upperCone]
  refine ⟨fun ⟨⟨hH, hnotU⟩, hy0⟩ ↦ ⟨⟨hH, hy0⟩, fun hS ↦ hnotU ⟨hH, .base hH hS⟩⟩,
    fun ⟨⟨hH, hy0⟩, hnotS⟩ ↦ ⟨⟨hH, fun ⟨_, hr⟩ ↦ ?_⟩, hy0⟩⟩
  cases hr with | base _ hS => exact hnotS hS | step _ _ hlt _ => omega

theorem dropOnTop_sdiff_upperCone {H S₀ : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) :
    dropOnTop (H \ upperCone H S₀) (heapSortedCols (upperCone H S₀)) = H := by
  obtain ⟨hmap, hnod, hmem, hpair⟩ := heapSortedPairs_subset_spec hH Finset.Subset.rfl
  obtain ⟨hmapU, hnodU, hmemU, hpairU⟩ := heapSortedPairs_subset_spec hH (upperCone_subset H S₀)
  have hpart := dropOnTop_partition Prod.fst (fun p ↦ decide (p ∈ upperCone H S₀))
    (heapSortedPairs H) (by
      refine hpair.imp_of_mem fun {p q} hp_mem hq_mem hord hpU hqU ↦ ?_
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hpU hqU
      by_contra hlt; have hlt' := hord (by omega)
      exact hqU (mem_upperCone.mpr ⟨(hmem q).mp hq_mem,
        .step (mem_upperCone.mp hpU).2 ((hmem q).mp hq_mem) (by omega) (by omega)⟩)) ∅
  rw [dropOnTop_empty, hmap, dropDimers_sorted_eq_self hH, dropOnTop_empty] at hpart
  have hL : dropDimers (((heapSortedPairs H).filter fun p ↦ !decide (p ∈ upperCone H S₀)).map
      Prod.fst) = H \ upperCone H S₀ := by
    refine dropDimers_map_fst_of_pairwise (isDimerHeap_sdiff_upperCone hH) (hnod.filter _)
      (fun p ↦ by simp only [List.mem_filter, hmem, Bool.not_eq_true', decide_eq_false_iff_not,
        Finset.mem_sdiff]) ?_
    exact (heapSortedPairs_pairwise_le H).filter _
  rw [hL] at hpart
  have hU_eq : dropOnTop (H \ upperCone H S₀)
      (((heapSortedPairs H).filter fun p ↦ decide (p ∈ upperCone H S₀)).map Prod.fst) =
      dropOnTop (H \ upperCone H S₀) (heapSortedCols (upperCone H S₀)) := by
    rw [← hmapU]
    exact dropOnTop_eq_of_relOrder Prod.fst (fun p : ℤ × ℕ ↦ (p.2 : ℤ)) (hnod.filter _) hnodU
      (fun p ↦ by simp [hmem, hmemU]) (hpair.filter _) hpairU _
  rw [← hU_eq, ← hpart]

private def reDropHeightAux (K : Finset (ℤ × ℕ)) : ℕ → ℤ × ℕ → ℕ
  | 0, _ => 0
  | k + 1, p => (K.filter fun q ↦ q.2 < p.2 ∧ (p.1 - q.1).natAbs ≤ 1).sup
      fun q ↦ reDropHeightAux K k q + 1

private theorem reDropHeightAux_eq_of_le (K : Finset (ℤ × ℕ)) :
    ∀ {k₁ k₂ : ℕ} {p : ℤ × ℕ}, p.2 ≤ k₁ → p.2 ≤ k₂ →
      reDropHeightAux K k₁ p = reDropHeightAux K k₂ p
  | 0, 0, _, _, _ => rfl
  | 0, k₂ + 1, p, h1, _ => by
    have hp0 : p.2 = 0 := Nat.eq_zero_of_le_zero h1; simp [reDropHeightAux, hp0]
  | k₁ + 1, 0, p, _, h2 => by
    have hp0 : p.2 = 0 := Nat.eq_zero_of_le_zero h2; simp [reDropHeightAux, hp0]
  | k₁ + 1, k₂ + 1, p, h1, h2 => by
    simp only [reDropHeightAux]
    refine Finset.sup_congr rfl fun q hq ↦ ?_
    have hlt := (Finset.mem_filter.mp hq).2.1
    exact congrArg (· + 1) (reDropHeightAux_eq_of_le K (k₁ := k₁) (k₂ := k₂) (by omega) (by omega))

private def reDropHeight (K : Finset (ℤ × ℕ)) (p : ℤ × ℕ) : ℕ := reDropHeightAux K p.2 p

private theorem reDropHeight_eq (K : Finset (ℤ × ℕ)) (p : ℤ × ℕ) :
    reDropHeight K p =
      (K.filter fun q ↦ q.2 < p.2 ∧ (p.1 - q.1).natAbs ≤ 1).sup fun q ↦ reDropHeight K q + 1 := by
  rcases Nat.eq_zero_or_pos p.2 with hp0 | hppos
  · simp [reDropHeight, hp0, reDropHeightAux]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hppos)
    rw [reDropHeight, hk, reDropHeightAux]
    refine Finset.sup_congr (by ext q; simp [hk]) fun q hq ↦ ?_
    have hlt := (Finset.mem_filter.mp hq).2.1
    exact congrArg (· + 1) (reDropHeightAux_eq_of_le K (k₁ := k) (k₂ := q.2) (by omega) le_rfl)

private theorem reDropHeight_lt {K : Finset (ℤ × ℕ)} {p q : ℤ × ℕ} (hq : q ∈ K) (hlt : q.2 < p.2)
    (hx : (p.1 - q.1).natAbs ≤ 1) : reDropHeight K q + 1 ≤ reDropHeight K p := by
  rw [reDropHeight_eq K p]
  have hmem : q ∈ K.filter (fun r ↦ r.2 < p.2 ∧ (p.1 - r.1).natAbs ≤ 1) :=
    Finset.mem_filter.mpr ⟨hq, hlt, hx⟩
  exact Finset.le_sup (f := fun r : ℤ × ℕ ↦ reDropHeight K r + 1) hmem

private theorem reDrop_eq_image {H K : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) (hK : K ⊆ H) :
    reDrop K = K.image fun p ↦ (p.1, reDropHeight K p) := by
  obtain ⟨hmap, hnod, hmem, hpair⟩ := heapSortedPairs_subset_spec hH hK
  set f : ℤ × ℕ → ℤ × ℕ := fun p ↦ (p.1, reDropHeight K p)
  have hf_inj : Set.InjOn f K := by
    intro p hp q hq heq; simp only [f, Prod.mk.injEq] at heq; obtain ⟨hx, hrh⟩ := heq
    rcases lt_trichotomy p.2 q.2 with hlt | hy | hgt
    · have := reDropHeight_lt hp hlt (by omega); omega
    · exact Prod.ext hx hy
    · have := reDropHeight_lt hq hgt (by omega); omega
  have hheap : IsDimerHeap (K.image f) := by
    rw [isDimerHeap_iff]; refine ⟨fun a ha b hb hab hyeq ↦ ?_, fun a ha hy ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb; by_contra hlt
      rcases lt_trichotomy p.2 q.2 with h1 | hy | h2
      · have := reDropHeight_lt hp h1 (by simp only [f] at hlt; omega)
        simp only [f] at hyeq; omega
      · have := (isDimerHeap_iff.mp hH).1 p (hK hp) q (hK hq)
          (fun h ↦ hab (congrArg f h)) hy; simp only [f] at hlt; omega
      · have := reDropHeight_lt hq h2 (by simp only [f] at hlt; omega)
        simp only [f] at hyeq; omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      simp only [f] at hy; rw [reDropHeight_eq] at hy
      set S := K.filter fun q ↦ q.2 < p.2 ∧ (p.1 - q.1).natAbs ≤ 1
      have hne : S.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at hy; simp at hy
      obtain ⟨q, hqS, hqsup⟩ := S.exists_mem_eq_sup hne (fun r : ℤ × ℕ ↦ reDropHeight K r + 1)
      obtain ⟨hqK, _, hqx⟩ := Finset.mem_filter.mp hqS
      exact ⟨f q, Finset.mem_image_of_mem f hqK,
        by dsimp [f]; rw [reDropHeight_eq K p]; exact hqsup.symm, hqx⟩
  have hfst : ((heapSortedPairs K).map f).map Prod.fst = heapSortedCols K := by
    rw [List.map_map]; exact hmap
  obtain ⟨hmap₂, hnod₂, hmem₂, hpair₂⟩ := heapSortedPairs_subset_spec hheap Finset.Subset.rfl
  have hdrop : dropDimers (heapSortedCols K) = dropDimers (heapSortedCols (K.image f)) := by
    rw [← dropOnTop_empty, ← dropOnTop_empty, ← hfst, ← hmap₂]
    refine dropOnTop_eq_of_relOrder Prod.fst (fun p : ℤ × ℕ ↦ (p.2 : ℤ))
      (hnod.map_on fun p hp q hq heq ↦ hf_inj ((hmem p).mp hp) ((hmem q).mp hq) heq) hnod₂
      (fun r ↦ by simp [hmem, hmem₂]) ?_ hpair₂ ∅
    rw [List.pairwise_map]
    refine hpair.imp_of_mem fun {p q} hp_mem _ hord habs ↦ ?_
    have hlt := hord habs
    have := reDropHeight_lt ((hmem p).mp hp_mem) (p := q) (by omega) (by dsimp [f] at habs; omega)
    dsimp [f]; omega
  rw [reDrop_def, hdrop, dropDimers_sorted_eq_self hheap]

theorem card_reDrop {H K : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) (hK : K ⊆ H) :
    (reDrop K).card = K.card := by
  obtain ⟨hmap, hnod, hmem, _⟩ := heapSortedPairs_subset_spec hH hK
  rw [reDrop_def, dropDimers_card, ← hmap, List.length_map, ← List.toFinset_card_of_nodup hnod]
  congr 1; ext p; simp [hmem]

theorem heapCols_reDrop {H K : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) (hK : K ⊆ H) :
    heapCols (reDrop K) = heapCols K := by
  obtain ⟨hmap, _, hmem, _⟩ := heapSortedPairs_subset_spec hH hK
  rw [reDrop_def, heapCols_dropDimers, ← hmap]; ext x; simp [hmem, mem_heapCols]

theorem minimalDimers_reDrop_upperCone {H S₀ : Finset (ℤ × ℕ)} (hH : IsDimerHeap H)
    (hS₀ : S₀ ⊆ minimalDimers H) : minimalDimers (reDrop (upperCone H S₀)) = S₀ := by
  have hU := upperCone_subset H S₀; rw [reDrop_eq_image hH hU]; ext ⟨x, y⟩
  simp only [mem_minimalDimers, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨px, py⟩, hpU, rfl, hrh⟩, rfl⟩
    cases (mem_upperCone.mp hpU).2 with
    | base _ hS => have hy0 := (mem_minimalDimers.mp (hS₀ hS)).2; dsimp at hy0; rwa [hy0] at hS
    | @step q _ hq_r _ hlt hqx =>
      have := reDropHeight_lt (mem_upperCone.mpr ⟨hq_r.mem, hq_r⟩) hlt hqx; omega
  · intro hS; obtain ⟨hH_mem, hy0⟩ := mem_minimalDimers.mp (hS₀ hS); dsimp at hy0; subst hy0
    refine ⟨⟨(x, 0), mem_upperCone.mpr ⟨hH_mem, .base hH_mem hS⟩, rfl, ?_⟩, rfl⟩
    simp [reDropHeight, reDropHeightAux]

theorem isStrictHeap_reDrop_upperCone {H S₀ : Finset (ℤ × ℕ)} (hS : IsStrictHeap H) :
    IsStrictHeap (reDrop (upperCone H S₀)) := by
  have hH := hS.isDimerHeap; have hU := upperCone_subset H S₀
  refine isStrictHeap_iff.mpr ⟨isDimerHeap_reDrop _, fun p hp hup ↦ ?_⟩
  rw [reDrop_eq_image hH hU] at hp hup
  obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q₂, hq₂, hq₂eq⟩ := Finset.mem_image.mp hup
  simp only [Prod.mk.injEq] at hq₂eq; obtain ⟨hx, hrh⟩ := hq₂eq
  have hlt : q₁.2 < q₂.2 := by
    rcases lt_trichotomy q₁.2 q₂.2 with h | heq | h
    · exact h
    · exfalso; have hqeq : q₁ = q₂ := Prod.ext hx.symm heq; rw [hqeq] at hrh; omega
    · have := reDropHeight_lt hq₂ h (by omega); omega
  have hgap : q₁.2 + 2 ≤ q₂.2 := by
    by_contra hlt2; have hy : q₂.2 = q₁.2 + 1 := by omega
    exact (isStrictHeap_iff.mp hS).2 q₁ (hU hq₁)
      (by convert hU hq₂ using 1; exact Prod.ext hx.symm hy.symm)
  obtain ⟨r, hrH, hry, hrx⟩ := (isDimerHeap_iff.mp hH).2 q₂ (hU hq₂) (by omega)
  have hrU : r ∈ upperCone H S₀ := mem_upperCone.mpr ⟨hrH,
    .step (mem_upperCone.mp hq₁).2 hrH (by omega) (by omega)⟩
  have := reDropHeight_lt hq₁ (p := r) (by omega) (by omega)
  have := reDropHeight_lt hrU (p := q₂) (by omega) (by omega); omega

/-- Base set $S_0$ of all minimal dimers of $H$ except the rightmost one. -/
def leftMinDimers (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) :=
  if h : (minimalCols H).Nonempty then (minimalDimers H).erase ((minimalCols H).max' h, 0) else ∅
theorem leftMinDimers_def (H : Finset (ℤ × ℕ)) :
    leftMinDimers H = if h : (minimalCols H).Nonempty then
      (minimalDimers H).erase ((minimalCols H).max' h, 0) else ∅ := by rfl

theorem leftMinDimers_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    leftMinDimers (translateHeap c H) = translateHeap c (leftMinDimers H) := by
  rw [leftMinDimers_def, leftMinDimers_def]
  by_cases hne : (minimalCols H).Nonempty
  · have htne : (minimalCols (translateHeap c H)).Nonempty := by
      rw [minimalCols_translateHeap]; exact hne.image _
    simp only [htne, hne, ↓reduceDIte]
    have hmax : (minimalCols (translateHeap c H)).max' htne = (minimalCols H).max' hne + c := by
      generalize htne = hp; simp_rw [minimalCols_translateHeap]
      exact max'_image_add (minimalCols H) hne c
    rw [hmax, minimalDimers_translateHeap]
    ext ⟨x, y⟩; simp only [Finset.mem_erase, mem_translateHeap, mem_minimalDimers]
    constructor
    · rintro ⟨hne', hm⟩; refine ⟨fun heq ↦ hne' ?_, hm⟩
      ext <;> simp only [Prod.mk.injEq] at heq ⊢ <;> omega
    · rintro ⟨hne', hm⟩; refine ⟨fun heq ↦ hne' ?_, hm⟩
      ext <;> simp only [Prod.mk.injEq] at heq ⊢ <;> omega
  · have htne : ¬(minimalCols (translateHeap c H)).Nonempty := fun h ↦
      hne (by rw [minimalCols_translateHeap, Finset.image_nonempty] at h; exact h)
    simp [hne, htne]

/-- Rightmost pyramidal factor $P_k = H \setminus \mathrm{upperCone}(H, S_0)$. -/
def rightPyramidFactor (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) := H \ upperCone H (leftMinDimers H)
theorem rightPyramidFactor_def (H : Finset (ℤ × ℕ)) :
    rightPyramidFactor H = H \ upperCone H (leftMinDimers H) := by rfl
theorem rightPyramidFactor_subset (H : Finset (ℤ × ℕ)) : rightPyramidFactor H ⊆ H :=
  Finset.sdiff_subset

theorem rightPyramidFactor_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    rightPyramidFactor (translateHeap c H) = translateHeap c (rightPyramidFactor H) := by
  rw [rightPyramidFactor_def, rightPyramidFactor_def, leftMinDimers_translateHeap,
    upperCone_translateHeap]
  ext p; simp [mem_translateHeap]

/-- Upper sub-heap $H' = \mathrm{reDrop}(\mathrm{upperCone}(H, S_0))$ after pushing the leftmost
$k - 1$ pyramids upwards. -/
def leftSubHeap (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) := reDrop (upperCone H (leftMinDimers H))
theorem leftSubHeap_def (H : Finset (ℤ × ℕ)) :
    leftSubHeap H = reDrop (upperCone H (leftMinDimers H)) := by rfl

theorem leftSubHeap_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    leftSubHeap (translateHeap c H) = translateHeap c (leftSubHeap H) := by
  rw [leftSubHeap_def, leftSubHeap_def, leftMinDimers_translateHeap, upperCone_translateHeap,
    reDrop_translateHeap]

theorem heapCols_leftSubHeap_subset {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) :
    heapCols (leftSubHeap H) ⊆ heapCols H := by
  rw [leftSubHeap_def, heapCols_reDrop hH (upperCone_subset _ _)]
  intro x hx; obtain ⟨y, hy⟩ := mem_heapCols.mp hx
  exact mem_heapCols.mpr ⟨y, upperCone_subset _ _ hy⟩

theorem split_strict_connected_spec {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) (hk : 2 ≤ (minimalDimers H).card) :
    let hne : (minimalCols H).Nonempty := Finset.card_pos.mp (by rw [card_minimalCols]; omega)
    let mMax : ℤ := (minimalCols H).max' hne
    let Pk := rightPyramidFactor H
    let H' := leftSubHeap H
    IsStrictHeap Pk ∧ minimalDimers Pk = {(mMax, 0)} ∧
      IsStrictHeap H' ∧ IsConnectedHeap H' ∧
      minimalCols H' = (minimalCols H).erase mMax ∧
      (minimalDimers H').card + 1 = (minimalDimers H).card ∧
      dropOnTop Pk (heapSortedCols H') = H ∧
      (∀ x ∈ heapCols Pk, ∀ m ∈ minimalCols H', m + 2 ≤ x) := by
  have hH := hS.isDimerHeap
  have hne : (minimalCols H).Nonempty := Finset.card_pos.mp (by rw [card_minimalCols]; omega)
  set mMax : ℤ := (minimalCols H).max' hne
  have hmMax_mem : (mMax, 0) ∈ minimalDimers H :=
    mem_minimalDimers.mpr ⟨mem_minimalCols.mp (Finset.max'_mem _ hne), rfl⟩
  have hS0_eq : leftMinDimers H = (minimalDimers H).erase (mMax, 0) := by
    rw [leftMinDimers_def]; simp [hne, mMax]
  have hS0_sub : leftMinDimers H ⊆ minimalDimers H := hS0_eq ▸ Finset.erase_subset _ _
  have hPk_strict : IsStrictHeap (rightPyramidFactor H) := isStrictHeap_sdiff_upperCone hS
  have hPk_min : minimalDimers (rightPyramidFactor H) = {(mMax, 0)} := by
    rw [rightPyramidFactor_def, minimalDimers_sdiff_upperCone, hS0_eq]
    ext p; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨hp, hn⟩ ↦ by by_contra hne'; exact hn ⟨hne', hp⟩,
      fun hp ↦ ⟨hp ▸ hmMax_mem, fun ⟨hne', _⟩ ↦ hne' hp⟩⟩
  have hH'_strict : IsStrictHeap (leftSubHeap H) := isStrictHeap_reDrop_upperCone hS
  have hH'_min : minimalDimers (leftSubHeap H) = leftMinDimers H :=
    minimalDimers_reDrop_upperCone hH hS0_sub
  have hH'_minCols : minimalCols (leftSubHeap H) = (minimalCols H).erase mMax := by
    ext x; simp only [mem_minimalCols, Finset.mem_erase]
    have := Finset.ext_iff.mp hH'_min (x, 0)
    simp only [mem_minimalDimers, hS0_eq, Finset.mem_erase, ne_eq, Prod.mk.injEq, and_true] at this
    exact this
  have hH'_minCard : (minimalDimers (leftSubHeap H)).card + 1 = (minimalDimers H).card := by
    rw [hH'_min, hS0_eq, Finset.card_erase_of_mem hmMax_mem]; omega
  have hdrop : dropOnTop (rightPyramidFactor H) (heapSortedCols (leftSubHeap H)) = H := by
    rw [rightPyramidFactor_def, leftSubHeap_def, reDrop_def,
      ← dropOnTop_eq_dropOnTop_heapSortedCols, dropOnTop_sdiff_upperCone hH]
  have hsep_col : ∀ x ∈ heapCols (rightPyramidFactor H), ∀ m ∈ minimalCols (leftSubHeap H),
      m + 2 ≤ x := by
    intro x hx m hm; rw [hH'_minCols, Finset.mem_erase] at hm
    have hm_lt : m < mMax := lt_of_le_of_ne (Finset.le_max' _ m hm.2) hm.1
    have hdiff : 2 ≤ (mMax - m).natAbs := by
      have := (isDimerHeap_iff.mp hH).1 (mMax, 0) (mem_minimalCols.mp (Finset.max'_mem _ hne))
        (m, 0) (mem_minimalCols.mp hm.2) (fun h ↦ hm.1 (Prod.mk.inj h).1.symm) rfl
      dsimp at this; omega
    have hm_in_S0 : (m, 0) ∈ leftMinDimers H := by
      rw [hS0_eq]; exact Finset.mem_erase.mpr
        ⟨fun h ↦ hm.1 (Prod.mk.inj h).1, mem_minimalDimers.mpr ⟨mem_minimalCols.mp hm.2, rfl⟩⟩
    have hnot_col : m + 1 ∉ heapCols (rightPyramidFactor H) := by
      intro hmem; obtain ⟨y, hy⟩ := mem_heapCols.mp hmem
      have hyH := (Finset.mem_sdiff.mp hy).1; have hyNotU := (Finset.mem_sdiff.mp hy).2
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · have hmin0 := mem_minimalDimers.mpr ⟨hy, rfl⟩
        rw [hPk_min, Finset.mem_singleton, Prod.mk.injEq] at hmin0; omega
      · exact hyNotU (mem_upperCone.mpr ⟨hyH,
          .step (.base (mem_minimalCols.mp hm.2) hm_in_S0) hyH hypos (by dsimp; omega)⟩)
    have hPk_pyr : IsPyramid (rightPyramidFactor H) :=
      isPyramid_iff.mpr ⟨hPk_strict.isDimerHeap, by simp [hPk_min]⟩
    obtain ⟨_, a, b, hab, hcolsPk⟩ := isConnectedHeap_iff_icc.mp hPk_pyr.isConnectedHeap
    have hmMax_in : mMax ∈ Finset.Icc a b := hcolsPk ▸ mem_heapCols.mpr
      ⟨0, (mem_minimalDimers.mp (hPk_min ▸ Finset.mem_singleton_self _)).1⟩
    have hx_in : x ∈ Finset.Icc a b := hcolsPk ▸ hx
    rw [Finset.mem_Icc] at hmMax_in hx_in
    by_contra hlt; exact hnot_col (hcolsPk ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hH'_conn : IsConnectedHeap (leftSubHeap H) := by
    rw [isConnectedHeap_iff_icc]; refine ⟨hH'_strict.isDimerHeap, ?_⟩
    have hU := upperCone_subset H (leftMinDimers H)
    have hH'_ne : (minimalCols (leftSubHeap H)).Nonempty :=
      Finset.card_pos.mp (by rw [card_minimalCols]; omega)
    have hcols_ne : (heapCols (leftSubHeap H)).Nonempty :=
      hH'_ne.mono (minimalCols_subset_heapCols _)
    set a' := (heapCols (leftSubHeap H)).min' hcols_ne
    set b' := (heapCols (leftSubHeap H)).max' hcols_ne
    refine ⟨a', b', Finset.min'_le _ _ (Finset.max'_mem _ hcols_ne), Finset.Subset.antisymm
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩) fun z hz ↦ ?_⟩
    rw [Finset.mem_Icc] at hz; obtain ⟨_, aH, bH, _, hcolsH⟩ := isConnectedHeap_iff_icc.mp hC
    have hcolsU : heapCols (leftSubHeap H) = heapCols (upperCone H (leftMinDimers H)) :=
      heapCols_reDrop hH hU
    have hsubH : heapCols (leftSubHeap H) ⊆ heapCols H := by
      rw [hcolsU]; intro x hx; obtain ⟨y, hy⟩ := mem_heapCols.mp hx
      exact mem_heapCols.mpr ⟨y, hU hy⟩
    have hzH : z ∈ heapCols H := by
      have ha' := Finset.mem_Icc.mp (hcolsH ▸ hsubH (Finset.min'_mem _ hcols_ne))
      have hb' := Finset.mem_Icc.mp (hcolsH ▸ hsubH (Finset.max'_mem _ hcols_ne))
      exact hcolsH ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨yz, hyz⟩ := mem_heapCols.mp hzH
    by_cases hzU : (z, yz) ∈ upperCone H (leftMinDimers H)
    · rw [hcolsU]; exact mem_heapCols.mpr ⟨yz, hzU⟩
    · have hzPk : z ∈ heapCols (rightPyramidFactor H) :=
        mem_heapCols.mpr ⟨yz, Finset.mem_sdiff.mpr ⟨hyz, hzU⟩⟩
      have hb'_U : b' ∈ heapCols (upperCone H (leftMinDimers H)) := by
        rw [← hcolsU]; exact Finset.max'_mem _ hcols_ne
      obtain ⟨yb', hyb'⟩ := mem_heapCols.mp hb'_U
      have hreach_col : ∀ {q : ℤ × ℕ}, ReachableInHeap H (leftMinDimers H) q →
          ∀ w : ℤ, (∀ m ∈ minimalCols (leftSubHeap H), m < w) → w ≤ q.1 →
            w ∈ heapCols (upperCone H (leftMinDimers H)) := by
        intro q hr; induction hr with
        | @base p hp hS =>
          intro w hw hwp
          have hm : p.1 ∈ minimalCols (leftSubHeap H) := by
            have hp0 : p ∈ minimalDimers (leftSubHeap H) := hH'_min.symm ▸ hS
            obtain ⟨hpH', hy0⟩ := mem_minimalDimers.mp hp0
            rw [mem_minimalCols]; convert hpH' using 1; exact Prod.ext rfl hy0.symm
          exact absurd (hw p.1 hm) (not_lt.mpr hwp)
        | @step p q hr hqH hlt hx ih =>
          intro w hw hwq; by_cases hweq : w = q.1
          · exact hweq ▸ mem_heapCols.mpr ⟨q.2, mem_upperCone.mpr ⟨hqH, .step hr hqH hlt hx⟩⟩
          · exact ih w hw (by omega)
      rw [hcolsU]; exact hreach_col (mem_upperCone.mp hyb').2 z
        (fun m hm ↦ by have := hsep_col z hzPk m hm; omega) hz.2
  exact ⟨hPk_strict, hPk_min, hH'_strict, hH'_conn, hH'_minCols, hH'_minCard, hdrop, hsep_col⟩

private theorem mem_dropOnTop_of_forall_ne {x : ℤ} {y : ℕ} {H₀ : Finset (ℤ × ℕ)} :
    ∀ {xs : List ℤ}, (∀ z ∈ xs, z ≠ x) → (x, y) ∈ dropOnTop H₀ xs → (x, y) ∈ H₀
  | [], _, h => by simpa using h
  | z :: xs, hne, h => by
    rw [dropOnTop_cons] at h
    rcases mem_dropOneDimer.mp (mem_dropOnTop_of_forall_ne
        (fun w hw ↦ hne w (List.mem_cons_of_mem z hw)) h) with heq | hH
    · exact absurd (Prod.mk.inj heq).1.symm (hne z (List.mem_cons_self ..))
    · exact hH

private def dropPairsStep (st : Finset (ℤ × ℕ) × List ((ℤ × ℕ) × ℕ)) (q : ℤ × ℕ) :
    Finset (ℤ × ℕ) × List ((ℤ × ℕ) × ℕ) :=
  (dropOneDimer st.1 q.1, st.2 ++ [(q, dropHeight st.1 q.1)])

private theorem dropPairsStep_trace_inv {P H₁ : Finset (ℤ × ℕ)} (hPS : IsStrictHeap P)
    (hH₁S : IsStrictHeap H₁) (hsep : ∀ x ∈ heapCols P, ∀ m ∈ minimalCols H₁, m + 2 ≤ x) :
    ∀ k ≤ (heapSortedPairs H₁).length,
      let st := ((heapSortedPairs H₁).take k).foldl dropPairsStep (P, [])
      st.1 = dropOnTop P (((heapSortedPairs H₁).take k).map Prod.fst) ∧
        IsStrictHeap st.1 ∧
        st.2.map Prod.fst = (heapSortedPairs H₁).take k ∧
        (∀ p, p ∈ st.1 ↔ p ∈ P ∨ ∃ e ∈ st.2, (e.1.1, e.2) = p) ∧
        (∀ e ∈ st.2, (e.1.2 = 0 → e.2 = 0) ∧ (0 < e.1.2 → 0 < e.2)) ∧
        (∀ e ∈ st.2, ∀ b ∈ P, (e.1.1 - b.1).natAbs ≤ 1 → b.2 < e.2) ∧
        st.2.Pairwise (fun e₁ e₂ ↦ (e₁.1.1 - e₂.1.1).natAbs ≤ 1 → e₁.2 < e₂.2) := by
  set M := heapSortedPairs H₁
  obtain ⟨_, hMnod, hMmem, hMpair⟩ :=
    heapSortedPairs_subset_spec hH₁S.isDimerHeap Finset.Subset.rfl
  have hMle : M.Pairwise (fun a b ↦ a.2 ≤ b.2) := heapSortedPairs_pairwise_le H₁
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · refine ⟨rfl, hPS, rfl, fun _ ↦ ?_, fun _ h ↦ False.elim (by simp at h),
        fun _ h ↦ False.elim (by simp at h), .nil⟩
      simp
    · have hkM : k < M.length := by omega
      have htake : M.take (k + 1) = M.take k ++ [M[k]] := List.take_add_one ▸ by
        simp [List.getElem?_eq_getElem hkM]
      obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7⟩ := ih k (Nat.lt_succ_self k) (by omega)
      set r := M[k]
      set st := (M.take k).foldl dropPairsStep (P, [])
      have hrM : r ∈ M := List.getElem_mem hkM
      have hrH₁ : r ∈ H₁ := (hMmem r).mp hrM
      have htake_sub : ∀ {a : ℤ × ℕ}, a ∈ M.take k →
          ∃ j : ℕ, ∃ hj : j < k, M[j] = a := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        have hjk : j < k := by have := List.length_take_le k M; omega
        exact ⟨j, hjk, by rw [List.getElem_take]⟩
      have hdrop_spec :
          (r.2 = 0 → dropHeight st.1 r.1 = 0) ∧
            (∀ y : ℕ, (r.1, y) ∈ st.1 → y + 2 ≤ dropHeight st.1 r.1) ∧
            (0 < r.2 → 0 < dropHeight st.1 r.1) := by
        rcases Nat.eq_zero_or_pos r.2 with hr0 | hrpos
        · refine ⟨fun _ ↦ ?_, fun y hy ↦ ?_, fun h ↦ by omega⟩
          · rw [dropHeight_def, Finset.sup_eq_zero]
            intro p hp; obtain ⟨hpst, hpx⟩ := Finset.mem_filter.mp hp
            rcases (hI4 p).mp hpst with hpP | ⟨e, he, rfl⟩
            · have hrmin : r.1 ∈ minimalCols H₁ := by
                rw [mem_minimalCols]; convert hrH₁ using 1; exact Prod.ext rfl hr0.symm
              have := hsep p.1 (mem_heapCols.mpr ⟨p.2, hpP⟩) r.1 hrmin
              omega
            · obtain ⟨j, hj, he_eq⟩ := htake_sub (hI3 ▸ List.mem_map_of_mem he)
              have hjM : j < M.length := by omega
              have hle := (List.pairwise_iff_getElem.mp hMle) j k hjM hkM hj
              have hne := (List.pairwise_iff_getElem.mp hMnod) j k hjM hkM hj
              rw [he_eq] at hle hne
              have he0 : e.1.2 = 0 := by dsimp [r] at hr0 hle; omega
              have hdiff := (isDimerHeap_iff.mp hH₁S.isDimerHeap).1 e.1
                ((hMmem e.1).mp (he_eq ▸ List.getElem_mem hjM)) r hrH₁ hne (by omega)
              omega
          · exfalso
            rcases (hI4 (r.1, y)).mp hy with hyP | ⟨e, he, heq⟩
            · have hrmin : r.1 ∈ minimalCols H₁ := by
                rw [mem_minimalCols]; convert hrH₁ using 1; exact Prod.ext rfl hr0.symm
              have := hsep r.1 (mem_heapCols.mpr ⟨y, hyP⟩) r.1 hrmin; omega
            · obtain ⟨j, hj, he_eq⟩ := htake_sub (hI3 ▸ List.mem_map_of_mem he)
              have hjM : j < M.length := by omega
              have hle := (List.pairwise_iff_getElem.mp hMle) j k hjM hkM hj
              have hne := (List.pairwise_iff_getElem.mp hMnod) j k hjM hkM hj
              rw [he_eq] at hle hne
              have he0 : e.1.2 = 0 := by dsimp [r] at hr0 hle; omega
              have hdiff := (isDimerHeap_iff.mp hH₁S.isDimerHeap).1 e.1
                ((hMmem e.1).mp (he_eq ▸ List.getElem_mem hjM)) r hrH₁ hne (by omega)
              have hfst : e.1.1 = r.1 := (Prod.mk.inj heq).1
              omega
        · obtain ⟨s, hsH₁, hs_y, hs_x⟩ := (isDimerHeap_iff.mp hH₁S.isDimerHeap).2 r hrH₁ hrpos
          have hs_ne : s.1 ≠ r.1 := fun h ↦ by
            have := (isStrictHeap_iff.mp hH₁S).2 s hsH₁
            rw [show (s.1, s.2 + 1) = r by ext <;> simp [h, hs_y]] at this
            exact this hrH₁
          have hs_abs : (r.1 - s.1).natAbs = 1 := by omega
          obtain ⟨j, hjM, hs_eq⟩ := List.mem_iff_getElem.mp ((hMmem s).mpr hsH₁)
          have hjk : j < k := by
            by_contra hkj; rcases eq_or_lt_of_le (not_lt.mp hkj) with rfl | hkj'
            · dsimp [r] at hs_y; rw [hs_eq] at hs_y; omega
            · have hle := (List.pairwise_iff_getElem.mp hMle) k j hkM hjM hkj'
              rw [hs_eq] at hle; dsimp [r] at hs_y; omega
          obtain ⟨hJ1, _, _, _, _, _, _⟩ := ih j (by omega) (by omega)
          set stJ := (M.take j).foldl dropPairsStep (P, [])
          have hj_take : M.take (j + 1) = M.take j ++ [s] := by
            have hget : M[j]? = some s := by
              change (heapSortedPairs H₁)[j]? = some s
              rw [List.getElem?_eq_getElem hjM, hs_eq]
            rw [List.take_add_one, hget]; rfl
          have hstJ_mem : (s.1, dropHeight stJ.1 s.1) ∈ st.1 := by
            have hl : M.take k = M.take (j + 1) ++ (M.take k).drop (j + 1) := by
              have h1 := (List.take_append_drop (j + 1) (M.take k)).symm
              rwa [List.take_take, min_eq_left (by omega)] at h1
            have h1 := (ih (j + 1) (by omega) (by omega)).1
            have hst_eq : st.1 = dropOnTop ((M.take (j + 1)).foldl dropPairsStep (P, [])).1
                (((M.take k).drop (j + 1)).map Prod.fst) := by
              conv_lhs => rw [hI1, hl, List.map_append, dropOnTop_append, ← h1]
            rw [hst_eq]; apply subset_dropOnTop
            rw [h1, hj_take, List.map_append, List.map_singleton, dropOnTop_append,
              dropOnTop_cons, dropOnTop_nil, ← hJ1]
            exact mem_dropOneDimer.mpr (Or.inl rfl)
          have hsup_s : dropHeight stJ.1 s.1 + 1 ≤ dropHeight st.1 r.1 :=
            le_dropHeight_of_mem hstJ_mem (by dsimp; omega)
          refine ⟨fun h ↦ by omega, fun y hy ↦ ?_, fun _ ↦ by omega⟩
          have hy_J : (r.1, y) ∈ stJ.1 := by
            have hl_eq : M.take k = M.take j ++ s :: (M.take k).drop (j + 1) := by
              have hdrop := List.take_append_drop j (M.take k)
              rw [List.take_take, min_eq_left (by omega)] at hdrop
              have hlen : j < (M.take k).length := by rw [List.length_take]; omega
              have hhead : (M.take k).drop j = s :: (M.take k).drop (j + 1) := by
                rw [List.drop_eq_getElem_cons hlen, List.getElem_take, hs_eq]
              rw [← hhead, hdrop]
            have hy_drop : (r.1, y) ∈ dropOnTop (dropOneDimer stJ.1 s.1)
                (((M.take k).drop (j + 1)).map Prod.fst) := by
              rw [← dropOnTop_cons, ← List.map_cons, hJ1, ← dropOnTop_append, ← List.map_append,
                ← hl_eq, ← hI1]
              exact hy
            have hne_cols : ∀ z ∈ ((M.take k).drop (j + 1)).map Prod.fst, z ≠ r.1 := by
              intro z hz; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
              obtain ⟨m, hm, hqm⟩ := List.mem_iff_getElem.mp hq
              have hlen : j + 1 + m < k := by
                rw [List.length_drop, List.length_take] at hm
                have : min k M.length = k := min_eq_left (by omega)
                omega
              have hjmM : j + 1 + m < (heapSortedPairs H₁).length :=
                Nat.lt_trans hlen hkM
              have hkM' : k < (heapSortedPairs H₁).length := hkM
              have hget : (heapSortedPairs H₁)[j + 1 + m]'hjmM = q := by
                change M[j + 1 + m] = q
                rw [← hqm, List.getElem_drop, List.getElem_take]
              intro hqr
              have h1 := (List.pairwise_iff_getElem.mp hMpair) j (j + 1 + m) hjM
                hjmM (by omega)
              have h2 := (List.pairwise_iff_getElem.mp hMpair) (j + 1 + m) k hjmM
                hkM' hlen
              have hr_eq : (heapSortedPairs H₁)[k] = r := rfl
              rw [hs_eq, hget] at h1; rw [hget, hr_eq] at h2
              have h1' := h1 (by omega); have h2' := h2 (by omega)
              omega
            rcases mem_dropOneDimer.mp (mem_dropOnTop_of_forall_ne hne_cols hy_drop) with heq | hJ
            · exact absurd (Prod.mk.inj heq).1 hs_ne.symm
            · exact hJ
          have hle_s : y + 1 ≤ dropHeight stJ.1 s.1 :=
            le_dropHeight_of_mem hy_J (by dsimp; omega)
          omega
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [dropPairsStep]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.map_singleton, dropOnTop_append, dropOnTop_cons,
          dropOnTop_nil, hI1]
      · refine isStrictHeap_iff.mpr ⟨hI2.isDimerHeap.dropOneDimer r.1, fun p hp hup ↦ ?_⟩
        rcases mem_dropOneDimer.mp hp with rfl | hp' <;>
          rcases mem_dropOneDimer.mp hup with hup' | hup'
        · simp at hup'
        · have := le_dropHeight_of_mem hup' (x := r.1) (by simp); omega
        · have hpx : p.1 = r.1 := (Prod.mk.inj hup').1
          have hpy : p.2 + 1 = dropHeight st.1 r.1 := (Prod.mk.inj hup').2
          have hp_eq : p = (r.1, p.2) := Prod.ext hpx rfl
          have := hdrop_spec.2.1 p.2 (hp_eq ▸ hp'); omega
        · exact (isStrictHeap_iff.mp hI2).2 p hp' hup'
      · rw [List.map_append, List.map_singleton, hI3]
      · intro p; simp only [mem_dropOneDimer, List.mem_append, List.mem_singleton]
        rw [hI4 p]
        constructor
        · rintro (rfl | hpP | ⟨e, he, rfl⟩)
          · right; exact ⟨(r, dropHeight st.1 r.1), Or.inr rfl, rfl⟩
          · left; exact hpP
          · right; exact ⟨e, Or.inl he, rfl⟩
        · rintro (hpP | ⟨e, he | rfl, rfl⟩)
          · right; exact Or.inl hpP
          · right; exact Or.inr ⟨e, he, rfl⟩
          · left; rfl
      · intro e he; rcases List.mem_append.mp he with he' | he'
        · exact hI5 e he'
        · rw [List.mem_singleton.mp he']; exact ⟨hdrop_spec.1, hdrop_spec.2.2⟩
      · intro e he b hb hbx; rcases List.mem_append.mp he with he' | he'
        · exact hI6 e he' b hb hbx
        · rw [List.mem_singleton.mp he'] at hbx ⊢
          have hb_st : b ∈ st.1 := (hI4 b).mpr (Or.inl hb)
          have hle := le_dropHeight_of_mem hb_st (x := r.1) (by dsimp at hbx; omega)
          change b.2 < dropHeight st.1 r.1; omega
      · rw [List.pairwise_append]
        refine ⟨hI7, List.pairwise_singleton _ _, fun e₁ he₁ e₂ he₂ hx ↦ ?_⟩
        rw [List.mem_singleton.mp he₂] at hx ⊢
        have he₁_st : (e₁.1.1, e₁.2) ∈ st.1 := (hI4 _).mpr (Or.inr ⟨e₁, he₁, rfl⟩)
        have hle := le_dropHeight_of_mem he₁_st (x := r.1) (by dsimp at hx ⊢; omega)
        change e₁.2 < dropHeight st.1 r.1; omega

theorem dropOnTop_strictPyramid_spec {P H₁ : Finset (ℤ × ℕ)} (hPS : IsStrictHeap P)
    (hPmin : minimalDimers P = {(0, 0)}) (hH₁S : IsStrictHeap H₁)
    (hsep : ∀ x ∈ heapCols P, ∀ m ∈ minimalCols H₁, m + 2 ≤ x) :
    let H := dropOnTop P (heapSortedCols H₁)
    IsStrictHeap H ∧ H.card = P.card + H₁.card ∧ heapCols H = heapCols P ∪ heapCols H₁ ∧
      minimalDimers H = insert (0, 0) (minimalDimers H₁) ∧ (0, 0) ∉ minimalDimers H₁ ∧
      minimalCols H = insert 0 (minimalCols H₁) ∧ (∀ x ∈ minimalCols H, x ≤ 0) ∧
      (minimalDimers H).card = (minimalDimers H₁).card + 1 ∧
      rightPyramidFactor H = P ∧ leftSubHeap H = H₁ := by
  set M := heapSortedPairs H₁
  obtain ⟨hMmap, _, hMmem, _⟩ :=
    heapSortedPairs_subset_spec hH₁S.isDimerHeap Finset.Subset.rfl
  have hMle : M.Pairwise (fun a b ↦ a.2 ≤ b.2) := heapSortedPairs_pairwise_le H₁
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7⟩ :=
    dropPairsStep_trace_inv hPS hH₁S hsep M.length le_rfl
  rw [List.take_length] at hI1 hI2 hI3 hI4 hI5 hI6 hI7
  set T := (M.foldl dropPairsStep (P, [])).2
  set H := dropOnTop P (heapSortedCols H₁)
  have hH_eq : (M.foldl dropPairsStep (P, [])).1 = H := by rw [hI1, hMmap]
  rw [hH_eq] at hI2 hI4
  have hS : IsStrictHeap H := hI2
  have hcard : H.card = P.card + H₁.card := by
    rw [dropOnTop_card, length_heapSortedCols_of_isDimerHeap hH₁S.isDimerHeap]
  have hcols : heapCols H = heapCols P ∪ heapCols H₁ := by
    rw [heapCols_dropOnTop, toFinset_heapSortedCols_of_isDimerHeap hH₁S.isDimerHeap]
  have h0P : (0, 0) ∈ P :=
    (mem_minimalDimers.mp (hPmin ▸ Finset.mem_singleton_self (0, 0))).1
  have hmin_eq : minimalDimers H = insert (0, 0) (minimalDimers H₁) := by
    ext ⟨x, y⟩; simp only [mem_minimalDimers, hI4, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨hxP | ⟨e, he, he1x, he2⟩, rfl⟩
      · have h0 := mem_minimalDimers.mpr ⟨hxP, rfl⟩
        rw [hPmin, Finset.mem_singleton] at h0; exact Or.inl (Prod.mk.inj h0)
      · right
        have he1 : e.1.2 = 0 := by
          by_contra hne0; have := (hI5 e he).2 (Nat.pos_of_ne_zero hne0); omega
        have heH₁ := (hMmem e.1).mp (show e.1 ∈ M from hI3 ▸ List.mem_map_of_mem he)
        exact ⟨(Prod.ext he1x he1 : e.1 = (x, 0)) ▸ heH₁, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hxH₁, rfl⟩)
      · exact ⟨Or.inl h0P, rfl⟩
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp (by rw [hI3]; exact (hMmem (x, 0)).mpr hxH₁)
        have he0 : e.2 = 0 := (hI5 e he).1 (by rw [heq])
        exact ⟨Or.inr ⟨e, he, by simp [heq, he0]⟩, rfl⟩
  have h0_notMem : (0, 0) ∉ minimalDimers H₁ := fun h0 ↦ by
    have := hsep 0 (mem_heapCols.mpr ⟨0, h0P⟩) 0 (mem_minimalCols.mpr (mem_minimalDimers.mp h0).1)
    omega
  have hminCols : minimalCols H = insert 0 (minimalCols H₁) := by
    ext x; simp only [mem_minimalCols, Finset.mem_insert]
    simpa [mem_minimalDimers] using Finset.ext_iff.mp hmin_eq (x, 0)
  have hmin_nonpos : ∀ x ∈ minimalCols H, x ≤ 0 := by
    intro x hx; rcases Finset.mem_insert.mp (hminCols ▸ hx) with rfl | hx
    · exact le_rfl
    · have := hsep 0 (mem_heapCols.mpr ⟨0, h0P⟩) x hx; omega
  have hminCard : (minimalDimers H).card = (minimalDimers H₁).card + 1 := by
    rw [hmin_eq, Finset.card_insert_of_notMem h0_notMem]
  have hleftMin : leftMinDimers H = minimalDimers H₁ := by
    have h0 : (0 : ℤ) ∈ minimalCols H := hminCols ▸ Finset.mem_insert_self 0 _
    have hne : (minimalCols H).Nonempty := ⟨0, h0⟩
    have hmax : (minimalCols H).max' hne = 0 :=
      le_antisymm (hmin_nonpos _ (Finset.max'_mem _ hne)) (Finset.le_max' _ 0 h0)
    rw [leftMinDimers_def]; simp only [hne, ↓reduceDIte, hmax, hmin_eq,
      Finset.erase_insert h0_notMem]
  set Hdrop := (T.map fun e ↦ (e.1.1, e.2)).toFinset
  have hdisj : Disjoint P Hdrop := Finset.disjoint_left.mpr fun p hpP hpD ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpD)
    have := hI6 e he _ hpP (by simp); omega
  have hH_union : H = P ∪ Hdrop := by
    ext p; dsimp only [Hdrop]; simp only [hI4, Finset.mem_union, List.mem_toFinset, List.mem_map]
  have hU_eq : upperCone H (leftMinDimers H) = Hdrop := by
    rw [hleftMin]; ext p; rw [mem_upperCone]
    constructor
    · rintro ⟨_, hr⟩
      induction hr with
      | @base q hq hqmin =>
        have hqnotP : q ∉ P := fun hqP ↦ by
          have h0 := mem_minimalDimers.mp hqmin
          have := hsep q.1 (mem_heapCols.mpr ⟨q.2, hqP⟩) q.1 (mem_minimalCols.mpr (h0.2 ▸ h0.1))
          omega
        exact (Finset.mem_union.mp (hH_union ▸ hq)).resolve_left hqnotP
      | @step a b hr_a hbH hy hx ih =>
        rcases Finset.mem_union.mp (hH_union ▸ hbH) with hbP | hbD
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (ih hr_a.mem))
          have := hI6 e he b hbP (by dsimp at *; omega); omega
        · exact hbD
    · intro hpD
      refine ⟨hH_union ▸ Finset.mem_union_right P hpD, ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpD)
      have hreach_aux : ∀ y : ℕ, ∀ e : (ℤ × ℕ) × ℕ, e ∈ T → e.1.2 = y →
          ReachableInHeap H (minimalDimers H₁) (e.1.1, e.2) := by
        intro y; induction y using Nat.strong_induction_on with
        | ind y ihy =>
          intro e he hy_eq; subst hy_eq
          rcases Nat.eq_zero_or_pos e.1.2 with hy0 | hypos
          · have he0 : e.2 = 0 := (hI5 e he).1 hy0
            have heH₁ := (hMmem e.1).mp (show e.1 ∈ M from hI3 ▸ List.mem_map_of_mem he)
            have he_eq : (e.1.1, e.2) = e.1 := Prod.ext rfl (he0.trans hy0.symm)
            exact .base (hH_union ▸ Finset.mem_union_right P
              (List.mem_toFinset.mpr (List.mem_map_of_mem he)))
              (mem_minimalDimers.mpr ⟨he_eq ▸ heH₁, he0⟩)
          · have heH₁ := (hMmem e.1).mp (show e.1 ∈ M from hI3 ▸ List.mem_map_of_mem he)
            obtain ⟨s, hsH₁, hsy, hsx⟩ := (isDimerHeap_iff.mp hH₁S.isDimerHeap).2 e.1 heH₁ hypos
            obtain ⟨e_s, he_s, hse⟩ := List.mem_map.mp (by rw [hI3]; exact (hMmem s).mpr hsH₁)
            have hr_s := ihy s.2 (by omega) e_s he_s (congrArg Prod.snd hse)
            have he_lt : e_s.2 < e.2 := by
              have hidx_lt : ∀ {l : List ((ℤ × ℕ) × ℕ)} {a b : (ℤ × ℕ) × ℕ},
                  (l.map Prod.fst).Pairwise (fun u v ↦ u.2 ≤ v.2) →
                  l.Pairwise (fun u v ↦ (u.1.1 - v.1.1).natAbs ≤ 1 → u.2 < v.2) →
                  a ∈ l → b ∈ l → a.1.2 < b.1.2 → (a.1.1 - b.1.1).natAbs ≤ 1 → a.2 < b.2 := by
                intro l a b hle hpair ha hb hlt hab
                induction l with
                | nil => contradiction
                | cons c l ihl =>
                  rw [List.map_cons, List.pairwise_cons] at hle
                  rw [List.pairwise_cons] at hpair
                  rcases List.mem_cons.mp ha with rfl | ha' <;>
                    rcases List.mem_cons.mp hb with rfl | hb'
                  · omega
                  · exact hpair.1 b hb' hab
                  · have := hle.1 a.1 (List.mem_map_of_mem ha'); omega
                  · exact ihl hle.2 hpair.2 ha' hb'
              exact hidx_lt (hI3.symm ▸ hMle) hI7 he_s he (by rw [hse]; omega) (by rw [hse]; omega)
            exact .step hr_s (hH_union ▸ Finset.mem_union_right P
              (List.mem_toFinset.mpr (List.mem_map_of_mem he))) he_lt (by rw [hse]; exact hsx)
      exact hreach_aux e.1.2 e he rfl
  have hPk : rightPyramidFactor H = P := by
    rw [rightPyramidFactor_def, hU_eq, hH_union, Finset.union_sdiff_cancel_right hdisj]
  have hH₁_eq : leftSubHeap H = H₁ := by
    rw [leftSubHeap_def, hU_eq, reDrop_def]
    set Ldrop := T.map fun e ↦ (e.1.1, e.2)
    have hL_map : Ldrop.map Prod.fst = heapSortedCols H₁ := by
      have h1 : Ldrop.map Prod.fst = (T.map Prod.fst).map Prod.fst := by
        rw [List.map_map, List.map_map]; rfl
      rw [h1, hI3]; exact hMmap
    have hL_nodup : Ldrop.Nodup := by
      have hpairL : Ldrop.Pairwise (fun a b ↦ (a.1 - b.1).natAbs ≤ 1 → a.2 < b.2) := by
        rw [List.pairwise_map]; exact hI7
      rw [List.pairwise_iff_getElem] at hpairL
      rw [List.nodup_iff_getElem?_ne_getElem?]
      intro i j hij hj heq
      have hiL : i < Ldrop.length := by omega
      have hget : Ldrop[i] = Ldrop[j] := by
        rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hj] at heq
        exact Option.some.inj heq
      have := hpairL i j hiL hj hij (by rw [hget]; simp)
      rw [hget] at this; exact lt_irrefl _ this
    have hL_pair : Ldrop.Pairwise (fun a b ↦ (a.1 - b.1).natAbs ≤ 1 → (a.2 : ℤ) < (b.2 : ℤ)) := by
      rw [List.pairwise_map]; exact hI7.imp fun h hab ↦ by exact_mod_cast h hab
    obtain ⟨hD_map, hD_nod, hD_mem, hD_pair⟩ :=
      heapSortedPairs_subset_spec hS.isDimerHeap (hH_union ▸ Finset.subset_union_right)
    have hdrop_eq := dropOnTop_eq_of_relOrder Prod.fst (fun p : ℤ × ℕ ↦ (p.2 : ℤ))
      hL_nodup hD_nod (fun p ↦ List.mem_toFinset.symm.trans (hD_mem p).symm) hL_pair hD_pair ∅
    rw [dropOnTop_empty, dropOnTop_empty, hL_map, hD_map] at hdrop_eq
    rw [← hdrop_eq, dropDimers_sorted_eq_self hH₁S.isDimerHeap]
  exact ⟨hS, hcard, hcols, hmin_eq, h0_notMem, hminCols, hmin_nonpos, hminCard, hPk, hH₁_eq⟩

end Papers.arxiv_2406_16417
