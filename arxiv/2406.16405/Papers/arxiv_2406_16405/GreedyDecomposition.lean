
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

public import Papers.arxiv_2406_16405.Greedy

/-!
# Suffix Decomposition and Boundary Transition Lemmas for the Greedy Gray Code Algorithm

This module develops the structural invariance and suffix-decomposition properties of the greedy
Gray code algorithm (`greedyAux` and `greedyList`, Definition 1.1 of `arXiv:2406.16405`):

1. **Invariants of `greedyAux` and `greedyList`**:
   - Fuel independence (`greedyAux_eq_of_card_sdiff_le`), duplicate-freeness (`nodup_greedyList`),
     membership in `S` (`mem_S_of_mem_greedyList`), homogeneous chain property
     (`isChain_greedyList`), terminal exhaustion (`greedyNext_getLast_greedyList_eq_none`), and
     the Gray code criterion (`isHomogeneousGrayCode_greedyList_iff`).
2. **Universal Prefix-Priority and Suffix Decomposition**:
   - `strictPairLex_of_isHomogeneousMove_append`: any homogeneous move inside a prefix `w` has
     strictly higher `StrictPairLex` priority than any homogeneous move on `w ++ s` touching `s`.
   - `greedyList_append_eq_map`: one-phase suffix-lifting theorem for `greedyList`.
   - `greedyList_append_eq_map_append_map`: two-phase suffix-decomposition theorem for
     `greedyList`.
3. **Boundary Transition Lemmas**:
   - `greedyNext_append_false_of_none`: unique homogeneous transition from `w₁ ++ [false]` where
     `w₁ = x ++ [true] ++ 0^r` to `x ++ [false] ++ 0^r ++ [true]`.
   - `greedyNext_append_true_true_eq_none`: absorbing termination at `x ++ [true, true]`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16405

open Finset

private lemma getLast?_append_singleton {α : Type*} (u : List α) (b : α) :
    (u ++ [b]).getLast? = some b := by
  simp

private lemma append_singleton_ne_nil {α : Type*} (u : List α) (b : α) :
    u ++ [b] ≠ [] := by
  simp

/-! ## Basic Invariants of `greedyAux` and `greedyList` -/

@[simp]
lemma greedyAux_zero (S : Finset (List Bool)) (L : List (List Bool)) (w : List Bool) :
    greedyAux S 0 L w = L :=
  rfl

lemma greedyAux_of_greedyNext_eq_none {S : Finset (List Bool)} {L : List (List Bool)}
    {w : List Bool} (fuel : ℕ) (h : greedyNext S L w = none) :
    greedyAux S fuel L w = L := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [greedyAux_succ, h]

lemma greedyAux_succ_of_greedyNext_eq_some {S : Finset (List Bool)} {L : List (List Bool)}
    {w w' : List Bool} (fuel : ℕ) (h : greedyNext S L w = some w') :
    greedyAux S (fuel + 1) L w = greedyAux S fuel (L ++ [w']) w' := by
  simp [greedyAux_succ, h]

lemma greedyAux_eq_of_card_sdiff_le {S : Finset (List Bool)} :
    ∀ {n : ℕ} {L : List (List Bool)} {w : List Bool} {fuel₁ fuel₂ : ℕ},
      (S \ L.toFinset).card ≤ n → n ≤ fuel₁ → n ≤ fuel₂ →
      greedyAux S fuel₁ L w = greedyAux S fuel₂ L w
  | 0, L, w, fuel₁, fuel₂, hcard, _, _ => by
    have hnone : greedyNext S L w = none := by
      rw [greedyNext_eq_none_iff]
      intro i j _ hs
      have hempty : S \ L.toFinset = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      by_contra hnv
      have hmem : swapBits w i j ∈ S \ L.toFinset :=
        mem_sdiff.mpr ⟨hs, by simpa using hnv⟩
      rw [hempty] at hmem
      exact notMem_empty _ hmem
    rw [greedyAux_of_greedyNext_eq_none fuel₁ hnone,
      greedyAux_of_greedyNext_eq_none fuel₂ hnone]
  | n + 1, L, w, fuel₁, fuel₂, hcard, hf₁, hf₂ => by
    cases hnext : greedyNext S L w with
    | none =>
      rw [greedyAux_of_greedyNext_eq_none fuel₁ hnext,
        greedyAux_of_greedyNext_eq_none fuel₂ hnext]
    | some w' =>
      cases fuel₁ with
      | zero => omega
      | succ f₁ =>
        cases fuel₂ with
        | zero => omega
        | succ f₂ =>
          rw [greedyAux_succ_of_greedyNext_eq_some f₁ hnext,
            greedyAux_succ_of_greedyNext_eq_some f₂ hnext]
          rcases greedyNext_eq_some_iff.mp hnext with ⟨i, j, rfl, hval, _⟩
          rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨_, hs, hnv⟩
          have hw'_mem : swapBits w i j ∈ S \ L.toFinset :=
            mem_sdiff.mpr ⟨hs, by simpa using hnv⟩
          have hsdiff : S \ (L ++ [swapBits w i j]).toFinset =
              (S \ L.toFinset).erase (swapBits w i j) := by
            ext u
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, mem_sdiff, mem_union, mem_singleton, not_or, mem_erase]
            tauto
          have hcard' : (S \ (L ++ [swapBits w i j]).toFinset).card ≤ n := by
            rw [hsdiff, card_erase_of_mem hw'_mem]
            have hpos : 0 < (S \ L.toFinset).card := card_pos.mpr ⟨_, hw'_mem⟩
            omega
          exact greedyAux_eq_of_card_sdiff_le hcard' (by omega) (by omega)

lemma nodup_greedyAux {S : Finset (List Bool)} :
    ∀ (fuel : ℕ) {L : List (List Bool)} {w : List Bool},
      L.Nodup → (greedyAux S fuel L w).Nodup
  | 0, _, _, hL => hL
  | fuel + 1, L, w, hL => by
    cases hnext : greedyNext S L w with
    | none => simpa [greedyAux_succ, hnext] using hL
    | some w' =>
      rw [greedyAux_succ_of_greedyNext_eq_some fuel hnext]
      rcases greedyNext_eq_some_iff.mp hnext with ⟨i, j, rfl, hval, _⟩
      rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨_, _, hnv⟩
      exact nodup_greedyAux fuel (List.nodup_append.mpr ⟨hL, List.nodup_singleton _,
        fun x hx y hy heq => by
          simp only [List.mem_singleton] at hy
          subst hy heq
          exact hnv hx⟩)

lemma mem_S_of_mem_greedyAux {S : Finset (List Bool)} :
    ∀ (fuel : ℕ) {L : List (List Bool)} {w : List Bool},
      (∀ u ∈ L, u ∈ S) → ∀ u ∈ greedyAux S fuel L w, u ∈ S
  | 0, _, _, hL => hL
  | fuel + 1, L, w, hL => by
    cases hnext : greedyNext S L w with
    | none => simpa [greedyAux_succ, hnext] using hL
    | some w' =>
      rw [greedyAux_succ_of_greedyNext_eq_some fuel hnext]
      rcases greedyNext_eq_some_iff.mp hnext with ⟨i, j, rfl, hval, _⟩
      rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨_, hs, _⟩
      refine mem_S_of_mem_greedyAux fuel (fun u hu => ?_)
      rcases List.mem_append.mp hu with huL | hu'
      · exact hL u huL
      · simp only [List.mem_singleton] at hu'
        exact hu' ▸ hs

lemma isChain_greedyAux {S : Finset (List Bool)} :
    ∀ (fuel : ℕ) {L : List (List Bool)} {w : List Bool},
      L ≠ [] → L.getLast? = some w → L.IsChain HomogeneousTransposition →
      (greedyAux S fuel L w).IsChain HomogeneousTransposition
  | 0, _, _, _, _, hL => hL
  | fuel + 1, L, w, _, hlast, hchain => by
    cases hnext : greedyNext S L w with
    | none => simpa [greedyAux_succ, hnext] using hchain
    | some w' =>
      rw [greedyAux_succ_of_greedyNext_eq_some fuel hnext]
      rcases greedyNext_eq_some_iff.mp hnext with ⟨i, j, rfl, hval, _⟩
      rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨hm, _, _⟩
      have hchain' : (L ++ [swapBits w i j]).IsChain HomogeneousTransposition := by
        rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [hlast, Option.mem_def, Option.some.injEq] at hx
        subst hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact ⟨i, j, hm, rfl⟩
      exact isChain_greedyAux fuel (append_singleton_ne_nil L _)
        (getLast?_append_singleton L _) hchain'

lemma greedyAux_ne_nil {S : Finset (List Bool)} :
    ∀ (fuel : ℕ) {L : List (List Bool)} {w : List Bool},
      L ≠ [] → greedyAux S fuel L w ≠ []
  | 0, _, _, hne => hne
  | fuel + 1, L, w, hne => by
    cases hnext : greedyNext S L w with
    | none => simpa [greedyAux_succ, hnext] using hne
    | some w' =>
      rw [greedyAux_succ_of_greedyNext_eq_some fuel hnext]
      exact greedyAux_ne_nil fuel (append_singleton_ne_nil L w')

lemma head?_greedyAux {S : Finset (List Bool)} :
    ∀ (fuel : ℕ) {L : List (List Bool)} {w : List Bool},
      L ≠ [] → (greedyAux S fuel L w).head? = L.head?
  | 0, _, _, _ => rfl
  | fuel + 1, L, w, hne => by
    cases hnext : greedyNext S L w with
    | none => simp [greedyAux_succ, hnext]
    | some w' =>
      rw [greedyAux_succ_of_greedyNext_eq_some fuel hnext,
        head?_greedyAux fuel (append_singleton_ne_nil L w'),
        List.head?_append_of_ne_nil _ hne]

lemma greedyNext_getLast_greedyAux_eq_none {S : Finset (List Bool)} :
    ∀ {fuel : ℕ} {L : List (List Bool)} {w : List Bool} (hne : L ≠ []),
      (S \ L.toFinset).card ≤ fuel → L.getLast? = some w →
      greedyNext S (greedyAux S fuel L w)
        ((greedyAux S fuel L w).getLast (greedyAux_ne_nil fuel hne)) = none
  | 0, L, w, hne, hcard, hlast => by
    have hnone : greedyNext S L w = none := by
      rw [greedyNext_eq_none_iff]
      intro i j _ hs
      have hempty : S \ L.toFinset = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      by_contra hnv
      have hmem : swapBits w i j ∈ S \ L.toFinset :=
        mem_sdiff.mpr ⟨hs, by simpa using hnv⟩
      rw [hempty] at hmem
      exact notMem_empty _ hmem
    have hw : L.getLast hne = w :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    simpa [greedyAux_zero, hw] using hnone
  | fuel + 1, L, w, hne, hcard, hlast => by
    cases hnext : greedyNext S L w with
    | none =>
      have hw : L.getLast hne = w :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      simp [greedyAux_succ, hnext, hw]
    | some w' =>
      rcases greedyNext_eq_some_iff.mp hnext with ⟨i, j, rfl, hval, _⟩
      rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨_, hs, hnv⟩
      have hw'_mem : swapBits w i j ∈ S \ L.toFinset :=
        mem_sdiff.mpr ⟨hs, by simpa using hnv⟩
      have hsdiff : S \ (L ++ [swapBits w i j]).toFinset =
          (S \ L.toFinset).erase (swapBits w i j) := by
        ext u
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, mem_sdiff, mem_union, mem_singleton, not_or, mem_erase]
        tauto
      have hcard' : (S \ (L ++ [swapBits w i j]).toFinset).card ≤ fuel := by
        rw [hsdiff, card_erase_of_mem hw'_mem]
        have hpos : 0 < (S \ L.toFinset).card := card_pos.mpr ⟨_, hw'_mem⟩
        omega
      have hrec := greedyNext_getLast_greedyAux_eq_none
        (append_singleton_ne_nil L _) hcard' (getLast?_append_singleton L _)
      simpa [greedyAux_succ, hnext] using hrec

lemma nodup_greedyList (S : Finset (List Bool)) (α : List Bool) :
    (greedyList S α).Nodup := by
  rw [greedyList_def]
  split_ifs
  · exact nodup_greedyAux S.card (List.nodup_singleton α)
  · exact List.Pairwise.nil

lemma mem_S_of_mem_greedyList {S : Finset (List Bool)} {α w : List Bool}
    (hw : w ∈ greedyList S α) : w ∈ S := by
  rw [greedyList_def] at hw
  split_ifs at hw with hα
  · exact mem_S_of_mem_greedyAux S.card (fun u hu => by
      simp only [List.mem_singleton] at hu
      exact hu ▸ hα) w hw
  · simp at hw

lemma isChain_greedyList (S : Finset (List Bool)) (α : List Bool) :
    (greedyList S α).IsChain HomogeneousTransposition := by
  rw [greedyList_def]
  split_ifs
  · exact isChain_greedyAux S.card (List.cons_ne_nil α []) rfl (List.isChain_singleton α)
  · exact List.IsChain.nil

lemma greedyList_ne_nil {S : Finset (List Bool)} {α : List Bool} (hα : α ∈ S) :
    greedyList S α ≠ [] := by
  simp only [greedyList_def, hα, ↓reduceIte]
  exact greedyAux_ne_nil S.card (List.cons_ne_nil α [])

lemma head?_greedyList {S : Finset (List Bool)} {α : List Bool} (hα : α ∈ S) :
    (greedyList S α).head? = some α := by
  simp only [greedyList_def, hα, ↓reduceIte]
  exact head?_greedyAux S.card (List.cons_ne_nil α [])

lemma mem_greedyList_self {S : Finset (List Bool)} {α : List Bool} (hα : α ∈ S) :
    α ∈ greedyList S α :=
  List.mem_of_head? (head?_greedyList hα)

lemma greedyNext_getLast_greedyList_eq_none {S : Finset (List Bool)} {α : List Bool}
    (hα : α ∈ S) :
    greedyNext S (greedyList S α) ((greedyList S α).getLast (greedyList_ne_nil hα)) = none := by
  have hcard : (S \ ([α] : List (List Bool)).toFinset).card ≤ S.card :=
    card_le_card sdiff_subset
  have h := greedyNext_getLast_greedyAux_eq_none (List.cons_ne_nil α []) hcard rfl
  simpa [greedyList_def, hα] using h

/-- For $\alpha \in S$, `greedyList S α` is a homogeneous Gray code for $S$ iff every word of $S$
appears in `greedyList S α`. -/
lemma isHomogeneousGrayCode_greedyList_iff {S : Finset (List Bool)} {α : List Bool} :
    IsHomogeneousGrayCode S (greedyList S α) ↔ ∀ w ∈ S, w ∈ greedyList S α := by
  rw [isHomogeneousGrayCode_def]
  refine ⟨fun h w hw => (h.2.1 w).mpr hw, fun h => ⟨nodup_greedyList S α,
    fun w => ⟨mem_S_of_mem_greedyList, h w⟩, isChain_greedyList S α⟩⟩

instance instDecidableIsHomogeneousGrayCodeGreedyList (S : Finset (List Bool)) (α : List Bool) :
    Decidable (IsHomogeneousGrayCode S (greedyList S α)) :=
  decidable_of_iff (∀ w ∈ S, w ∈ greedyList S α) isHomogeneousGrayCode_greedyList_iff.symm

/-! ## Universal Prefix-Priority and Suffix-Decomposition of `greedyList` -/

/-- **Universal Prefix-Priority Theorem**: Any homogeneous transposition `(i₀, j₀)` inside a prefix
`w` has strictly higher `StrictPairLex` priority than any homogeneous transposition `(i, j)` on
`w ++ s` that touches the suffix `s` (`i ≥ w.length ∨ j ≥ w.length`). -/
theorem strictPairLex_of_isHomogeneousMove_append {w s : List Bool} {i₀ j₀ i j : ℕ}
    (h₀ : IsHomogeneousMove w i₀ j₀) (h : IsHomogeneousMove (w ++ s) i j)
    (h_out : ¬ (i < w.length ∧ j < w.length)) :
    StrictPairLex (i₀, j₀) (i, j) := by
  have hi₀ : i₀ < w.length := h₀.1
  have hj₀ : j₀ < w.length := h₀.2.1
  rcases lt_or_ge i w.length with hi | hi_ge
  · have hj_ge : w.length ≤ j := by omega
    have hi₀_le : i₀ ≤ i := by
      by_contra hlt
      have hi_lt : i < i₀ := by omega
      have hmin : min i j < i₀ := by omega
      have hmax : i₀ < max i j := by omega
      have hmid := h.2.2.2.2 i₀ hmin hmax
      rw [List.getElem?_append_left hi₀, h₀.2.2.1] at hmid
      cases hmid
    rcases lt_or_eq_of_le hi₀_le with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
  · exact Or.inl (by omega)

/-- If `greedyNext S₀ L₀ w = some u'`, then on `S` with suffix `s` and any already-visited prefix
`V₀` containing no words with suffix `s`, `greedyNext` selects `some (u' ++ s)`. -/
lemma greedyNext_append_of_some {S₀ S : Finset (List Bool)} {s : List Bool} {m : ℕ}
    (h_mem : ∀ u : List Bool, u.length = m → (u ++ s ∈ S ↔ u ∈ S₀))
    {V₀ L₀ : List (List Bool)} (hV₀ : ∀ v ∈ V₀, ¬ s <:+ v)
    {w u' : List Bool} (hw : w.length = m)
    (hnext : greedyNext S₀ L₀ w = some u') :
    greedyNext S (V₀ ++ L₀.map (· ++ s)) (w ++ s) = some (u' ++ s) := by
  rcases greedyNext_eq_some_iff.mp hnext with ⟨i₀, j₀, rfl, hval₀, hmin₀⟩
  rcases isValidGreedyPair_eq_true_iff.mp hval₀ with ⟨hm₀, hs₀, hnv₀⟩
  rw [greedyNext_eq_some_iff]
  refine ⟨i₀, j₀, (swapBits_append_of_lt hm₀.1 hm₀.2.1).symm, ?_, ?_⟩
  · rw [isValidGreedyPair_eq_true_iff]
    rw [swapBits_append_of_lt hm₀.1 hm₀.2.1]
    refine ⟨(isHomogeneousMove_append_iff_of_lt hm₀.1 hm₀.2.1).mpr hm₀,
      (h_mem (swapBits w i₀ j₀) (by simp [hw])).mpr hs₀, ?_⟩
    rw [List.mem_append, not_or]
    refine ⟨fun hv => hV₀ _ hv ⟨swapBits w i₀ j₀, rfl⟩, ?_⟩
    rw [List.mem_map]
    rintro ⟨z, hz, heq⟩
    exact hnv₀ ((List.append_inj_left' heq rfl) ▸ hz)
  · intro i j hval
    rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨hm, hs, hnv⟩
    by_cases hin : i < w.length ∧ j < w.length
    · apply hmin₀ i j
      rw [isValidGreedyPair_eq_true_iff]
      rw [swapBits_append_of_lt hin.1 hin.2] at hs hnv
      refine ⟨(isHomogeneousMove_append_iff_of_lt hin.1 hin.2).mp hm,
        (h_mem (swapBits w i j) (by simp [hw])).mp hs, ?_⟩
      intro hmem
      apply hnv
      rw [List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨swapBits w i j, hmem, rfl⟩)
    · exact (strictPairLex_of_isHomogeneousMove_append hm₀ hm hin).pairLex

lemma greedyAux_append_lift {S₀ S : Finset (List Bool)} {s : List Bool} {m : ℕ}
    (hS₀_len : ∀ u ∈ S₀, u.length = m)
    (h_mem : ∀ u : List Bool, u.length = m → (u ++ s ∈ S ↔ u ∈ S₀))
    {V₀ : List (List Bool)} (hV₀ : ∀ v ∈ V₀, ¬ s <:+ v) :
    ∀ (fuel₀ : ℕ) {L₀ : List (List Bool)} {w : List Bool} (hne : L₀ ≠ []),
      L₀.getLast? = some w → w.length = m →
      ∃ d ≤ fuel₀, ∀ fuel ≥ d,
        greedyAux S fuel (V₀ ++ L₀.map (· ++ s)) (w ++ s) =
          greedyAux S (fuel - d) (V₀ ++ (greedyAux S₀ fuel₀ L₀ w).map (· ++ s))
            (((greedyAux S₀ fuel₀ L₀ w).getLast (greedyAux_ne_nil fuel₀ hne)) ++ s)
  | 0, L₀, w, hne, hlast, _ => by
    have hw_eq : L₀.getLast hne = w :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    refine ⟨0, le_rfl, fun fuel _ => ?_⟩
    simp [greedyAux_zero, hw_eq]
  | fuel₀ + 1, L₀, w, hne, hlast, hw => by
    cases hnext : greedyNext S₀ L₀ w with
    | none =>
      have hw_eq : L₀.getLast hne = w :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      refine ⟨0, Nat.zero_le _, fun fuel _ => ?_⟩
      simp [greedyAux_succ, hnext, hw_eq]
    | some w' =>
      have hnext_s := greedyNext_append_of_some h_mem hV₀ hw hnext
      have hw'_len : w'.length = m := by
        rcases greedyNext_eq_some_iff.mp hnext with ⟨i, j, rfl, hval, _⟩
        rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨_, hs, _⟩
        exact hS₀_len _ hs
      have hne' : L₀ ++ [w'] ≠ [] := append_singleton_ne_nil L₀ w'
      have hlast' : (L₀ ++ [w']).getLast? = some w' := getLast?_append_singleton L₀ w'
      rcases greedyAux_append_lift hS₀_len h_mem hV₀ fuel₀ hne' hlast' hw'_len with
        ⟨d', hd', hih⟩
      refine ⟨d' + 1, Nat.succ_le_succ hd', fun fuel hfuel => ?_⟩
      cases fuel with
      | zero => omega
      | succ f =>
        rw [greedyAux_succ_of_greedyNext_eq_some f hnext_s]
        have happ : (V₀ ++ L₀.map (· ++ s)) ++ [w' ++ s] =
            V₀ ++ (L₀ ++ [w']).map (· ++ s) := by
          simp [List.append_assoc]
        rw [happ, hih f (by omega)]
        simp [greedyAux_succ, hnext]

/-- **One-Phase Suffix-Decomposition Theorem**: If `α₁ ∈ S₁` and at the last word `w₁` of
`greedyList S₁ α₁`, `greedyNext S ((greedyList S₁ α₁).map (· ++ s₁)) (w₁ ++ s₁) = none`, then
`greedyList S (α₁ ++ s₁) = (greedyList S₁ α₁).map (· ++ s₁)`. -/
theorem greedyList_append_eq_map {S₁ S : Finset (List Bool)} {s₁ : List Bool} {m₁ : ℕ}
    (hS₁_len : ∀ u ∈ S₁, u.length = m₁)
    (h_mem₁ : ∀ u : List Bool, u.length = m₁ → (u ++ s₁ ∈ S ↔ u ∈ S₁))
    {α₁ : List Bool} (hα₁ : α₁ ∈ S₁)
    (h_stop : greedyNext S ((greedyList S₁ α₁).map (· ++ s₁))
      (((greedyList S₁ α₁).getLast (greedyList_ne_nil hα₁)) ++ s₁) = none) :
    greedyList S (α₁ ++ s₁) = (greedyList S₁ α₁).map (· ++ s₁) := by
  have hα₁_len : α₁.length = m₁ := hS₁_len α₁ hα₁
  have hα₁_S : α₁ ++ s₁ ∈ S := (h_mem₁ α₁ hα₁_len).mpr hα₁
  have h_fuel : greedyList S (α₁ ++ s₁) =
      greedyAux S (S.card + S₁.card) [α₁ ++ s₁] (α₁ ++ s₁) := by
    simp only [greedyList_def, hα₁_S, ↓reduceIte]
    exact greedyAux_eq_of_card_sdiff_le (n := S.card)
      (card_le_card sdiff_subset) le_rfl (by omega)
  rw [h_fuel]
  rcases greedyAux_append_lift hS₁_len h_mem₁ (V₀ := []) (by simp)
    S₁.card (L₀ := [α₁]) (w := α₁) (List.cons_ne_nil α₁ []) rfl hα₁_len with ⟨d, hd, hlift⟩
  have hstep := hlift (S.card + S₁.card) (by omega)
  simp only [List.nil_append, List.map_cons, List.map_nil] at hstep
  rw [hstep]
  have hG₁ : greedyAux S₁ S₁.card [α₁] α₁ = greedyList S₁ α₁ := by
    simp [greedyList_def, hα₁]
  have hstop' : greedyNext S ((greedyAux S₁ S₁.card [α₁] α₁).map (· ++ s₁))
      (((greedyAux S₁ S₁.card [α₁] α₁).getLast
        (greedyAux_ne_nil S₁.card (List.cons_ne_nil α₁ []))) ++ s₁) = none := by
    simpa [hG₁] using h_stop
  rw [greedyAux_of_greedyNext_eq_none (S.card + S₁.card - d) hstop', hG₁]

/-- **Two-Phase Suffix-Decomposition Theorem**: If `α₁ ∈ S₁` and at the last word `w₁` of
`greedyList S₁ α₁`, `greedyNext` steps into `α₂ ++ s₂` (`α₂ ∈ S₂`, where no word in `S₁ · s₁` has
suffix `s₂`), and at the last word `w₂` of `greedyList S₂ α₂`, `greedyNext` returns `none`, then
`greedyList S (α₁ ++ s₁) = (greedyList S₁ α₁).map (· ++ s₁) ++ (greedyList S₂ α₂).map (· ++ s₂)`. -/
theorem greedyList_append_eq_map_append_map
    {S₁ S₂ S : Finset (List Bool)} {s₁ s₂ : List Bool} {m₁ m₂ : ℕ}
    (hS₁_len : ∀ u ∈ S₁, u.length = m₁)
    (h_mem₁ : ∀ u : List Bool, u.length = m₁ → (u ++ s₁ ∈ S ↔ u ∈ S₁))
    (hS₂_len : ∀ u ∈ S₂, u.length = m₂)
    (h_mem₂ : ∀ u : List Bool, u.length = m₂ → (u ++ s₂ ∈ S ↔ u ∈ S₂))
    (h_disj : ∀ u : List Bool, u.length = m₁ → ¬ s₂ <:+ u ++ s₁)
    {α₁ α₂ : List Bool} (hα₁ : α₁ ∈ S₁) (hα₂ : α₂ ∈ S₂)
    (h_bridge : greedyNext S ((greedyList S₁ α₁).map (· ++ s₁))
      (((greedyList S₁ α₁).getLast (greedyList_ne_nil hα₁)) ++ s₁) = some (α₂ ++ s₂))
    (h_stop : greedyNext S
      ((greedyList S₁ α₁).map (· ++ s₁) ++ (greedyList S₂ α₂).map (· ++ s₂))
      (((greedyList S₂ α₂).getLast (greedyList_ne_nil hα₂)) ++ s₂) = none) :
    greedyList S (α₁ ++ s₁) =
      (greedyList S₁ α₁).map (· ++ s₁) ++ (greedyList S₂ α₂).map (· ++ s₂) := by
  have hα₁_len : α₁.length = m₁ := hS₁_len α₁ hα₁
  have hα₂_len : α₂.length = m₂ := hS₂_len α₂ hα₂
  have hα₁_S : α₁ ++ s₁ ∈ S := (h_mem₁ α₁ hα₁_len).mpr hα₁
  let F := S.card + S₁.card + S₂.card + 1
  have h_fuel : greedyList S (α₁ ++ s₁) = greedyAux S F [α₁ ++ s₁] (α₁ ++ s₁) := by
    simp only [greedyList_def, hα₁_S, ↓reduceIte]
    exact greedyAux_eq_of_card_sdiff_le (n := S.card)
      (card_le_card sdiff_subset) le_rfl (by omega)
  rw [h_fuel]
  rcases greedyAux_append_lift hS₁_len h_mem₁ (V₀ := []) (by simp)
    S₁.card (L₀ := [α₁]) (w := α₁) (List.cons_ne_nil α₁ []) rfl hα₁_len with ⟨d₁, hd₁, hlift₁⟩
  have hV₁ : ∀ v ∈ (greedyList S₁ α₁).map (· ++ s₁), ¬ s₂ <:+ v := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact h_disj u (hS₁_len u (mem_S_of_mem_greedyList hu))
  rcases greedyAux_append_lift hS₂_len h_mem₂ (V₀ := (greedyList S₁ α₁).map (· ++ s₁)) hV₁
    S₂.card (L₀ := [α₂]) (w := α₂) (List.cons_ne_nil α₂ []) rfl hα₂_len with ⟨d₂, hd₂, hlift₂⟩
  have hstep₁ := hlift₁ F (by omega)
  simp only [List.nil_append, List.map_cons, List.map_nil] at hstep₁
  rw [hstep₁]
  have hG₁ : greedyAux S₁ S₁.card [α₁] α₁ = greedyList S₁ α₁ := by
    simp [greedyList_def, hα₁]
  have hG₂ : greedyAux S₂ S₂.card [α₂] α₂ = greedyList S₂ α₂ := by
    simp [greedyList_def, hα₂]
  have hF₁ : F - d₁ = (F - d₁ - 1) + 1 := by omega
  have hbridge' : greedyNext S ((greedyAux S₁ S₁.card [α₁] α₁).map (· ++ s₁))
      (((greedyAux S₁ S₁.card [α₁] α₁).getLast
        (greedyAux_ne_nil S₁.card (List.cons_ne_nil α₁ []))) ++ s₁) = some (α₂ ++ s₂) := by
    simpa [hG₁] using h_bridge
  rw [hF₁, greedyAux_succ_of_greedyNext_eq_some (F - d₁ - 1) hbridge']
  simp only [hG₁]
  have hstep₂ := hlift₂ (F - d₁ - 1) (by omega)
  simp only [List.map_cons, List.map_nil] at hstep₂
  rw [hstep₂]
  have hstop' : greedyNext S
      ((greedyList S₁ α₁).map (· ++ s₁) ++ (greedyAux S₂ S₂.card [α₂] α₂).map (· ++ s₂))
      (((greedyAux S₂ S₂.card [α₂] α₂).getLast
        (greedyAux_ne_nil S₂.card (List.cons_ne_nil α₂ []))) ++ s₂) = none := by
    simpa [hG₂] using h_stop
  rw [greedyAux_of_greedyNext_eq_none (F - d₁ - 1 - d₂) hstop', hG₂]

/-! ## Boundary Transition Lemmas at the End of a Suffix Block -/

/-- In `w = x ++ [true] ++ List.replicate r false`, the unique homogeneous transposition moving a
`1` in `w` to the final `0` of `w ++ [false]` is `(x.length, w.length)`, producing
`x ++ [false] ++ List.replicate r false ++ [true]`. -/
lemma isHomogeneousMove_rightmost_true_to_end (x : List Bool) (r : ℕ) :
    let w := x ++ [true] ++ List.replicate r false
    IsHomogeneousMove (w ++ [false]) x.length w.length ∧
      swapBits (w ++ [false]) x.length w.length =
        x ++ [false] ++ List.replicate r false ++ [true] := by
  intro w
  have hw_len : w.length = x.length + 1 + r := by simp [w]; omega
  have hlen : (w ++ [false]).length = x.length + 1 + r + 1 := by simp [hw_len]
  have h_at_x : (w ++ [false])[x.length]? = some true := by
    have : w ++ [false] = x ++ ([true] ++ List.replicate r false ++ [false]) := by
      simp [w, List.append_assoc]
    rw [this, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have h_at_w : (w ++ [false])[w.length]? = some false := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have h_mid : ∀ m, min x.length w.length < m → m < max x.length w.length →
      (w ++ [false])[m]? = some false := by
    intro m hmin hmax
    have hle_xw : x.length ≤ w.length := by omega
    rw [min_eq_left hle_xw] at hmin
    rw [max_eq_right hle_xw] at hmax
    have hsplit : w ++ [false] = (x ++ [true]) ++ (List.replicate r false ++ [false]) := by
      simp [w, List.append_assoc]
    have hlen1 : (x ++ [true]).length = x.length + 1 := by simp
    rw [hsplit, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by simp [hlen1]; omega), hlen1,
      List.getElem?_replicate]
    split_ifs with hlt
    · rfl
    · omega
  have hm : IsHomogeneousMove (w ++ [false]) x.length w.length :=
    ⟨by omega, by omega, h_at_x, h_at_w, h_mid⟩
  refine ⟨hm, ?_⟩
  have hset1 : (w ++ [false]).set x.length false =
      x ++ [false] ++ List.replicate r false ++ [false] := by
    have h1 : w ++ [false] = x ++ (true :: (List.replicate r false ++ [false])) := by
      simp [w, List.append_assoc]
    rw [h1, List.set_append_right _ _ le_rfl, Nat.sub_self]
    simp [List.append_assoc]
  have hset2 : ((x ++ [false] ++ List.replicate r false) ++ [false]).set w.length true =
      (x ++ [false] ++ List.replicate r false) ++ [true] := by
    have hlen2 : (x ++ [false] ++ List.replicate r false).length = w.length := by
      simp [hw_len]; omega
    rw [List.set_append_right _ _ (by omega), hlen2, Nat.sub_self, List.set_cons_zero]
  simp only [swapBits_def, hset1, hset2]

/-- If `greedyNext S₁ L₁ w₁ = none` where `w₁ = x ++ [true] ++ List.replicate r false` and
`v = x ++ [false] ++ List.replicate r false ++ [true] ∈ S`, then from `w₁ ++ [false]` with visited
list `L₁.map (· ++ [false])`, `greedyNext` selects `some v`. -/
lemma greedyNext_append_false_of_none {S₁ S : Finset (List Bool)} {m₁ : ℕ}
    (h_mem₁ : ∀ u : List Bool, u.length = m₁ → (u ++ [false] ∈ S ↔ u ∈ S₁))
    {L₁ : List (List Bool)} {x : List Bool} {r : ℕ}
    (hw₁_len : (x ++ [true] ++ List.replicate r false).length = m₁)
    (hnone : greedyNext S₁ L₁ (x ++ [true] ++ List.replicate r false) = none)
    (hv : x ++ [false] ++ List.replicate r false ++ [true] ∈ S) :
    greedyNext S (L₁.map (· ++ [false]))
      (x ++ [true] ++ List.replicate r false ++ [false]) =
      some (x ++ [false] ++ List.replicate r false ++ [true]) := by
  set w₁ := x ++ [true] ++ List.replicate r false
  have hw₁_eq : w₁.length = x.length + 1 + r := by simp [w₁]; omega
  rcases isHomogeneousMove_rightmost_true_to_end x r with ⟨hm₀, hswap₀⟩
  rw [greedyNext_eq_some_iff]
  refine ⟨x.length, w₁.length, hswap₀.symm, ?_, ?_⟩
  · rw [isValidGreedyPair_eq_true_iff, hswap₀]
    refine ⟨hm₀, hv, ?_⟩
    rw [List.mem_map]
    rintro ⟨u, _, heq⟩
    have hlast := congrArg List.getLast? heq
    rw [getLast?_append_singleton, getLast?_append_singleton] at hlast
    cases hlast
  · intro i j hval
    rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨hm, hs, hnv⟩
    dsimp only at hm hs hnv
    have hi_lt1 : i < w₁.length + 1 := by simpa using hm.1
    have hj_lt1 : j < w₁.length + 1 := by simpa using hm.2.1
    have hi_lt : i < w₁.length := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi_lt1) with hlt | rfl
      · exact hlt
      · have hbit := hm.2.2.1
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hbit
        cases hbit
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt1) with hj_lt | rfl
    · exfalso
      rw [swapBits_append_of_lt hi_lt hj_lt] at hs hnv
      have hm' := (isHomogeneousMove_append_iff_of_lt hi_lt hj_lt).mp hm
      have hs' := (h_mem₁ (swapBits w₁ i j) (by simp [hw₁_len])).mp hs
      have hmem := (greedyNext_eq_none_iff.mp hnone) i j hm' hs'
      exact hnv (List.mem_map.mpr ⟨swapBits w₁ i j, hmem, rfl⟩)
    · have hi_eq : i = x.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmin : min i w₁.length < x.length := by omega
          have hmax : x.length < max i w₁.length := by omega
          have hmid := hm.2.2.2.2 x.length hmin hmax
          rw [hm₀.2.2.1] at hmid
          cases hmid
        · have hmin : min x.length w₁.length < i := by omega
          have hmax : i < max x.length w₁.length := by omega
          have hmid := hm₀.2.2.2.2 i hmin hmax
          rw [hm.2.2.1] at hmid
          cases hmid
      subst hi_eq
      exact PairLex.refl _

/-- From `x ++ [true, true]` (ending with two `1`'s), no homogeneous transposition can move the
final `1` at position `n - 1`; hence if `greedyNext S₁ L₁ (x ++ [true]) = none`, then
`greedyNext S (L₁.map (· ++ [true])) (x ++ [true, true]) = none`. -/
lemma greedyNext_append_true_true_eq_none {S₁ S : Finset (List Bool)} {m₁ : ℕ}
    (h_mem₁ : ∀ u : List Bool, u.length = m₁ → (u ++ [true] ∈ S ↔ u ∈ S₁))
    {L₁ : List (List Bool)} {x : List Bool}
    (hw₁_len : (x ++ [true]).length = m₁)
    (hnone : greedyNext S₁ L₁ (x ++ [true]) = none) :
    greedyNext S (L₁.map (· ++ [true])) (x ++ [true] ++ [true]) = none := by
  set w₁ := x ++ [true]
  rw [greedyNext_eq_none_iff]
  intro i j hm hs
  have hi_lt1 : i < w₁.length + 1 := by simpa using hm.1
  have hj_lt1 : j < w₁.length + 1 := by simpa using hm.2.1
  have hj_lt : j < w₁.length := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt1) with hlt | rfl
    · exact hlt
    · have hbit := hm.2.2.2.1
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hbit
      cases hbit
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi_lt1) with hi_lt | rfl
  · rw [swapBits_append_of_lt hi_lt hj_lt] at hs ⊢
    have hm' := (isHomogeneousMove_append_iff_of_lt hi_lt hj_lt).mp hm
    have hs' := (h_mem₁ (swapBits w₁ i j) (by simp [hw₁_len])).mp hs
    exact List.mem_map.mpr ⟨swapBits w₁ i j, (greedyNext_eq_none_iff.mp hnone) i j hm' hs', rfl⟩
  · exfalso
    have hw₁_eq : w₁.length = x.length + 1 := by simp [w₁]
    have hx_true : (w₁ ++ [true])[x.length]? = some true := by
      rw [List.getElem?_append_left (by omega), List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < x.length + 1)) with hjx | rfl
    · have hmid := hm.2.2.2.2 x.length (by omega) (by omega)
      rw [hx_true] at hmid
      cases hmid
    · have hbit := hm.2.2.2.1
      rw [hx_true] at hbit
      cases hbit

end Papers.arxiv_2406_16405
