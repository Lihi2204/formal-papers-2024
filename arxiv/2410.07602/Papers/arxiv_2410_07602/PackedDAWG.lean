module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07602.PADFABounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Packed Directed Acyclic Word Graph (Packed DAWG)

Constructive formalization of **Corollary 3** (`cor:packed_dawg`, `main.tex:299-302` and
`main.tex:784-792`) of Shibata, Ishihata, and Inenaga, *Packed Acyclic Deterministic Finite
Automata* (`arXiv:2410.07602`).

Given any text string `text : List α` of length `n` avoiding sentinel symbols `endSym` (`$`) and
`padSym` (`#`) over a finite linearly ordered alphabet `α` of size `σ ≥ 2`:

1. We prove the laminar-family cardinality bound (`card_laminar_le`: at most `2|U| - 1` nonempty
   laminar subsets of a nonempty finite set `U`).
2. We construct the exact **minimal DAWG** `minDAWG text endSym` via `endpos` equivalence classes
   of substrings of `text` plus a unique accepting `$`-sink, proving `IsWellFormed`,
   `EndSymTerminated endSym`, `NoPadSym padSym`, `IsMinimal`, `languageCard = text.length + 1`,
   and `Fintype.card (DAWGState text) ≤ 2 * text.length + 2` (`≤ 2n + 1` for `n ≥ 1`).
3. We build `packedDAWG` via `PADFA.build`, proving exact substring pattern matching
   (`search.matched = true ↔ P <:+: text`), `O(n (log n + log σ))`-bit space, `O(m / α + log n)`
   search time, and optimal `O(m / α)` search time when `m ∈ Ω(α log n)`.

## Main definitions

* `Papers.arxiv_2410_07602.endpos`, `dawgInnerStates`, `DAWGState`, `minDAWG`: the exact
  minimal DAWG accepting all `$`-terminated suffixes of `text`.
* `Papers.arxiv_2410_07602.packedDAWG`: the PADFA built from `minDAWG`.

## Main results

* `Papers.arxiv_2410_07602.minDAWG_isWellFormed`, `minDAWG_isMinimal`,
  `minDAWG_languageCard`, `card_dawgState_le`: structural properties and linear state bound of
  `minDAWG`.
* `Papers.arxiv_2410_07602.packedDAWG_substring_iff`: Algorithm 2 on `packedDAWG` decides exact
  substring pattern matching (`P <:+: text`).
* `Papers.arxiv_2410_07602.corollary3_packed_dawg_space`,
  `corollary3_packed_dawg_time`, `corollary3_packed_dawg_time_real`,
  `corollary3_packed_dawg_optimal_time`: **Corollary 3 (`cor:packed_dawg`)**.
-/

public section

namespace Papers.arxiv_2410_07602

/-! ## Laminar Family Cardinality Bound -/

/-- A laminar family `F` of nonempty subsets of a finite ground set `U` has cardinality at most
`2 * U.card - 1` whenever `U` is nonempty (and `0` when `U = ∅`). -/
private theorem card_laminar_le {ι : Type*} :
    ∀ (m : ℕ) (U : Finset ι) (F : Finset (Finset ι)),
      U.card = m →
      (∀ A ∈ F, A.Nonempty ∧ A ⊆ U) →
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
      F.card ≤ if m = 0 then 0 else 2 * m - 1 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U F hU hsub hlam
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte]
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (hU.trans hm0)
      have hF0 : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        obtain ⟨⟨x, hx⟩, hAU⟩ := hsub A hA
        exact Finset.notMem_empty x (hU0 ▸ hAU hx)
      simp [hF0]
    · simp only [hm0, ↓reduceIte]
      set F' := F.erase U with hF'_def
      have hF_le : F.card ≤ F'.card + 1 := by
        rw [hF'_def]
        by_cases hmem : U ∈ F
        · have := Finset.card_erase_add_one hmem; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      by_cases hF'_empty : F' = ∅
      · rw [hF'_empty, Finset.card_empty] at hF_le
        omega
      · have hF'_ne : F'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF'_empty
        obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image F' Finset.card hF'_ne
        have hM_in_F : M ∈ F := Finset.mem_of_mem_erase hM_mem
        have hM_ne_U : M ≠ U := Finset.ne_of_mem_erase hM_mem
        have hM_sub : M ⊆ U := (hsub M hM_in_F).2
        have hM_ssub : M ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hM_sub, hM_ne_U⟩
        have hM_card_pos : 0 < M.card := Finset.card_pos.mpr (hsub M hM_in_F).1
        have hM_card_lt : M.card < m := hU ▸ Finset.card_lt_card hM_ssub
        set F₁ := F'.filter fun A ↦ A ⊆ M
        set F₂ := F'.filter fun A ↦ ¬ A ⊆ M
        have hF'_split : F'.card = F₁.card + F₂.card :=
          (Finset.card_filter_add_card_filter_not (s := F') (p := fun A ↦ A ⊆ M)).symm
        have hF₁_le : F₁.card ≤ 2 * M.card - 1 := by
          have h1 := ih M.card hM_card_lt M F₁ rfl
            (fun A hA ↦ ⟨(hsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).1,
              (Finset.mem_filter.mp hA).2⟩)
            (fun A hA B hB ↦ hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
              B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
          have hne0 : M.card ≠ 0 := by omega
          simpa [hne0] using h1
        set U₂ := U \ M
        have hU₂_card : U₂.card = m - M.card := by
          rw [Finset.card_sdiff_of_subset hM_sub, hU]
        have hU₂_pos : 0 < U₂.card := by omega
        have hU₂_lt : U₂.card < m := by omega
        have hF₂_sub : ∀ A ∈ F₂, A.Nonempty ∧ A ⊆ U₂ := by
          intro A hA
          have hA_F' : A ∈ F' := (Finset.mem_filter.mp hA).1
          have hA_nsub : ¬ A ⊆ M := (Finset.mem_filter.mp hA).2
          have hA_F : A ∈ F := Finset.mem_of_mem_erase hA_F'
          refine ⟨(hsub A hA_F).1, ?_⟩
          have hdisj : Disjoint A M := by
            rcases hlam A hA_F M hM_in_F with h1 | h2 | h3
            · exact absurd h1 hA_nsub
            · exfalso
              have hcard_le : A.card ≤ M.card := hM_max A hA_F'
              have heq : M = A := Finset.eq_of_subset_of_card_le h2 hcard_le
              exact hA_nsub (heq ▸ Finset.Subset.refl M)
            · exact h3
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨(hsub A hA_F).2 hx, Finset.disjoint_left.mp hdisj hx⟩
        have hF₂_le : F₂.card ≤ 2 * U₂.card - 1 := by
          have h2 := ih U₂.card hU₂_lt U₂ F₂ rfl hF₂_sub
            (fun A hA B hB ↦ hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
              B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
          have hne0 : U₂.card ≠ 0 := by omega
          simpa [hne0] using h2
        omega

/-! ## End-Position Equivalence Classes and Minimal DAWG -/

section DAWGConstruction

variable {α : Type*} [DecidableEq α]

/-- End-position set `endpos(text, u)`: all positions `i ∈ {0, ..., |text|}` such that `u` is a
suffix of `text.take i`. -/
def endpos (text u : List α) : Finset (Fin (text.length + 1)) :=
  Finset.univ.filter fun i ↦ u <:+ text.take i.val

theorem mem_endpos_iff (text u : List α) (i : Fin (text.length + 1)) :
    i ∈ endpos text u ↔ u <:+ text.take i.val := by
  simp [endpos]

theorem endpos_nil (text : List α) : endpos text [] = Finset.univ := by
  ext i
  simp [mem_endpos_iff]

theorem endpos_nonempty_iff (text u : List α) :
    (endpos text u).Nonempty ↔ u <:+: text := by
  constructor
  · rintro ⟨i, hi⟩
    rw [mem_endpos_iff] at hi
    obtain ⟨p, hp⟩ := hi
    refine ⟨p, text.drop i.val, ?_⟩
    rw [List.append_assoc, ← List.append_assoc p u, hp, List.take_append_drop]
  · rintro ⟨p, s, hps⟩
    have hlen : p.length + u.length ≤ text.length := by
      have := congrArg List.length hps
      simp only [List.length_append] at this
      omega
    refine ⟨⟨p.length + u.length, by omega⟩, ?_⟩
    rw [mem_endpos_iff]
    refine ⟨p, ?_⟩
    have h1 : text.take (p.length + u.length) = p ++ u := by
      rw [← hps, List.take_left' List.length_append]
    exact h1.symm

/-- Advance an end-position set `S` by one character `c` (`main.tex` DAWG transition). -/
def advanceEndpos (text : List α) (S : Finset (Fin (text.length + 1))) (c : α) :
    Finset (Fin (text.length + 1)) :=
  Finset.univ.filter fun j ↦ ∃ (hj : 0 < j.val),
    ⟨j.val - 1, by omega⟩ ∈ S ∧ text[j.val - 1]'(by omega) = c

theorem advanceEndpos_endpos (text u : List α) (c : α) :
    advanceEndpos text (endpos text u) c = endpos text (u ++ [c]) := by
  ext j
  simp only [advanceEndpos, Finset.mem_filter, Finset.mem_univ, true_and, mem_endpos_iff]
  constructor
  · rintro ⟨hj, hsuf, hchar⟩
    have htake : text.take j.val = text.take (j.val - 1) ++ [text[j.val - 1]'(by omega)] := by
      have h1 : j.val = (j.val - 1) + 1 := by omega
      conv_lhs => rw [h1, List.take_add_one]
      rw [List.getElem?_eq_getElem (by omega : j.val - 1 < text.length)]
      rfl
    rw [htake, hchar]
    obtain ⟨p, hp⟩ := hsuf
    exact ⟨p, by rw [← List.append_assoc, hp]⟩
  · intro hsuf
    obtain ⟨p, hp⟩ := hsuf
    have hlen_eq : p.length + u.length + 1 = min j.val text.length := by
      have := congrArg List.length hp
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_take] at this
      omega
    have hj_pos : 0 < j.val := by omega
    have htake : text.take j.val = text.take (j.val - 1) ++ [text[j.val - 1]'(by omega)] := by
      have h1 : j.val = (j.val - 1) + 1 := by omega
      conv_lhs => rw [h1, List.take_add_one]
      rw [List.getElem?_eq_getElem (by omega : j.val - 1 < text.length)]
      rfl
    rw [htake, ← List.append_assoc] at hp
    have hpair := List.append_inj_right' hp rfl
    have hleft := List.append_inj_left' hp rfl
    have hchar : text[j.val - 1]'(by omega) = c := (List.cons.inj hpair).1.symm
    exact ⟨hj_pos, ⟨p, hleft⟩, hchar⟩

/-- Two end-position sets of substrings of `text` are either nested or disjoint (laminar). -/
theorem endpos_laminar (text u v : List α) :
    endpos text u ⊆ endpos text v ∨
    endpos text v ⊆ endpos text u ∨
    Disjoint (endpos text u) (endpos text v) := by
  by_cases hdisj : Disjoint (endpos text u) (endpos text v)
  · exact Or.inr (Or.inr hdisj)
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨i, hu, hv⟩ := hdisj
    rw [mem_endpos_iff] at hu hv
    obtain ⟨pu, hpu⟩ := hu
    obtain ⟨pv, hpv⟩ := hv
    have hcat : pu ++ u = pv ++ v := hpu.trans hpv.symm
    by_cases hlen : u.length ≤ v.length
    · right; left
      have huv : u <:+ v := by
        have hdrop := congrArg (List.drop pv.length) hcat
        rw [List.drop_left] at hdrop
        have hpu_le : pv.length ≤ pu.length := by
          have := congrArg List.length hcat
          simp only [List.length_append] at this
          omega
        rw [List.drop_append_of_le_length hpu_le] at hdrop
        exact ⟨pu.drop pv.length, hdrop⟩
      intro j hj
      rw [mem_endpos_iff] at hj ⊢
      exact huv.trans hj
    · left
      have hvu : v <:+ u := by
        have hdrop := congrArg (List.drop pu.length) hcat.symm
        rw [List.drop_left] at hdrop
        have hpv_le : pu.length ≤ pv.length := by
          have := congrArg List.length hcat
          simp only [List.length_append] at this
          omega
        rw [List.drop_append_of_le_length hpv_le] at hdrop
        exact ⟨pv.drop pu.length, hdrop⟩
      intro j hj
      rw [mem_endpos_iff] at hj ⊢
      exact hvu.trans hj

/-- All nonempty `endpos` equivalence classes of substrings of `text`. -/
def dawgInnerStates (text : List α) : Finset (Finset (Fin (text.length + 1))) :=
  (Finset.univ : Finset (Fin (text.length + 1) × Fin (text.length + 1))).image
    (fun p ↦ endpos text ((text.drop p.1.val).take p.2.val))

theorem endpos_mem_dawgInnerStates_iff (text : List α) (S : Finset (Fin (text.length + 1))) :
    S ∈ dawgInnerStates text ↔ ∃ u : List α, u <:+: text ∧ endpos text u = S := by
  unfold dawgInnerStates
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, _, rfl⟩
    refine ⟨(text.drop a.val).take b.val, ?_, rfl⟩
    refine ⟨text.take a.val, (text.drop a.val).drop b.val, ?_⟩
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro ⟨u, ⟨p, s, hps⟩, rfl⟩
    have hlen : p.length + u.length ≤ text.length := by
      have := congrArg List.length hps
      simp only [List.length_append] at this
      omega
    refine ⟨(⟨p.length, by omega⟩, ⟨u.length, by omega⟩), Finset.mem_univ _, ?_⟩
    have hsub_eq : (text.drop p.length).take u.length = u := by
      rw [← hps, List.append_assoc, List.drop_left, List.take_left]
    exact congrArg (endpos text) hsub_eq

theorem dawgInnerStates_nonempty {text : List α} {S : Finset (Fin (text.length + 1))}
    (hS : S ∈ dawgInnerStates text) : S.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := (endpos_mem_dawgInnerStates_iff text S).mp hS
  exact (endpos_nonempty_iff text u).mpr hu

theorem univ_mem_dawgInnerStates (text : List α) :
    (Finset.univ : Finset (Fin (text.length + 1))) ∈ dawgInnerStates text :=
  (endpos_mem_dawgInnerStates_iff text _).mpr ⟨[], List.nil_infix, endpos_nil text⟩

/-- Linear upper bound on internal DAWG states: `|dawgInnerStates text| ≤ 2 * text.length + 1`
(and `≤ 2 * text.length` whenever `text.length ≥ 1`). -/
theorem card_dawgInnerStates_le (text : List α) :
    (dawgInnerStates text).card ≤ if text.length = 0 then 1 else 2 * text.length := by
  set n := text.length with hn_def
  set F' := (dawgInnerStates text).erase Finset.univ
  have hcard_eq : (dawgInnerStates text).card = F'.card + 1 :=
    (Finset.card_erase_add_one (univ_mem_dawgInnerStates text)).symm
  set U : Finset (Fin (n + 1)) := Finset.univ.erase ⟨0, Nat.succ_pos n⟩
  have hU_card : U.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hF'_sub : ∀ A ∈ F', A.Nonempty ∧ A ⊆ U := by
    intro A hA
    have hA_in := Finset.mem_of_mem_erase hA
    have hA_ne := Finset.ne_of_mem_erase hA
    refine ⟨dawgInnerStates_nonempty hA_in, ?_⟩
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
    intro hx0
    obtain ⟨u, _, rfl⟩ := (endpos_mem_dawgInnerStates_iff text A).mp hA_in
    rw [hx0, mem_endpos_iff, List.take_zero, List.suffix_nil] at hx
    exact hA_ne (hx ▸ endpos_nil text)
  have hF'_lam : ∀ A ∈ F', ∀ B ∈ F', A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    obtain ⟨u, _, rfl⟩ := (endpos_mem_dawgInnerStates_iff text A).mp (Finset.mem_of_mem_erase hA)
    obtain ⟨v, _, rfl⟩ := (endpos_mem_dawgInnerStates_iff text B).mp (Finset.mem_of_mem_erase hB)
    exact endpos_laminar text u v
  have hbound := card_laminar_le n U F' hU_card hF'_sub hF'_lam
  split_ifs with hn0
  · have hn0' : n = 0 := by omega
    simp only [hn0', ↓reduceIte] at hbound; omega
  · have hn0' : n ≠ 0 := by omega
    simp only [hn0', ↓reduceIte] at hbound; omega

/-- State type of the minimal DAWG for `text`: `some ⟨S, hS⟩` for each internal `endpos` class,
plus `none` for the unique accepting `$`-sink. -/
abbrev DAWGState (text : List α) := Option { S // S ∈ dawgInnerStates text }

theorem card_dawgState_le (text : List α) :
    Fintype.card (DAWGState text) ≤ 2 * text.length + 2 := by
  rw [Fintype.card_option, Fintype.card_coe]
  have h := card_dawgInnerStates_le text
  split_ifs at h <;> omega

/-- The exact minimal DAWG (`ADFA`) accepting all `n + 1` `$`-terminated suffixes of `text`. -/
def minDAWG (text : List α) (endSym : α) : ADFA (DAWGState text) α where
  step q c :=
    match q with
    | none => none
    | some ⟨S, _⟩ =>
      if c = endSym then
        if ⟨text.length, Nat.lt_succ_self _⟩ ∈ S then some none else none
      else
        let S' := advanceEndpos text S c
        if hS' : S' ∈ dawgInnerStates text then some (some ⟨S', hS'⟩) else none
  start := some ⟨Finset.univ, univ_mem_dawgInnerStates text⟩
  accept := {none}

/-! ## Structural & Faithfulness Theorems for `minDAWG` -/

/-- Exact `evalFrom` trace of `minDAWG` on any word `w` avoiding `endSym`: it succeeds iff
`w <:+: text`, landing at `some ⟨endpos text w, _⟩`. -/
theorem minDAWG_evalFrom_no_endSym (text : List α) (endSym : α) :
    ∀ {u w : List α} (hu : u <:+: text), endSym ∉ w →
      (minDAWG text endSym).evalFrom
        (some ⟨endpos text u, (endpos_mem_dawgInnerStates_iff text _).mpr ⟨u, hu, rfl⟩⟩) w =
      if hw : (u ++ w) <:+: text then
        some (some ⟨endpos text (u ++ w),
          (endpos_mem_dawgInnerStates_iff text _).mpr ⟨u ++ w, hw, rfl⟩⟩)
      else none := by
  intro u w
  induction w generalizing u with
  | nil =>
    intro hu _
    simp [hu]
  | cons c cs ih =>
    intro hu hne
    have hc_ne : c ≠ endSym := fun h ↦ hne (h ▸ List.mem_cons_self)
    have hcs_ne : endSym ∉ cs := fun h ↦ hne (List.mem_cons_of_mem c h)
    rw [ADFA.evalFrom_cons]
    have hstep_eq : (minDAWG text endSym).step
        (some ⟨endpos text u, (endpos_mem_dawgInnerStates_iff text _).mpr ⟨u, hu, rfl⟩⟩) c =
        if huc : (u ++ [c]) <:+: text then
          some (some ⟨endpos text (u ++ [c]),
            (endpos_mem_dawgInnerStates_iff text _).mpr ⟨u ++ [c], huc, rfl⟩⟩)
        else none := by
      simp only [minDAWG, hc_ne, ↓reduceIte, advanceEndpos_endpos]
      by_cases huc : (u ++ [c]) <:+: text
      · have hmem : endpos text (u ++ [c]) ∈ dawgInnerStates text :=
          (endpos_mem_dawgInnerStates_iff text _).mpr ⟨u ++ [c], huc, rfl⟩
        simp [huc, hmem]
      · have hnot : endpos text (u ++ [c]) ∉ dawgInnerStates text := by
          intro hmem
          exact huc ((endpos_nonempty_iff text (u ++ [c])).mp (dawgInnerStates_nonempty hmem))
        simp [huc, hnot]
    rw [hstep_eq]
    by_cases huc : (u ++ [c]) <:+: text
    · simp only [huc, ↓reduceDIte, Option.bind_some]
      have hih := ih huc hcs_ne
      simpa only [List.append_assoc, List.singleton_append] using hih
    · have huccs : ¬ (u ++ c :: cs) <:+: text := by
        intro h1
        have hpref : (u ++ [c]) <:+: (u ++ c :: cs) :=
          ⟨[], cs, by simp [List.append_assoc]⟩
        exact huc (hpref.trans h1)
      simp only [huc, ↓reduceDIte, Option.bind_none, huccs]

theorem minDAWG_evalFrom_start_no_endSym (text : List α) (endSym : α) {P : List α}
    (hP : endSym ∉ P) :
    (∃ q, (minDAWG text endSym).evalFrom (minDAWG text endSym).start P = some q) ↔
      P <:+: text := by
  have h1 := minDAWG_evalFrom_no_endSym text endSym (u := []) List.nil_infix hP
  have hstart : (minDAWG text endSym).start =
      some ⟨endpos text [],
        (endpos_mem_dawgInnerStates_iff text _).mpr ⟨[], List.nil_infix, rfl⟩⟩ := by
    simp only [minDAWG]
    congr 1
    exact Subtype.ext (endpos_nil text).symm
  rw [hstart, h1]
  simp only [List.nil_append]
  split_ifs with hsub
  · exact ⟨fun _ ↦ hsub, fun _ ↦ ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ ↦ by simp at h, fun h ↦ absurd h hsub⟩

/-- Strict state rank for acyclicity of `minDAWG`: minimum end-position in `S` (and `|text| + 1`
for the sink `none`). -/
private def dawgStateRank {text : List α} : DAWGState text → ℕ
  | none => text.length + 1
  | some ⟨S, hS⟩ =>
    (S.image Fin.val).min' (Finset.Nonempty.image (dawgInnerStates_nonempty hS) Fin.val)

private theorem dawgStateRank_lt_of_adj {text : List α} {endSym : α}
    {q₁ q₂ : DAWGState text} (hadj : (minDAWG text endSym).adj q₁ q₂) :
    dawgStateRank q₁ < dawgStateRank q₂ := by
  obtain ⟨c, hstep⟩ := (ADFA.adj_iff _ _ _).mp hadj
  cases q₁ with
  | none => simp [minDAWG] at hstep
  | some s₁ =>
    rcases s₁ with ⟨S₁, hS₁⟩
    simp only [minDAWG] at hstep
    by_cases hce : c = endSym
    · simp only [hce, ↓reduceIte] at hstep
      by_cases hlen : ⟨text.length, Nat.lt_succ_self _⟩ ∈ S₁
      · simp only [hlen, ↓reduceIte] at hstep
        have hq2 : q₂ = none := (Option.some.inj hstep).symm
        subst hq2
        simp only [dawgStateRank]
        obtain ⟨x, hx⟩ := dawgInnerStates_nonempty hS₁
        have hmin_le : (S₁.image Fin.val).min' _ ≤ x.val :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem Fin.val hx)
        omega
      · simp [hlen] at hstep
    · simp only [hce, ↓reduceIte] at hstep
      by_cases hS' : advanceEndpos text S₁ c ∈ dawgInnerStates text
      · simp only [hS', ↓reduceDIte] at hstep
        have hq2 : q₂ = some ⟨advanceEndpos text S₁ c, hS'⟩ := (Option.some.inj hstep).symm
        subst hq2
        simp only [dawgStateRank]
        set m₂ := ((advanceEndpos text S₁ c).image Fin.val).min'
          (Finset.Nonempty.image (dawgInnerStates_nonempty hS') Fin.val)
        have hm₂_mem : m₂ ∈ (advanceEndpos text S₁ c).image Fin.val := Finset.min'_mem _ _
        obtain ⟨j, hj_mem, hj_val⟩ := Finset.mem_image.mp hm₂_mem
        simp only [advanceEndpos, Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
        obtain ⟨hj_pos, hj_prev, _⟩ := hj_mem
        have hmin₁_le : (S₁.image Fin.val).min' _ ≤ j.val - 1 :=
          Finset.min'_le _ _
            (Finset.mem_image.mpr ⟨(⟨j.val - 1, by omega⟩ : Fin (text.length + 1)), hj_prev, rfl⟩)
        omega
      · simp [hS'] at hstep

theorem minDAWG_isAcyclic (text : List α) (endSym : α) :
    (minDAWG text endSym).IsAcyclic := by
  rw [ADFA.isAcyclic_iff]
  intro q htrans
  have hlt : ∀ {a b : DAWGState text}, Relation.TransGen (minDAWG text endSym).adj a b →
      dawgStateRank a < dawgStateRank b := by
    intro a b h
    induction h with
    | single h1 => exact dawgStateRank_lt_of_adj h1
    | tail _ h2 ih => exact lt_trans ih (dawgStateRank_lt_of_adj h2)
  exact lt_irrefl _ (hlt htrans)

theorem minDAWG_isWellFormed [Fintype α] {text : List α} {endSym : α} (hte : endSym ∉ text) :
    (minDAWG text endSym).IsWellFormed := by
  refine ⟨minDAWG_isAcyclic text endSym, ?_, ?_⟩
  · -- UniqueSource
    rw [ADFA.uniqueSource_iff]
    intro q
    rw [ADFA.inDeg_eq_card_inEdges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hno
      cases q with
      | none =>
        exfalso
        have hin : ((minDAWG text endSym).start, endSym) ∈ (minDAWG text endSym).inEdges none := by
          rw [ADFA.mem_inEdges_iff]
          simp [minDAWG]
        exact hno _ hin
      | some s =>
        rcases s with ⟨S, hS⟩
        obtain ⟨u, hu, rfl⟩ := (endpos_mem_dawgInnerStates_iff text S).mp hS
        have hcases : u = [] ∨ ∃ u₀ c, u = u₀ ++ [c] := by
          cases u using List.reverseRecOn with
          | nil => exact Or.inl rfl
          | append_singleton u₀ c => exact Or.inr ⟨u₀, c, rfl⟩
        rcases hcases with rfl | ⟨u₀, c, rfl⟩
        · simp only [minDAWG]
          congr 1
          exact Subtype.ext (endpos_nil text)
        · exfalso
          have hu₀ : u₀ <:+: text :=
            List.IsInfix.trans (⟨[], [c], by simp⟩ : u₀ <:+: u₀ ++ [c]) hu
          have hc_ne : c ≠ endSym := by
            intro hceq
            have hmem : endSym ∈ text := by
              have h1 : endSym ∈ u₀ ++ [c] := by rw [hceq]; simp
              exact hu.subset h1
            exact hte hmem
          let q₀ : DAWGState text :=
            some ⟨endpos text u₀, (endpos_mem_dawgInnerStates_iff text _).mpr ⟨u₀, hu₀, rfl⟩⟩
          have hin : (q₀, c) ∈
              (minDAWG text endSym).inEdges (some ⟨endpos text (u₀ ++ [c]), hS⟩) := by
            rw [ADFA.mem_inEdges_iff]
            simp only [minDAWG, q₀, hc_ne, ↓reduceIte, advanceEndpos_endpos, hS, ↓reduceDIte]
          exact hno _ hin
    · intro hq ⟨p, c⟩ hpc
      subst hq
      rw [ADFA.mem_inEdges_iff] at hpc
      have hlt := dawgStateRank_lt_of_adj ((ADFA.adj_iff _ _ _).mpr ⟨c, hpc⟩)
      have hrank0 : dawgStateRank ((minDAWG text endSym).start) = 0 := by
        simp only [minDAWG, dawgStateRank]
        apply Nat.eq_zero_of_le_zero
        exact Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨(⟨0, Nat.succ_pos _⟩ : Fin (text.length + 1)),
            Finset.mem_univ _, rfl⟩)
      omega
  · -- Trim
    rw [ADFA.trim_iff]
    intro q
    cases q with
    | none => exact ⟨none, Finset.mem_singleton_self none, Relation.ReflTransGen.refl⟩
    | some s =>
      rcases s with ⟨S, hS⟩
      obtain ⟨u, hu, rfl⟩ := (endpos_mem_dawgInnerStates_iff text S).mp hS
      obtain ⟨i, hi⟩ := (endpos_nonempty_iff text u).mpr hu
      rw [mem_endpos_iff] at hi
      set suf := text.drop i.val
      have hsuf_no : endSym ∉ suf := fun h ↦ hte (List.mem_of_mem_drop h)
      have hu_suf : u ++ suf <:+ text := by
        obtain ⟨p, hp⟩ := hi
        refine ⟨p, ?_⟩
        rw [← List.append_assoc, hp, List.take_append_drop]
      have hu_inf : u ++ suf <:+: text := hu_suf.isInfix
      have hev1 := minDAWG_evalFrom_no_endSym text endSym hu hsuf_no
      simp only [hu_inf, ↓reduceDIte] at hev1
      have hlen_mem : ⟨text.length, Nat.lt_succ_self _⟩ ∈ endpos text (u ++ suf) := by
        rw [mem_endpos_iff, List.take_length]
        exact hu_suf
      have hev2 : (minDAWG text endSym).evalFrom (some ⟨endpos text u, hS⟩) (suf ++ [endSym]) =
          some none := by
        rw [ADFA.evalFrom_append_singleton, hev1, Option.bind_some]
        simp [minDAWG, hlen_mem]
      exact ⟨none, Finset.mem_singleton_self none, ADFA.evalFrom_imp_reflTransGen hev2⟩

theorem minDAWG_endSymTerminated (text : List α) (endSym : α) :
    (minDAWG text endSym).EndSymTerminated endSym := by
  rw [ADFA.endSymTerminated_iff]
  intro w hw
  rw [ADFA.mem_toDFA_accepts_iff] at hw
  obtain ⟨q, hacc, hev⟩ := hw
  have hq : q = none := by simpa [minDAWG] using hacc
  subst hq
  cases w using List.reverseRecOn with
  | nil => simp [minDAWG] at hev
  | append_singleton w₀ c =>
    rw [ADFA.evalFrom_append_singleton] at hev
    cases h0 : (minDAWG text endSym).evalFrom (minDAWG text endSym).start w₀ with
    | none => simp [h0] at hev
    | some q₀ =>
      simp only [h0, Option.bind_some] at hev
      cases q₀ with
      | none => simp [minDAWG] at hev
      | some s₀ =>
        rcases s₀ with ⟨S₀, hS₀⟩
        by_cases hce : c = endSym
        · refine ⟨by simp [hce], ?_⟩
          simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
            List.append_nil]
          intro x hx hxeq
          subst x
          rw [List.mem_iff_append] at hx
          obtain ⟨a, b, rfl⟩ := hx
          rw [ADFA.evalFrom_append] at h0
          cases ha : (minDAWG text endSym).evalFrom (minDAWG text endSym).start a with
          | none => simp [ha] at h0
          | some qa =>
            simp only [ha, Option.bind_some, ADFA.evalFrom_cons] at h0
            cases qa with
            | none => simp [minDAWG] at h0
            | some sa =>
              simp only [minDAWG, ↓reduceIte] at h0
              by_cases hfin : ⟨text.length, Nat.lt_succ_self _⟩ ∈ sa.1
              · simp only [hfin, ↓reduceIte, Option.bind_some] at h0
                cases b with
                | nil => simp at h0
                | cons b₀ bs => simp [ADFA.evalFrom_cons] at h0
              · simp [hfin] at h0
        · exfalso
          simp only [minDAWG, hce, ↓reduceIte] at hev
          by_cases hS' : advanceEndpos text S₀ c ∈ dawgInnerStates text
          · simp [hS'] at hev
          · simp [hS'] at hev

theorem minDAWG_noPadSym {text : List α} {endSym padSym : α} (htp : padSym ∉ text)
    (hne : padSym ≠ endSym) :
    (minDAWG text endSym).NoPadSym padSym := by
  rw [ADFA.noPadSym_iff]
  intro w hw hmem
  rw [ADFA.mem_toDFA_accepts_iff] at hw
  obtain ⟨q, hacc, hev⟩ := hw
  have hq : q = none := by simpa [minDAWG] using hacc
  subst hq
  rw [List.mem_iff_append] at hmem
  obtain ⟨a, b, rfl⟩ := hmem
  rw [ADFA.evalFrom_append] at hev
  cases ha : (minDAWG text endSym).evalFrom (minDAWG text endSym).start a with
  | none => simp [ha] at hev
  | some qa =>
    simp only [ha, Option.bind_some, ADFA.evalFrom_cons] at hev
    cases qa with
    | none => simp [minDAWG] at hev
    | some sa =>
      rcases sa with ⟨Sa, hSa⟩
      simp only [minDAWG, hne, ↓reduceIte] at hev
      by_cases hadv : advanceEndpos text Sa padSym ∈ dawgInnerStates text
      · obtain ⟨j, hj⟩ := dawgInnerStates_nonempty hadv
        simp only [advanceEndpos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨_, _, hchar⟩ := hj
        exact htp (hchar ▸ List.getElem_mem _)
      · simp [hadv] at hev

/-- Exact characterization of the accepted language of `minDAWG text endSym`: it consists of the
`text.length + 1` `$`-terminated suffixes `text.drop i ++ [endSym]` (`i = 0, ..., text.length`). -/
theorem minDAWG_accepts_iff {text : List α} {endSym : α} (hte : endSym ∉ text) (w : List α) :
    w ∈ (minDAWG text endSym).toDFA.accepts ↔
      ∃ i : Fin (text.length + 1), w = text.drop i.val ++ [endSym] := by
  constructor
  · intro hw
    have hend := (ADFA.endSymTerminated_iff _ _).mp (minDAWG_endSymTerminated text endSym) w hw
    obtain ⟨hlast, hdrop⟩ := hend
    have hw_ne : w ≠ [] := by intro h; simp [h] at hlast
    set w₀ := w.dropLast
    have hw_eq : w = w₀ ++ [endSym] := by
      have h1 : w.getLast hw_ne = endSym := by
        rw [List.getLast?_eq_some_getLast hw_ne, Option.some.injEq] at hlast
        exact hlast
      rw [← h1]
      exact (List.dropLast_append_getLast hw_ne).symm
    have hno : endSym ∉ w₀ := fun hm ↦ hdrop endSym hm rfl
    rw [hw_eq] at hw ⊢
    rw [ADFA.mem_toDFA_accepts_iff] at hw
    obtain ⟨q, hacc, hev⟩ := hw
    have hq : q = none := by simpa [minDAWG] using hacc
    subst hq
    rw [ADFA.evalFrom_append_singleton] at hev
    have hev0 := minDAWG_evalFrom_no_endSym text endSym (u := []) List.nil_infix hno
    have hstart : (minDAWG text endSym).start =
        some ⟨endpos text [],
          (endpos_mem_dawgInnerStates_iff text _).mpr ⟨[], List.nil_infix, rfl⟩⟩ := by
      simp only [minDAWG]; congr 1; exact Subtype.ext (endpos_nil text).symm
    rw [hstart, hev0] at hev
    simp only [List.nil_append] at hev
    by_cases hinf : w₀ <:+: text
    · simp only [hinf, ↓reduceDIte, Option.bind_some, minDAWG, ↓reduceIte] at hev
      by_cases hsuf_mem : ⟨text.length, Nat.lt_succ_self _⟩ ∈ endpos text w₀
      · rw [mem_endpos_iff, List.take_length] at hsuf_mem
        obtain ⟨p, hp⟩ := hsuf_mem
        have hplen : p.length ≤ text.length := by
          have := congrArg List.length hp
          simp only [List.length_append] at this
          omega
        refine ⟨⟨p.length, by omega⟩, ?_⟩
        congr 1
        dsimp only
        rw [← hp, List.drop_left]
      · simp [hsuf_mem] at hev
    · simp [hinf] at hev
  · rintro ⟨i, rfl⟩
    rw [ADFA.mem_toDFA_accepts_iff]
    refine ⟨none, Finset.mem_singleton_self none, ?_⟩
    have hno : endSym ∉ text.drop i.val := fun h ↦ hte (List.mem_of_mem_drop h)
    have hinf : text.drop i.val <:+: text := (List.drop_suffix i.val text).isInfix
    have hev0 := minDAWG_evalFrom_no_endSym text endSym (u := []) List.nil_infix hno
    have hstart : (minDAWG text endSym).start =
        some ⟨endpos text [],
          (endpos_mem_dawgInnerStates_iff text _).mpr ⟨[], List.nil_infix, rfl⟩⟩ := by
      simp only [minDAWG]; congr 1; exact Subtype.ext (endpos_nil text).symm
    rw [ADFA.evalFrom_append_singleton, hstart, hev0]
    simp only [List.nil_append, hinf, ↓reduceDIte, Option.bind_some, minDAWG, ↓reduceIte]
    have hmem : ⟨text.length, Nat.lt_succ_self _⟩ ∈ endpos text (text.drop i.val) := by
      rw [mem_endpos_iff, List.take_length]
      exact List.drop_suffix i.val text
    simp [hmem]

theorem minDAWG_languageCard [Fintype α] {text : List α} {endSym : α} (hte : endSym ∉ text) :
    (minDAWG text endSym).languageCard = text.length + 1 := by
  have hacyc := minDAWG_isAcyclic text endSym
  have hfin_eq : (minDAWG text endSym).languageFinset =
      (Finset.univ : Finset (Fin (text.length + 1))).image
        fun i ↦ text.drop i.val ++ [endSym] := by
    ext w
    rw [ADFA.mem_languageFinset_iff hacyc, minDAWG_accepts_iff hte, Finset.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  rw [ADFA.languageCard_eq_card_languageFinset, hfin_eq, Finset.card_image_of_injective,
    Finset.card_fin]
  intro i j hij
  have hlen := congrArg List.length hij
  simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil] at hlen
  exact Fin.ext (by omega)

/-- `minDAWG text endSym` is a minimal ADFA (`ADFA.IsMinimal`): distinct states accept distinct
suffix languages. -/
theorem minDAWG_isMinimal {text : List α} {endSym : α} (hte : endSym ∉ text) :
    (minDAWG text endSym).IsMinimal := by
  rw [ADFA.isMinimal_iff]
  intro q₁ q₂ heq
  have hmem_iff : ∀ w, w ∈ (minDAWG text endSym).toDFA.acceptsFrom (some q₁) ↔
      w ∈ (minDAWG text endSym).toDFA.acceptsFrom (some q₂) := fun w ↦ by rw [heq]
  have hnil : ∀ q : DAWGState text,
      ([] ∈ (minDAWG text endSym).toDFA.acceptsFrom (some q)) ↔ q = none := by
    intro q
    rw [ADFA.mem_toDFA_acceptsFrom_iff]
    simp [minDAWG]
  cases q₁ with
  | none =>
    exact ((hnil q₂).mp ((hmem_iff []).mp ((hnil none).mpr rfl))).symm
  | some s₁ =>
    cases q₂ with
    | none =>
      exact absurd ((hnil (some s₁)).mp ((hmem_iff []).mpr ((hnil none).mpr rfl))) (by simp)
    | some s₂ =>
      rcases s₁ with ⟨S₁, hS₁⟩
      rcases s₂ with ⟨S₂, hS₂⟩
      congr 1
      apply Subtype.ext
      ext i
      obtain ⟨u₁, hu₁, rfl⟩ := (endpos_mem_dawgInnerStates_iff text S₁).mp hS₁
      obtain ⟨u₂, hu₂, rfl⟩ := (endpos_mem_dawgInnerStates_iff text S₂).mp hS₂
      have hchar : ∀ {u : List α} (hu : u <:+: text) (hS : endpos text u ∈ dawgInnerStates text),
          (text.drop i.val ++ [endSym] ∈
            (minDAWG text endSym).toDFA.acceptsFrom (some (some ⟨endpos text u, hS⟩))) ↔
          i ∈ endpos text u := by
        intro u hu hS
        rw [ADFA.mem_toDFA_acceptsFrom_iff, ADFA.evalFrom_append_singleton]
        have hno : endSym ∉ text.drop i.val := fun h ↦ hte (List.mem_of_mem_drop h)
        have hev := minDAWG_evalFrom_no_endSym text endSym hu hno
        rw [hev]
        constructor
        · rintro ⟨q, hacc, hev_q⟩
          have hq : q = none := by simpa [minDAWG] using hacc
          subst hq
          by_cases hinf : u ++ text.drop i.val <:+: text
          · simp only [hinf, ↓reduceDIte, Option.bind_some, minDAWG, ↓reduceIte] at hev_q
            by_cases hsuf_mem :
                ⟨text.length, Nat.lt_succ_self _⟩ ∈ endpos text (u ++ text.drop i.val)
            · rw [mem_endpos_iff, List.take_length] at hsuf_mem
              rw [mem_endpos_iff]
              obtain ⟨p, hp⟩ := hsuf_mem
              have hcat : (p ++ u) ++ text.drop i.val = text.take i.val ++ text.drop i.val := by
                rw [List.append_assoc, hp, List.take_append_drop]
              exact ⟨p, List.append_inj_left' hcat rfl⟩
            · simp [hsuf_mem] at hev_q
          · simp [hinf] at hev_q
        · intro hi
          rw [mem_endpos_iff] at hi
          obtain ⟨p, hp⟩ := hi
          have hsuf : u ++ text.drop i.val <:+ text :=
            ⟨p, by rw [← List.append_assoc, hp, List.take_append_drop]⟩
          have hinf : u ++ text.drop i.val <:+: text := hsuf.isInfix
          refine ⟨none, Finset.mem_singleton_self none, ?_⟩
          simp only [hinf, ↓reduceDIte, Option.bind_some, minDAWG, ↓reduceIte]
          have hlen_mem : ⟨text.length, Nat.lt_succ_self _⟩ ∈
              endpos text (u ++ text.drop i.val) := by
            rw [mem_endpos_iff, List.take_length]
            exact hsuf
          simp [hlen_mem]
      rw [← hchar hu₁ hS₁, ← hchar hu₂ hS₂]
      exact hmem_iff (text.drop i.val ++ [endSym])

end DAWGConstruction

/-! ## Packed DAWG and Corollary 3 (`cor:packed_dawg`) -/

section PackedDAWGSection

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The **Packed DAWG** for a text string `text : List α` avoiding sentinel symbols `endSym` and
`padSym`: the `PADFA` built from the minimal DAWG `minDAWG text endSym` (`main.tex:295-302`). -/
noncomputable def packedDAWG (text : List α) (endSym padSym : α) (hte : endSym ∉ text) :
    PADFA α :=
  PADFA.build (minDAWG text endSym) padSym
    (minDAWG_isWellFormed hte).acyclic (minDAWG_isWellFormed hte).uniqueSource

/-- Exact substring pattern matching correctness of `packedDAWG`: for any pattern `P` avoiding
`endSym` and `padSym` and any packing factor `α_pack ≥ 1`, Algorithm 2 (`PADFA.search`) returns
`matched = true` iff `P` occurs as a substring (`P <:+: text`) of `text`. -/
theorem packedDAWG_substring_iff {text : List α} {endSym padSym : α} (hte : endSym ∉ text)
    {P : List α} (hPe : endSym ∉ P) (hPp : padSym ∉ P) {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    ((packedDAWG text endSym padSym hte).search P α_pack).matched = true ↔ P <:+: text := by
  unfold packedDAWG
  rw [PADFA.search_build_matched_iff (minDAWG_isWellFormed hte).acyclic
      (minDAWG_isWellFormed hte).uniqueSource hPp hα]
  exact minDAWG_evalFrom_start_no_endSym text endSym hPe

/-- Universal constant `C_DAWG` for the `O(n (log n + log σ))` space bound of Corollary 3. -/
noncomputable def packedDAWGSpaceConst : ℕ :=
  2 * (Classical.choose fidOverheadBound_le_linear + 1) + 2 + 2 * padfaSpaceConst

/-- **Corollary 3 (`cor:packed_dawg`, `main.tex:299-302`), space bound**:
For any text `text` of length `n` over an alphabet of size `σ ≥ 2`, the packed DAWG consumes
`O(n (log n + log σ))` bits of space (explicitly at most
`C_DAWG · (n + 1) · (⌈log₂(n + 2)⌉ + ⌈log₂ σ⌉)` bits). -/
theorem corollary3_packed_dawg_space {text : List α} {endSym padSym : α}
    (hσ : 2 ≤ Fintype.card α) (hte : endSym ∉ text) :
    (packedDAWG text endSym padSym hte).totalBits (Fintype.card α) ≤
      packedDAWGSpaceConst * (text.length + 1) *
        (Nat.clog 2 (text.length + 2) + Nat.clog 2 (Fintype.card α)) := by
  unfold packedDAWG
  have hwf := minDAWG_isWellFormed hte
  have hend := minDAWG_endSymTerminated text endSym
  have hThm2 := theorem2_padfa_space (padSym := padSym) hσ hwf hend
  rw [minDAWG_languageCard hte] at hThm2
  set n := text.length with hn_def
  set Vcard := Fintype.card (DAWGState text) with hV_def
  set σ := Fintype.card α with hσ_def
  have hV_le : Vcard ≤ 2 * (n + 1) := by
    have := card_dawgState_le text; omega
  have hclog_σ : 1 ≤ Nat.clog 2 σ := Nat.clog_pos (by omega) (by omega)
  have hclog_V : Nat.clog 2 (Vcard + 1) ≤ Nat.clog 2 (n + 2) + 1 := by
    have hle : Vcard + 1 ≤ 2 * (n + 2) := by omega
    calc Nat.clog 2 (Vcard + 1)
        ≤ Nat.clog 2 (2 * (n + 2)) := Nat.clog_mono_right 2 hle
      _ ≤ Nat.clog 2 2 + Nat.clog 2 (n + 2) := by
          rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2), Nat.pow_add]
          exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) 2) (Nat.le_pow_clog (by omega) (n + 2))
      _ = Nat.clog 2 (n + 2) + 1 := by
          have : Nat.clog 2 2 = 1 := by decide
          omega
  set C_fid := Classical.choose fidOverheadBound_le_linear with hC_def
  have hfid_le : fidOverheadBound Vcard ≤ C_fid * Vcard :=
    Classical.choose_spec fidOverheadBound_le_linear Vcard
  have hpart1 : Vcard * (1 + Nat.clog 2 σ) + fidOverheadBound Vcard ≤
      (2 * (C_fid + 1) + 2) * (n + 1) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) := by
    have h1 : Vcard * (1 + Nat.clog 2 σ) + fidOverheadBound Vcard ≤
        Vcard * (C_fid + 1 + Nat.clog 2 σ) := by
      have : Vcard * (C_fid + 1 + Nat.clog 2 σ) = Vcard * (1 + Nat.clog 2 σ) + C_fid * Vcard := by
        ring
      omega
    have h2 : C_fid + 1 + Nat.clog 2 σ ≤ (C_fid + 2) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) := by
      have ha : (C_fid + 1) * 1 ≤ (C_fid + 1) * Nat.clog 2 σ := Nat.mul_le_mul_left _ hclog_σ
      have hb : (C_fid + 2) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) =
          (C_fid + 2) * Nat.clog 2 (n + 2) + (C_fid + 1) * Nat.clog 2 σ + Nat.clog 2 σ := by ring
      omega
    calc Vcard * (1 + Nat.clog 2 σ) + fidOverheadBound Vcard
        ≤ Vcard * (C_fid + 1 + Nat.clog 2 σ) := h1
      _ ≤ (2 * (n + 1)) * ((C_fid + 2) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ)) :=
          Nat.mul_le_mul hV_le h2
      _ = (2 * (C_fid + 1) + 2) * (n + 1) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) := by ring
  have hpart2 : padfaSpaceConst * (n + 1) * (Nat.clog 2 (Vcard + 1) + Nat.clog 2 σ) ≤
      2 * padfaSpaceConst * (n + 1) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) := by
    have hsum : Nat.clog 2 (Vcard + 1) + Nat.clog 2 σ ≤
        2 * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) := by omega
    calc padfaSpaceConst * (n + 1) * (Nat.clog 2 (Vcard + 1) + Nat.clog 2 σ)
        ≤ padfaSpaceConst * (n + 1) * (2 * (Nat.clog 2 (n + 2) + Nat.clog 2 σ)) :=
          Nat.mul_le_mul_left _ hsum
      _ = 2 * padfaSpaceConst * (n + 1) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) := by ring
  unfold packedDAWGSpaceConst
  simp only [← hn_def, ← hC_def] at hThm2 ⊢
  have hcomb :
      (2 * (C_fid + 1) + 2) * (n + 1) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) +
      2 * padfaSpaceConst * (n + 1) * (Nat.clog 2 (n + 2) + Nat.clog 2 σ) =
      (2 * (C_fid + 1) + 2 + 2 * padfaSpaceConst) * (n + 1) *
        (Nat.clog 2 (n + 2) + Nat.clog 2 σ) := by ring
  omega

/-- **Corollary 3 (`cor:packed_dawg`, `main.tex:299-302`), time bound (exact `ℕ` form)**:
Substring pattern matching for a pattern `P` of length `m` in the packed DAWG of a text `text` of
length `n` runs in at most `m / α + 96 ⌊log₂(n + 1)⌋ + 132` Word-RAM operations
(`O(m / α + log n)`). -/
theorem corollary3_packed_dawg_time {text : List α} {endSym padSym : α} (hte : endSym ∉ text)
    {P : List α} (hPp : padSym ∉ P) {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    ((packedDAWG text endSym padSym hte).search P α_pack).totalSteps ≤
      P.length / α_pack + 96 * Nat.log 2 (text.length + 1) + 132 := by
  unfold packedDAWG
  have h := theorem1_padfa_time (padSym := padSym)
    (minDAWG_isWellFormed hte) (minDAWG_endSymTerminated text endSym) hPp hα
  rwa [minDAWG_languageCard hte] at h

/-- **Corollary 3 (`cor:packed_dawg`, `main.tex:299-302`), time bound (real `log₂` form)**. -/
theorem corollary3_packed_dawg_time_real {text : List α} {endSym padSym : α} (hte : endSym ∉ text)
    {P : List α} (hPp : padSym ∉ P) {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    (((packedDAWG text endSym padSym hte).search P α_pack).totalSteps : ℝ) ≤
      (P.length : ℝ) / (α_pack : ℝ) + 96 * Real.logb 2 ((text.length : ℝ) + 1) + 40 := by
  unfold packedDAWG
  have h := theorem1_padfa_time_real (padSym := padSym)
    (minDAWG_isWellFormed hte) (minDAWG_endSymTerminated text endSym) hPp hα
  rw [minDAWG_languageCard hte] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- **Corollary 3 (`main.tex:305, 791`), optimal `O(m / α)` substring matching time** when
`m ∈ Ω(α log n)`. -/
theorem corollary3_packed_dawg_optimal_time {text : List α} {endSym padSym : α}
    (hte : endSym ∉ text) {P : List α} (hPp : padSym ∉ P) {α_pack c : ℕ} (hα : 1 ≤ α_pack)
    (hm : α_pack * (1 + Nat.log 2 (text.length + 1)) ≤ c * P.length) :
    ((packedDAWG text endSym padSym hte).search P α_pack).totalSteps ≤
      (1 + 132 * c) * (P.length / α_pack + 1) := by
  unfold packedDAWG
  have h := corollary1_optimal_time (padSym := padSym)
    (minDAWG_isWellFormed hte) (minDAWG_endSymTerminated text endSym) hPp hα
    (by rw [minDAWG_languageCard hte]; exact hm)
  exact h

end PackedDAWGSection

end Papers.arxiv_2410_07602
