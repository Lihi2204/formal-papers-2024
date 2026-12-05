module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10355.RootUpward

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum

/-!
# Cut-and-Shuffle Characterization of `√(↑(V_n))`

This module formalizes the cut-and-shuffle generator characterization and exact cardinality
counting in Appendix A of Jérôme Guyot, *On state complexity for subword-closed languages*
(`arXiv:2407.10355`, `main.tex:1220-1261`).

## Main definitions

- `cutShuffle`: the cut-and-shuffle set `CS(w) = ⋃_{w = tv} (t ⧢ v)` (`main.tex:1220`)
- `shuffleList`: explicit list enumeration of all interleavings of two words

## Main results

- `upClosure_cutShuffle_eq_sqrt_upClosure`: `↑(CS(V_n)) = √(↑(V_n))` (`main.tex:1225`)
- `cutShuffle_eq_minimal_sqrt_upClosure`: `CS(V_n)` equals the set of `<+`-minimal words of
  `√(↑(V_n))` (`main.tex:1225`)
- `card_cutShuffle_distinctWord`: `|CS(V_n)| = 2^n - n` (`main.tex:1252`)
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α : Type*}

/-- Definition `cut_shuffle` (`main.tex:1220-1222`): `CS(w) = ⋃_{w = tv} (t ⧢ v)`. -/
def cutShuffle (w : List α) : Language α :=
  { u | ∃ t v : List α, t ++ v = w ∧ ShuffleWord t v u }

/-- Membership in `cutShuffle w`. -/
@[simp]
theorem mem_cutShuffle {w u : List α} :
    u ∈ cutShuffle w ↔ ∃ t v : List α, t ++ v = w ∧ ShuffleWord t v u := by
  unfold cutShuffle
  rfl

/-- If `t` and `v` have disjoint alphabets and both are subwords of `w`, then there exists
`u <+ w` with `ShuffleWord t v u`. -/
private theorem exists_sublist_shuffleWord_of_disjoint {t v w : List α}
    (ht : t <+ w) (hv : v <+ w) (hdisj : Disjoint (wordAlphabet t) (wordAlphabet v)) :
    ∃ u : List α, u <+ w ∧ ShuffleWord t v u := by
  induction w generalizing t v with
  | nil =>
    rw [List.sublist_nil.mp ht, List.sublist_nil.mp hv]
    exact ⟨[], List.Sublist.slnil, .nil⟩
  | cons a w ih =>
    cases ht with
    | cons _ ht' =>
      cases hv with
      | cons _ hv' =>
        rcases ih ht' hv' hdisj with ⟨u, huw, hsh⟩
        exact ⟨u, List.Sublist.cons a huw, hsh⟩
      | @cons_cons v' _ _ hv' =>
        have hdisj' : Disjoint (wordAlphabet t) (wordAlphabet v') :=
          hdisj.mono_right (fun _ hx ↦
            mem_wordAlphabet.mpr (List.mem_cons_of_mem a (mem_wordAlphabet.mp hx)))
        rcases ih ht' hv' hdisj' with ⟨u, huw, hsh⟩
        exact ⟨a :: u, List.Sublist.cons_cons a huw, .right a hsh⟩
    | @cons_cons t' _ _ ht' =>
      cases hv with
      | cons _ hv' =>
        have hdisj' : Disjoint (wordAlphabet t') (wordAlphabet v) :=
          hdisj.mono_left (fun _ hx ↦
            mem_wordAlphabet.mpr (List.mem_cons_of_mem a (mem_wordAlphabet.mp hx)))
        rcases ih ht' hv' hdisj' with ⟨u, huw, hsh⟩
        exact ⟨a :: u, List.Sublist.cons_cons a huw, .left a hsh⟩
      | @cons_cons v' _ _ hv' =>
        exfalso
        exact Set.disjoint_left.mp hdisj
          (mem_wordAlphabet.mpr List.mem_cons_self) (mem_wordAlphabet.mpr List.mem_cons_self)

/-- Proposition `prop-minimal-sqrt-Ln` (`main.tex:1225-1228`), part 2:
`↑(CS(V_n)) = √(↑(V_n))`. -/
theorem upClosure_cutShuffle_eq_sqrt_upClosure {n : ℕ} (a : Fin n ↪ α) :
    upClosure (cutShuffle (distinctWord a)) =
      sqrtLang (upClosure ({distinctWord a} : Language α)) := by
  let V := distinctWord a
  ext w
  rw [mem_upClosure, mem_sqrtLang, mem_upClosure_singleton]
  constructor
  · rintro ⟨u, hu, huw⟩
    rcases mem_cutShuffle.mp hu with ⟨t, v, htv, hsh⟩
    exact (htv ▸ hsh.sublist_left.append hsh.sublist_right).trans (huw.append huw)
  · intro hVw
    rcases List.sublist_append_iff.mp hVw with ⟨t, v, htv, htw, hvw⟩
    have hdisj : Disjoint (wordAlphabet t) (wordAlphabet v) := by
      have hnd : (t ++ v).Nodup := htv ▸ nodup_distinctWord a
      rw [List.nodup_append] at hnd
      exact Set.disjoint_left.mpr fun x hxt hxv ↦
        hnd.2.2 x (mem_wordAlphabet.mp hxt) x (mem_wordAlphabet.mp hxv) rfl
    rcases exists_sublist_shuffleWord_of_disjoint htw hvw hdisj with ⟨u, huw, hsh⟩
    exact ⟨u, mem_cutShuffle.mpr ⟨t, v, htv.symm, hsh⟩, huw⟩

/-- Proposition `prop-minimal-sqrt-Ln` (`main.tex:1225-1228`), part 1:
`CS(V_n)` is the exact set of `<+`-minimal words of `√(↑(V_n))`. -/
theorem cutShuffle_eq_minimal_sqrt_upClosure {n : ℕ} (a : Fin n ↪ α) :
    cutShuffle (distinctWord a) =
      { u ∈ sqrtLang (upClosure ({distinctWord a} : Language α)) |
        ∀ v ∈ sqrtLang (upClosure ({distinctWord a} : Language α)), v <+ u → v = u } := by
  let V := distinctWord a
  let L := sqrtLang (upClosure ({V} : Language α))
  have hlen_ge : ∀ w ∈ L, n ≤ w.length := by
    intro w hw
    have hsub : V <+ w ++ w := mem_upClosure_singleton.mp (mem_sqrtLang.mp hw)
    have hmem : ∀ i : Fin n, a i ∈ w := by
      intro i
      have : a i ∈ w ++ w := hsub.subset ((mem_distinctWord a).mpr ⟨i, rfl⟩)
      simpa using this
    classical
    have hcard : n ≤ w.toFinset.card := by
      have hinj : (Finset.univ : Finset (Fin n)).image a ⊆ w.toFinset := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨i, -, rfl⟩
        exact List.mem_toFinset.mpr (hmem i)
      have := Finset.card_le_card hinj
      rwa [Finset.card_image_of_injective _ a.injective, Finset.card_fin] at this
    exact hcard.trans (List.toFinset_card_le w)
  have hlen_cs : ∀ u ∈ cutShuffle V, u.length = n := by
    rintro u ⟨t, v, htv, hsh⟩
    have := congrArg List.length htv
    rw [List.length_append, length_distinctWord] at this
    rw [hsh.length, this]
  ext u
  constructor
  · intro hu
    refine ⟨?_, ?_⟩
    · rw [← upClosure_cutShuffle_eq_sqrt_upClosure a]
      exact subset_upClosure _ hu
    · intro v hv hvu
      have h1 : n ≤ v.length := hlen_ge v hv
      have h2 : u.length = n := hlen_cs u hu
      have h3 : v.length ≤ u.length := hvu.length_le
      exact hvu.eq_of_length (by omega)
  · rintro ⟨hu, hmin⟩
    have hu' : u ∈ upClosure (cutShuffle V) := by
      rw [upClosure_cutShuffle_eq_sqrt_upClosure a]
      exact hu
    rcases mem_upClosure.mp hu' with ⟨w, hw, hwu⟩
    have hwL : w ∈ L := by
      change w ∈ sqrtLang (upClosure ({V} : Language α))
      rw [← upClosure_cutShuffle_eq_sqrt_upClosure a]
      exact subset_upClosure _ hw
    rw [← hmin w hwL hwu]
    exact hw

/-- Explicit list enumeration of all shuffles of `t` and `v`. -/
def shuffleList : List α → List α → List (List α)
  | [], v => [v]
  | a :: t, [] => [a :: t]
  | a :: t, b :: v =>
    (shuffleList t (b :: v)).map (a :: ·) ++ (shuffleList (a :: t) v).map (b :: ·)

/-- Membership in `shuffleList t v` is equivalent to `ShuffleWord t v w`. -/
theorem mem_shuffleList {t v w : List α} : w ∈ shuffleList t v ↔ ShuffleWord t v w := by
  induction t generalizing v w with
  | nil =>
    simp only [shuffleList, List.mem_singleton]
    exact shuffleWord_nil_left_iff.symm
  | cons a t iht =>
    induction v generalizing w with
    | nil =>
      simp only [shuffleList, List.mem_singleton]
      exact shuffleWord_nil_right_iff.symm
    | cons b v ihv =>
      simp only [shuffleList, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩)
        · exact .left a (iht.mp hw')
        · exact .right b (ihv.mp hw')
      · intro h
        cases h with
        | left _ h' => exact Or.inl ⟨_, iht.mpr h', rfl⟩
        | right _ h' => exact Or.inr ⟨_, ihv.mpr h', rfl⟩

/-- Length of `shuffleList t v` equals `Nat.choose (t.length + v.length) t.length`. -/
theorem length_shuffleList (t v : List α) :
    (shuffleList t v).length = Nat.choose (t.length + v.length) t.length := by
  induction t generalizing v with
  | nil => simp [shuffleList]
  | cons a t iht =>
    induction v with
    | nil => simp [shuffleList]
    | cons b v ihv =>
      simp only [shuffleList, List.length_append, List.length_map, iht, ihv, List.length_cons]
      have h1 : t.length + (v.length + 1) = t.length + v.length + 1 := by omega
      have h2 : t.length + 1 + v.length = t.length + v.length + 1 := by omega
      have h3 : t.length + 1 + (v.length + 1) = (t.length + v.length + 1) + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ (t.length + v.length + 1) t.length).symm

/-- When `t` and `v` have disjoint alphabets, `shuffleList t v` has no duplicates. -/
theorem nodup_shuffleList {t v : List α} (hdisj : Disjoint (wordAlphabet t) (wordAlphabet v)) :
    (shuffleList t v).Nodup := by
  induction t generalizing v with
  | nil => simp [shuffleList]
  | cons a t iht =>
    induction v with
    | nil => simp [shuffleList]
    | cons b v ihv =>
      have hab : a ≠ b := fun h ↦
        Set.disjoint_left.mp hdisj
          (mem_wordAlphabet.mpr List.mem_cons_self)
          (mem_wordAlphabet.mpr (h ▸ List.mem_cons_self))
      have hdisj₁ : Disjoint (wordAlphabet t) (wordAlphabet (b :: v)) :=
        hdisj.mono_left fun _ hx ↦
          mem_wordAlphabet.mpr (List.mem_cons_of_mem a (mem_wordAlphabet.mp hx))
      have hdisj₂ : Disjoint (wordAlphabet (a :: t)) (wordAlphabet v) :=
        hdisj.mono_right fun _ hx ↦
          mem_wordAlphabet.mpr (List.mem_cons_of_mem b (mem_wordAlphabet.mp hx))
      rw [shuffleList, List.nodup_append]
      refine ⟨(iht hdisj₁).map List.cons_injective, (ihv hdisj₂).map List.cons_injective, ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨x', -, rfl⟩
      rcases List.mem_map.mp hy with ⟨y', -, rfl⟩
      exact hab (List.cons.inj hxy).1

/-- A permutation `u` of a duplicate-free word `w` preserving all adjacent pairs `[w[i], w[i+1]]`
must equal `w`. -/
private theorem eq_of_perm_of_adj_sublist {w u : List α} (hnd : w.Nodup) (hperm : u.Perm w)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < w.length), [w[i], w[i + 1]] <+ u) : u = w := by
  induction w generalizing u with
  | nil => exact hperm.symm.nil_eq.symm
  | cons a w ih =>
    cases w with
    | nil => exact List.perm_singleton.mp hperm
    | cons b w' =>
      cases u with
      | nil => exact absurd hperm.nil_eq (by simp)
      | cons c u' =>
        have hac : c = a := by
          by_contra hne
          have hcmem : c ∈ a :: b :: w' := hperm.subset List.mem_cons_self
          have hcbw : c ∈ b :: w' := (List.mem_cons.mp hcmem).resolve_left hne
          rcases List.mem_iff_getElem.mp hcbw with ⟨j, hj, hcj⟩
          have hj_lt : j + 1 < (a :: b :: w').length := by simpa using hj
          have hpair : [(a :: b :: w')[j], (a :: b :: w')[j + 1]] <+ c :: u' := hadj j hj_lt
          have hsecond : (a :: b :: w')[j + 1] = c := by simpa using hcj
          have hfirst_ne : (a :: b :: w')[j] ≠ c := by
            rw [← hsecond]
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hnd
              (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 1, hj_lt⟩) heq
            simp at hinj
          cases hpair with
          | cons _ htail =>
            have hcu' : c ∈ u' := htail.subset (by simp [hsecond])
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr hnd)).1 hcu'
          | cons_cons _ _ =>
            exact hfirst_ne rfl
        subst hac
        congr 1
        have hnd' : (b :: w').Nodup := (List.nodup_cons.mp hnd).2
        have hperm' : u'.Perm (b :: w') := (List.perm_cons c).mp hperm
        refine ih hnd' hperm' fun i hi ↦ ?_
        have hpair := hadj (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at hpair
        have hne_c : (b :: w')[i] ≠ c := fun h ↦
          (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem _)
        generalize hx : (b :: w')[i] = x at hpair hne_c
        cases hpair with
        | cons _ htail => exact htail
        | cons_cons _ _ => exact absurd rfl hne_c

/-- For `k₁ < k₂`, any word belonging to both `(w.take k₁) ⧢ (w.drop k₁)` and
`(w.take k₂) ⧢ (w.drop k₂)` must equal `w`. -/
private theorem eq_of_shuffleWord_two_cuts {w u : List α} (hnd : w.Nodup)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (h₁ : ShuffleWord (w.take k₁) (w.drop k₁) u)
    (h₂ : ShuffleWord (w.take k₂) (w.drop k₂) u) : u = w := by
  have hperm : u.Perm w := by
    simpa [List.take_append_drop] using h₁.perm
  refine eq_of_perm_of_adj_sublist hnd hperm fun i hi ↦ ?_
  by_cases hle : k₁ ≤ i
  · have hsub : [w[i], w[i + 1]] <+ w.drop k₁ := by
      have hd : (w.drop k₁).drop (i - k₁) = w[i] :: w[i + 1] :: w.drop (i + 2) := by
        rw [List.drop_drop, Nat.add_sub_of_le hle,
          List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      rw [← List.take_append_drop (i - k₁) (w.drop k₁), hd]
      exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans
        (List.sublist_append_right _ _)
    exact hsub.trans h₁.sublist_right
  · have hsub : [w[i], w[i + 1]] <+ w.take k₂ := by
      have hlen : i + 1 < (w.take k₂).length := by
        rw [List.length_take]
        omega
      have hd : (w.take k₂).drop i = w[i] :: w[i + 1] :: (w.take k₂).drop (i + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hlen]
        simp [List.getElem_take]
      rw [← List.take_append_drop i (w.take k₂), hd]
      exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans
        (List.sublist_append_right _ _)
    exact hsub.trans h₂.sublist_left

/-- Proposition `inversion_counting` (`main.tex:1252-1260`): for an `n`-letter word `V_n` with all
letters distinct, `|CS(V_n)| = 2^n - n`. -/
theorem card_cutShuffle_distinctWord {n : ℕ} (a : Fin n ↪ α) :
    Set.ncard (cutShuffle (distinctWord a) : Set (List α)) = 2 ^ n - n := by
  classical
  let V := distinctWord a
  have hVnd : V.Nodup := nodup_distinctWord a
  have hVlen : V.length = n := length_distinctWord a
  cases n with
  | zero =>
    have hVnil : V = [] := List.eq_nil_of_length_eq_zero hVlen
    have hEq : (cutShuffle V : Set (List α)) = ({[]} : Set (List α)) := by
      ext u
      change u ∈ cutShuffle V ↔ u ∈ ({[]} : Set (List α))
      simp only [mem_cutShuffle, hVnil, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, v, htv, hsh⟩
        rcases List.append_eq_nil_iff.mp htv with ⟨rfl, rfl⟩
        exact shuffleWord_nil_left_iff.mp hsh
      · rintro rfl
        exact ⟨[], [], rfl, .nil⟩
    rw [hEq, Set.ncard_singleton]
    norm_num
  | succ m =>
    let S (k : ℕ) : Finset (List α) := (shuffleList (V.take k) (V.drop k)).toFinset
    have hV_mem_S : ∀ k, V ∈ S k := by
      intro k
      rw [List.mem_toFinset, mem_shuffleList]
      simpa [List.take_append_drop] using
        (ShuffleWord.nil_right (V.take k)).append (ShuffleWord.nil_left (V.drop k))
    have hS_card : ∀ k ≤ m + 1, (S k).card = Nat.choose (m + 1) k := by
      intro k hk
      have hdisj : Disjoint (wordAlphabet (V.take k)) (wordAlphabet (V.drop k)) := by
        have hnd' : (V.take k ++ V.drop k).Nodup := by rwa [List.take_append_drop]
        rw [List.nodup_append] at hnd'
        exact Set.disjoint_left.mpr fun x hxt hxv ↦
          hnd'.2.2 x (mem_wordAlphabet.mp hxt) x (mem_wordAlphabet.mp hxv) rfl
      rw [List.toFinset_card_of_nodup (nodup_shuffleList hdisj), length_shuffleList,
        List.length_take_of_le (by omega), List.length_drop, hVlen, Nat.add_sub_of_le hk]
    let total : Finset (List α) :=
      insert V ((Finset.Ico 1 (m + 1)).biUnion fun k ↦ (S k).erase V)
    have hEq : (cutShuffle V : Set (List α)) = (total : Set (List α)) := by
      ext u
      change u ∈ cutShuffle V ↔ u ∈ (total : Set (List α))
      simp only [mem_cutShuffle, Finset.mem_coe, total, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_Ico, Finset.mem_erase, S, List.mem_toFinset, mem_shuffleList]
      constructor
      · rintro ⟨t, v, htv, hsh⟩
        by_cases hu : u = V
        · exact Or.inl hu
        · right
          have ht_eq : t = V.take t.length := by rw [← htv, List.take_left]
          have hv_eq : v = V.drop t.length := by rw [← htv, List.drop_left]
          have hlen_le : t.length ≤ m + 1 := by
            have := congrArg List.length htv
            rw [List.length_append, hVlen] at this
            omega
          have ht_pos : 1 ≤ t.length := by
            by_contra h0
            have hteq : t = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hteq
            have hvV : v = V := by simpa using htv
            subst hvV
            exact hu (shuffleWord_nil_left_iff.mp hsh)
          have ht_lt : t.length < m + 1 := by
            by_contra hge
            have hv0 : v = [] := by
              have := congrArg List.length htv
              rw [List.length_append, hVlen] at this
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hv0
            have htV : t = V := by simpa using htv
            subst htV
            exact hu (shuffleWord_nil_right_iff.mp hsh)
          exact ⟨t.length, ⟨ht_pos, ht_lt⟩, hu, ht_eq ▸ hv_eq ▸ hsh⟩
      · rintro (rfl | ⟨k, -, -, hsh⟩)
        · exact ⟨[], V, rfl, ShuffleWord.nil_left V⟩
        · exact ⟨V.take k, V.drop k, List.take_append_drop k V, hsh⟩
    have hnotmem : V ∉ (Finset.Ico 1 (m + 1)).biUnion fun k ↦ (S k).erase V := by
      simp
    have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 (m + 1) : Set ℕ)
        (fun k ↦ (S k).erase V) := by
      intro k₁ _ k₂ _ hne
      change Disjoint ((S k₁).erase V) ((S k₂).erase V)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [Finset.mem_erase, List.mem_toFinset, mem_shuffleList] at hu₁ hu₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hu₁.1 (eq_of_shuffleWord_two_cuts hVnd hlt hu₁.2 hu₂.2)
      · exact hu₁.1 (eq_of_shuffleWord_two_cuts hVnd hgt hu₂.2 hu₁.2)
    have hcard_total : total.card = 2 ^ (m + 1) - (m + 1) := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hdisj]
      have hsum : ∑ k ∈ Finset.Ico 1 (m + 1), ((S k).erase V).card =
          ∑ k ∈ Finset.Ico 1 (m + 1), (Nat.choose (m + 1) k - 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k ≤ m + 1 := le_of_lt (Finset.mem_Ico.mp hk).2
        rw [Finset.card_erase_of_mem (hV_mem_S k), hS_card k hkle]
      rw [hsum]
      have h1le : ∀ k ∈ Finset.Ico 1 (m + 1), 1 ≤ Nat.choose (m + 1) k := fun k hk ↦
        Nat.choose_pos (le_of_lt (Finset.mem_Ico.mp hk).2)
      have hsum_add : (∑ k ∈ Finset.Ico 1 (m + 1), (Nat.choose (m + 1) k - 1)) + m =
          ∑ k ∈ Finset.Ico 1 (m + 1), Nat.choose (m + 1) k := by
        calc
          (∑ k ∈ Finset.Ico 1 (m + 1), (Nat.choose (m + 1) k - 1)) + m
              = (∑ k ∈ Finset.Ico 1 (m + 1), (Nat.choose (m + 1) k - 1)) +
                  ∑ _k ∈ Finset.Ico 1 (m + 1), (1 : ℕ) := by simp
          _ = ∑ k ∈ Finset.Ico 1 (m + 1), (Nat.choose (m + 1) k - 1 + 1) :=
                (Finset.sum_add_distrib).symm
          _ = ∑ k ∈ Finset.Ico 1 (m + 1), Nat.choose (m + 1) k :=
                Finset.sum_congr rfl fun k hk ↦ Nat.sub_add_cancel (h1le k hk)
      have hfull : (∑ k ∈ Finset.Ico 1 (m + 1), Nat.choose (m + 1) k) + 2 = 2 ^ (m + 1) := by
        have hbinom := Nat.sum_range_choose (m + 1)
        rw [Finset.sum_range_succ, Nat.choose_self] at hbinom
        have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.choose_zero_right] at hbinom
        omega
      omega
    rw [hEq, Set.ncard_coe_finset, hcard_total]

end Papers.arxiv_2407_10355

end
