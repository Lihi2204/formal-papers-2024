module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.Defs

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Simon's Congruence and Fundamental Lemmas

Formalization of Section 2 (`sec-basics`) of Philippe Schnoebelen and Isa Vialard,
"On the piecewise complexity of words" (`arXiv:2412.16560`).

## Main results

* `subwordDist_append_insert` (Lemma `lem-uv-uav`, Eq. `eq-uv-uav`):
  `δ(u ++ v, u ++ a :: v) = δ(u, u ++ [a]) + δ(a :: v, v) = r(u, a) + ℓ(a, v)`.
* `simonEquiv_convex` (Lemma `lem-useful` (1), `it-convex`).
* `simonEquiv_append_iff_factorization` (Lemma `lem-useful` (2), `it-carac-richn`).
* `simonEquiv_diff_letter` (Lemma `lem-useful` (3), `it-diff-let`).
* `simonEquiv_exists_upperbound` (Lemma `lem-useful` (4), `it-upperbound`).
* `simonEquiv_exists_shorter_subword` (Lemma `lem-useful` (5), `it-shorter`), via
  `isReduced_length_eq_of_simonEquiv` (all `k`-reduced words in a `~_k`-class have equal length).
* `simonEquiv_pumping` (Lemma `lem-useful` (6), `it-pumping`).
* `simonEquiv_class_subsingleton_or_infinite` (Lemma `lem-useful` (7), `it-sing-inf`).
-/

public section

namespace Papers.arxiv_2412_16560

universe u

variable {A : Type u}

section SublistHelpers

/-- If `s` is a subword of `u ++ v` and not a subword of `u`, then `s` splits at the first letter
where embedding in `u` fails: `s = s₁ ++ c :: s₂` with `s₁.Sublist u`, `¬ (s₁ ++ [c]).Sublist u`,
and `(c :: s₂).Sublist v`. -/
theorem sublist_append_split_left {s u v : List A} (huv : s.Sublist (u ++ v))
    (hnu : ¬ s.Sublist u) :
    ∃ s₁ c s₂, s = s₁ ++ c :: s₂ ∧ s₁.Sublist u ∧ ¬ (s₁ ++ [c]).Sublist u ∧
      (c :: s₂).Sublist v := by
  classical
  have hex : ∃ n : ℕ, ¬ (s.take n).Sublist u := ⟨s.length, by simpa using hnu⟩
  set m := Nat.find hex
  have hm_not : ¬ (s.take m).Sublist u := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_not
    exact hm_not (List.nil_sublist u)
  have hm_le : m ≤ s.length := Nat.find_min' hex (by simpa using hnu)
  have hprev : (s.take (m - 1)).Sublist u := by
    by_contra hnot
    have := Nat.find_min' hex hnot
    omega
  have hlt : m - 1 < s.length := by omega
  let s₁ := s.take (m - 1)
  let c := s[m - 1]
  let s₂ := s.drop m
  have hdrop_eq : s.drop (m - 1) = c :: s₂ := by
    rw [List.drop_eq_getElem_cons hlt]
    congr 2
    omega
  have hs_eq : s = s₁ ++ c :: s₂ := by
    rw [← hdrop_eq]
    exact (List.take_append_drop (m - 1) s).symm
  have htake_m : s.take m = s₁ ++ [c] := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_add_one]
    simp [s₁, c, hlt]
  have hnot_c : ¬ (s₁ ++ [c]).Sublist u := by rwa [← htake_m]
  have hcs₂ : (c :: s₂).Sublist v := by
    obtain ⟨t₁, t₂, ht_eq, ht₁, ht₂⟩ := sublist_append_iff.mp huv
    have hlen_lt : t₁.length < m := by
      by_contra hge
      have hsub : (s.take m).Sublist t₁ := by
        rw [← ht_eq, List.take_append_of_le_length (by omega)]
        exact List.take_sublist m t₁
      exact hm_not (hsub.trans ht₁)
    have hsub_drop : (s.drop (m - 1)).Sublist t₂ := by
      have ht2_eq : s.drop t₁.length = t₂ := by
        rw [← ht_eq, List.drop_left]
      rw [← ht2_eq]
      have hd : s.drop (m - 1) = (s.drop t₁.length).drop (m - 1 - t₁.length) := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [hd]
      exact List.drop_sublist _ _
    rw [← hdrop_eq]
    exact hsub_drop.trans ht₂
  exact ⟨s₁, c, s₂, hs_eq, hprev, hnot_c, hcs₂⟩

/-- Mirror of `sublist_append_split_left`: if `s.Sublist (u ++ v)` and `¬ s.Sublist v`, then
`s = s₁ ++ c :: s₂` with `s₂.Sublist v`, `¬ (c :: s₂).Sublist v`, and `(s₁ ++ [c]).Sublist u`. -/
theorem sublist_append_split_right {s u v : List A} (huv : s.Sublist (u ++ v))
    (hnv : ¬ s.Sublist v) :
    ∃ s₁ c s₂, s = s₁ ++ c :: s₂ ∧ s₂.Sublist v ∧ ¬ (c :: s₂).Sublist v ∧
      (s₁ ++ [c]).Sublist u := by
  have huvr : s.reverse.Sublist (v.reverse ++ u.reverse) := by
    simpa [List.reverse_append] using List.reverse_sublist.mpr huv
  have hnvr : ¬ s.reverse.Sublist v.reverse := by
    simpa [List.reverse_sublist] using hnv
  obtain ⟨r₁, c, r₂, hreq, hr₁, hnr₁, hcr₂⟩ := sublist_append_split_left huvr hnvr
  refine ⟨r₂.reverse, c, r₁.reverse, ?_, ?_, ?_, ?_⟩
  · have := congrArg List.reverse hreq
    simpa [List.reverse_append, List.reverse_cons] using this
  · rw [← List.reverse_sublist, List.reverse_reverse]
    exact hr₁
  · intro h
    have hr := List.reverse_sublist.mpr h
    simp only [List.reverse_cons, List.reverse_reverse] at hr
    exact hnr₁ hr
  · rw [← List.reverse_sublist]
    simpa [List.reverse_append] using hcr₂

/-- If `s.Sublist (u ++ [a])` and `¬ s.Sublist u`, then `s` ends with `a` and its prefix before `a`
is a subword of `u`. -/
theorem sublist_concat_of_not_sublist {s u : List A} {a : A}
    (h1 : s.Sublist (u ++ [a])) (h2 : ¬ s.Sublist u) :
    ∃ t, s = t ++ [a] ∧ t.Sublist u ∧ ¬ (t ++ [a]).Sublist u := by
  obtain ⟨s₁, c, s₂, rfl, hs₁, hns₁, hcs₂⟩ := sublist_append_split_left h1 h2
  cases hcs₂ with
  | cons _ hnil => cases hnil
  | cons_cons _ hnil =>
    cases hnil
    exact ⟨s₁, rfl, hs₁, hns₁⟩

/-- If `s.Sublist (a :: u)` and `¬ s.Sublist u`, then `s = a :: t` with `t.Sublist u`. -/
theorem sublist_cons_of_not_sublist {s u : List A} {a : A}
    (h1 : s.Sublist (a :: u)) (h2 : ¬ s.Sublist u) :
    ∃ t, s = a :: t ∧ t.Sublist u ∧ ¬ (a :: t).Sublist u := by
  cases h1 with
  | cons _ h' => exact absurd h' h2
  | cons_cons _ h' => exact ⟨_, rfl, h', h2⟩

/-- If `a ∉ v` and `(t ++ [a]).Sublist (u ++ v)`, then `(t ++ [a]).Sublist u`. -/
theorem sublist_append_left_of_not_mem {t u v : List A} {a : A}
    (hsub : (t ++ [a]).Sublist (u ++ v)) (ha : a ∉ v) : (t ++ [a]).Sublist u := by
  obtain ⟨s₁, s₂, heq, hs₁, hs₂⟩ := sublist_append_iff.mp hsub
  cases s₂ with
  | nil =>
    rw [List.append_nil] at heq
    exact heq ▸ hs₁
  | cons b s₂' =>
    have hmem : a ∈ b :: s₂' := by
      have hlast : (s₁ ++ b :: s₂').getLast (by simp) = (t ++ [a]).getLast (by simp) := by
        simp [heq]
      rw [List.getLast_append_of_ne_nil _ (by simp)] at hlast
      simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a []),
        List.getLast_singleton] at hlast
      rw [← hlast]
      exact List.getLast_mem _
    exact absurd (hs₂.subset hmem) ha

/-- If `(s₁ ++ a :: s₂).Sublist (u ++ w)` and `¬ (s₁ ++ [a]).Sublist u`, then
`(a :: s₂).Sublist w`. -/
theorem suffix_sublist_of_not_prefix_sublist {s₁ s₂ u w : List A} {a : A}
    (hsub : (s₁ ++ a :: s₂).Sublist (u ++ w)) (hnu : ¬ (s₁ ++ [a]).Sublist u) :
    (a :: s₂).Sublist w := by
  obtain ⟨t₁, t₂, heq, ht₁, ht₂⟩ := sublist_append_iff.mp hsub
  have hlt : t₁.length ≤ s₁.length := by
    by_contra hgt
    have hpre : (s₁ ++ [a]).Sublist t₁ := by
      have htake : (s₁ ++ a :: s₂).take (s₁.length + 1) = s₁ ++ [a] := by
        rw [List.take_append, List.take_of_length_le (Nat.le_succ _)]
        have h1 : s₁.length + 1 - s₁.length = 1 := by omega
        rw [h1]
        simp
      rw [← htake, ← heq, List.take_append_of_le_length (by omega)]
      exact List.take_sublist _ _
    exact hnu (hpre.trans ht₁)
  have hdrop : (s₁ ++ a :: s₂).drop s₁.length = a :: s₂ := by simp
  have ht2 : (s₁ ++ a :: s₂).drop t₁.length = t₂ := by rw [← heq, List.drop_left]
  rw [← hdrop]
  have hd : (s₁ ++ a :: s₂).drop s₁.length =
      ((s₁ ++ a :: s₂).drop t₁.length).drop (s₁.length - t₁.length) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hd, ht2]
  exact (List.drop_sublist _ _).trans ht₂

/-- Strict subword implies existence of an intermediate 1-letter-shorter subword. -/
theorem exists_sublist_length_pred {u v : List A} (hsub : u.Sublist v) (hlt : u.length < v.length) :
    ∃ w, u.Sublist w ∧ w.Sublist v ∧ w.length + 1 = v.length := by
  induction hsub with
  | slnil => simp at hlt
  | cons a h _ =>
    exact ⟨_, h, List.Sublist.cons a (List.Sublist.refl _), by simp⟩
  | cons_cons a h ih =>
    simp only [List.length_cons] at hlt
    obtain ⟨w, h1, h2, hlen⟩ := ih (by omega)
    exact ⟨a :: w, h1.cons_cons a, h2.cons_cons a, by simp [hlen]⟩

/-- A 1-letter-shorter subword of `v` is obtained by deleting a single letter. -/
theorem exists_delete_of_sublist_length_pred {w v : List A} (hsub : w.Sublist v)
    (hlen : w.length + 1 = v.length) :
    ∃ v₁ a v₂, v = v₁ ++ a :: v₂ ∧ w = v₁ ++ v₂ := by
  induction hsub with
  | slnil => simp at hlen
  | cons a h _ =>
    simp only [List.length_cons] at hlen
    have heq : _ = _ := h.eq_of_length (by omega)
    exact ⟨[], a, _, rfl, heq⟩
  | cons_cons a h ih =>
    simp only [List.length_cons] at hlen
    obtain ⟨v₁, b, v₂, rfl, rfl⟩ := ih (by omega)
    exact ⟨a :: v₁, b, v₂, rfl, rfl⟩

end SublistHelpers

section LemmaUVUAV

/-- Lemma `lem-uv-uav` (Eq. `eq-uv-uav`, Sakarovitch–Simon Lemma 6.2.13) in `SimonEquiv` form:
`u ++ v ~_k u ++ a :: v ↔ k ≤ r(u, a) + ℓ(a, v)`. -/
theorem simonEquiv_append_insert_iff {k : ℕ} {u v : List A} {a : A} :
    SimonEquiv k (u ++ v) (u ++ a :: v) ↔ k ≤ rightDistLetter u a + leftDistLetter a v := by
  constructor
  · intro heq
    obtain ⟨t₁, ht₁, hnt₁, hlen₁⟩ := exists_rightDistLetter_distinguisher u a
    obtain ⟨t₂, ht₂, hnt₂, hlen₂⟩ := exists_leftDistLetter_distinguisher a v
    by_contra hgt
    have hslen : (t₁ ++ a :: t₂).length ≤ k := by
      simp only [List.length_append, List.length_cons]
      omega
    have hsub_uav : (t₁ ++ a :: t₂).Sublist (u ++ a :: v) :=
      ht₁.append (ht₂.cons_cons a)
    have hsub_uv : (t₁ ++ a :: t₂).Sublist (u ++ v) := (heq.sublist_iff hslen).mpr hsub_uav
    have hsub_v : (a :: t₂).Sublist v := suffix_sublist_of_not_prefix_sublist hsub_uv hnt₁
    exact hnt₂ hsub_v
  · intro hle
    refine SimonEquiv.mk fun s hslen ↦ ?_
    constructor
    · intro hsub
      exact hsub.trans ((List.Sublist.refl u).append (List.sublist_cons_self a v))
    · intro hsub
      by_cases huv : s.Sublist (u ++ v)
      · exact huv
      · obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := sublist_append_iff.mp hsub
        cases hs₂ with
        | cons _ hs₂' => exact absurd (hs₁.append hs₂') huv
        | cons_cons _ hs₂' =>
          rename_i s₂'
          simp only [List.length_append, List.length_cons] at hslen
          have hor : (s₁ ++ [a]).length ≤ rightDistLetter u a ∨
              (a :: s₂').length ≤ leftDistLetter a v := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          rcases hor with hl | hr
          · have hequ : SimonEquiv (rightDistLetter u a) u (u ++ [a]) :=
              le_rightDistLetter_iff.mp le_rfl
            have hs1a : (s₁ ++ [a]).Sublist u :=
              (hequ.sublist_iff hl).mpr (hs₁.append (List.Sublist.refl [a]))
            have : (s₁ ++ a :: s₂').Sublist (u ++ v) := by
              simpa [List.append_assoc] using hs1a.append hs₂'
            exact absurd this huv
          · have heqv : SimonEquiv (leftDistLetter a v) (a :: v) v :=
              le_leftDistLetter_iff.mp le_rfl
            have has2 : (a :: s₂').Sublist v :=
              (heqv.sublist_iff hr).mp (hs₂'.cons_cons a)
            exact absurd (hs₁.append has2) huv

/-- Lemma `lem-uv-uav` (Eq. `eq-uv-uav`, Sakarovitch–Simon Lemma 6.2.13):
`δ(u ++ v, u ++ a :: v) = δ(u, u ++ [a]) + δ(a :: v, v) = r(u, a) + ℓ(a, v)`. -/
theorem subwordDist_append_insert (u v : List A) (a : A) :
    subwordDist (u ++ v) (u ++ a :: v) = rightDist u [a] + leftDist [a] v := by
  rw [← coe_rightDistLetter, ← coe_leftDistLetter, ← Nat.cast_add]
  apply le_antisymm
  · by_contra hgt
    rw [not_le] at hgt
    have hsucc : ((rightDistLetter u a + leftDistLetter a v + 1 : ℕ) : ENat) ≤
        subwordDist (u ++ v) (u ++ a :: v) := by
      cases hd : subwordDist (u ++ v) (u ++ a :: v) with
      | top => exact le_top
      | coe m =>
        rw [hd] at hgt
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
    have heq := coe_le_subwordDist_iff.mp hsucc
    have hle := simonEquiv_append_insert_iff.mp heq
    omega
  · rw [coe_le_subwordDist_iff, simonEquiv_append_insert_iff]

/-- Natural-number form of Lemma `lem-uv-uav`:
`(δ(u ++ v, u ++ a :: v)).toNat = r(u, a) + ℓ(a, v)`. -/
theorem toNat_subwordDist_append_insert (u v : List A) (a : A) :
    (subwordDist (u ++ v) (u ++ a :: v)).toNat = rightDistLetter u a + leftDistLetter a v := by
  rw [subwordDist_append_insert, ← coe_rightDistLetter, ← coe_leftDistLetter, ← Nat.cast_add]
  exact ENat.toNat_natCast _

end LemmaUVUAV

section LemmaUseful

/-- Lemma `lem-useful` (1) (`it-convex`): if `u ~_k v` and `u <+ w <+ v`, then
`u ≲_k w ≲_k v`. -/
theorem simonEquiv_convex {k : ℕ} {u v w : List A} (huv : SimonEquiv k u v)
    (huw : u.Sublist w) (hwv : w.Sublist v) :
    SimonSubword k u w ∧ SimonSubword k w v := by
  have huw_eq : SimonEquiv k u w := SimonEquiv.mk fun s hs ↦
    ⟨fun h ↦ h.trans huw, fun h ↦ (huv.sublist_iff hs).mpr (h.trans hwv)⟩
  exact ⟨SimonSubword.mk huw_eq huw, SimonSubword.mk (huw_eq.symm.trans huv) hwv⟩

/-- Helper for Lemma `lem-useful` (2): nested-alphabet factorization implies `u ~_k u ++ v`. -/
private theorem simonEquiv_append_of_factorization :
    ∀ {k : ℕ} (hk : 0 < k) {u v : List A} (f : Fin k → List A),
      (List.ofFn f).flatten = u →
      (∀ i j : Fin k, i ≤ j → ∀ a ∈ f j, a ∈ f i) →
      (∀ a ∈ v, a ∈ f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) →
      SimonEquiv k u (u ++ v)
  | 0, hk, _, _, _, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, u, v, f, hflat, _, hv => by
    have hu : f ⟨0, by omega⟩ = u := by simpa [List.ofFn_succ] using hflat
    rw [simonEquiv_one_iff]
    intro a
    simp only [List.mem_append]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hav ↦ hu ▸ hv a hav⟩
  | k + 2, _, u, v, f, hflat, hnest, hv => by
    let u₁ := f ⟨0, by omega⟩
    let f' : Fin (k + 1) → List A := fun i ↦ f i.succ
    let u' := (List.ofFn f').flatten
    have hu_eq : u = u₁ ++ u' := by
      rw [← hflat, List.ofFn_succ, List.flatten_cons]
      rfl
    have hih : SimonEquiv (k + 1) u' (u' ++ v) := by
      refine simonEquiv_append_of_factorization (k := k + 1) (by omega) f' rfl ?_ ?_
      · intro i j hij a ha
        exact hnest i.succ j.succ (Fin.succ_le_succ_iff.mpr hij) a ha
      · intro a ha
        exact hv a ha
    refine SimonEquiv.mk fun s hs ↦ ?_
    constructor
    · intro hsub
      exact hsub.trans (List.sublist_append_left u v)
    · intro hsub
      by_cases hsu1 : s.Sublist u₁
      · exact hu_eq ▸ hsu1.trans (List.sublist_append_left u₁ u')
      · rw [hu_eq, List.append_assoc] at hsub
        obtain ⟨s₁, c, s₂, rfl, hs₁, hns₁, hcs₂⟩ := sublist_append_split_left hsub hsu1
        have hs1_ne : s₁ ≠ [] := by
          rintro rfl
          have hcmem : c ∈ u' ++ v := hcs₂.subset List.mem_cons_self
          have hc_in_u1 : c ∈ u₁ := by
            rcases List.mem_append.mp hcmem with hcu' | hcv
            · rw [List.mem_flatten] at hcu'
              obtain ⟨l, hl, hcl⟩ := hcu'
              rw [List.mem_ofFn] at hl
              obtain ⟨j, rfl⟩ := hl
              exact hnest ⟨0, by omega⟩ j.succ (Fin.zero_le _) c hcl
            · exact hnest ⟨0, by omega⟩ ⟨k + 1, by omega⟩ (Fin.zero_le _) c (hv c hcv)
          exact hns₁ (by simpa [List.singleton_sublist] using hc_in_u1)
        have hlen_cs2 : (c :: s₂).length ≤ k + 1 := by
          have hpos : 0 < s₁.length := List.length_pos_of_ne_nil hs1_ne
          simp only [List.length_append, List.length_cons] at hs ⊢
          omega
        have hcs2_u' : (c :: s₂).Sublist u' := (hih.sublist_iff hlen_cs2).mpr hcs₂
        rw [hu_eq]
        exact hs₁.append hcs2_u'

/-- Helper for Lemma `lem-useful` (2): if `u` contains all letters of `v` and `v ≠ []`, then `u`
splits as `u = u' ++ a :: w` where `v ⊆ alph(a :: w)` and `a ∈ v` and `a ∉ w`. -/
private theorem exists_shortest_covering_suffix {u v : List A} (hv : v ≠ [])
    (hcov : ∀ a ∈ v, a ∈ u) :
    ∃ u' a w, u = u' ++ a :: w ∧ a ∈ v ∧ a ∉ w ∧ (∀ b ∈ v, b ∈ a :: w) := by
  classical
  have hex : ∃ n : ℕ, n ≤ u.length ∧ ∀ b ∈ v, b ∈ u.drop (u.length - n) :=
    ⟨u.length, le_rfl, by simpa using hcov⟩
  set m := Nat.find hex
  have ⟨hm_le, hm_cov⟩ : m ≤ u.length ∧ ∀ b ∈ v, b ∈ u.drop (u.length - m) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil v hv
    have hmem : b ∈ u.drop (u.length - m) := hm_cov b hb
    rw [hm0] at hmem
    simp at hmem
  set idx := u.length - m
  have hidx : idx < u.length := by omega
  let u' := u.take idx
  let a := u[idx]
  let w := u.drop (idx + 1)
  have hdrop : u.drop idx = a :: w := List.drop_eq_getElem_cons hidx
  have hu_eq : u = u' ++ a :: w := by
    rw [← hdrop]
    exact (List.take_append_drop idx u).symm
  have hcov' : ∀ b ∈ v, b ∈ a :: w := by
    intro b hb
    rw [← hdrop]
    exact hm_cov b hb
  have hnot_cov_w : ¬ ∀ b ∈ v, b ∈ w := by
    intro h
    have hlt : m - 1 < m := by omega
    have hspec : m - 1 ≤ u.length ∧ ∀ b ∈ v, b ∈ u.drop (u.length - (m - 1)) := by
      refine ⟨by omega, ?_⟩
      have heq : u.length - (m - 1) = idx + 1 := by omega
      rwa [heq]
    exact Nat.find_min hex hlt hspec
  push Not at hnot_cov_w
  obtain ⟨b, hbv, hbnw⟩ := hnot_cov_w
  have hba : b = a := by
    rcases List.mem_cons.mp (hcov' b hbv) with rfl | hbw
    · rfl
    · exact absurd hbw hbnw
  subst hba
  exact ⟨u', a, w, hu_eq, hbv, hbnw, hcov'⟩

/-- Lemma `lem-useful` (2) (`it-carac-richn`, Simon 1975 Lemma 3):
when `k > 0`, `u ~_k u ++ v` iff there exists a factorization `u = u₁ ⋯ uₖ` with
`alph(u₁) ⊇ alph(u₂) ⊇ ⋯ ⊇ alph(uₖ) ⊇ alph(v)`. -/
theorem simonEquiv_append_iff_factorization {k : ℕ} (hk : 0 < k) {u v : List A} :
    SimonEquiv k u (u ++ v) ↔
      ∃ f : Fin k → List A,
        (List.ofFn f).flatten = u ∧
        (∀ i j : Fin k, i ≤ j → ∀ a ∈ f j, a ∈ f i) ∧
        (∀ a ∈ v, a ∈ f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) := by
  constructor
  · intro heq
    induction k generalizing u v with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨fun _ ↦ u, by simp, fun _ _ _ _ h ↦ h, ?_⟩
        intro a ha
        have h1 := simonEquiv_one_iff.mp heq a
        exact h1.mpr (List.mem_append_right u ha)
      | succ k =>
        by_cases hv : v = []
        · subst hv
          refine ⟨fun i ↦ if i.1 = 0 then u else [], ?_, ?_, by simp⟩
          · rw [List.ofFn_succ]
            simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, List.flatten_cons]
            have hnil : (List.ofFn fun _ : Fin (k + 1) ↦ ([] : List A)).flatten = [] := by
              simp
            rw [hnil, List.append_nil]
          · intro i j hij a ha
            by_cases hj : j.1 = 0
            · have hi : i.1 = 0 := by omega
              simpa [hi, hj] using ha
            · simp [hj] at ha
        · have hcov : ∀ a ∈ v, a ∈ u := by
            intro a ha
            have h1 := simonEquiv_one_iff.mp (heq.mono (by omega : 1 ≤ k + 2)) a
            exact h1.mpr (List.mem_append_right u ha)
          obtain ⟨u', a, w, hu_eq, hav, hanw, hcov_aw⟩ :=
            exists_shortest_covering_suffix hv hcov
          have hu'_eq : SimonEquiv (k + 1) u' (u' ++ (a :: w)) := by
            refine SimonEquiv.mk fun s hs ↦ ?_
            constructor
            · intro hsub
              exact hsub.trans (List.sublist_append_left u' (a :: w))
            · intro hsub
              have hsa : (s ++ [a]).Sublist (u ++ v) := by
                rw [hu_eq]
                exact hsub.append (List.singleton_sublist.mpr hav)
              have hlen : (s ++ [a]).length ≤ k + 2 := by simp; omega
              have hsa_u : (s ++ [a]).Sublist (u' ++ a :: w) :=
                hu_eq ▸ (heq.sublist_iff hlen).mpr hsa
              have hsa_u'a : (s ++ [a]).Sublist ((u' ++ [a]) ++ w) := by
                simpa [List.append_assoc] using hsa_u
              have hsa_u'a' : (s ++ [a]).Sublist (u' ++ [a]) :=
                sublist_append_left_of_not_mem hsa_u'a hanw
              obtain ⟨t₁, t₂, ht_eq, ht₁, ht₂⟩ := sublist_append_iff.mp hsa_u'a'
              cases ht₂ with
              | cons _ hnil =>
                cases hnil
                rw [List.append_nil] at ht_eq
                have : s.Sublist (s ++ [a]) := List.sublist_append_left s [a]
                exact this.trans (ht_eq ▸ ht₁)
              | cons_cons _ hnil =>
                cases hnil
                have : t₁ = s := List.append_inj_left' ht_eq rfl
                exact this ▸ ht₁
          obtain ⟨f', hflat', hnest', hcov'⟩ := ih (by omega) hu'_eq
          let f : Fin (k + 2) → List A := Fin.snoc f' (a :: w)
          refine ⟨f, ?_, ?_, ?_⟩
          · rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
            simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
            rw [hflat', hu_eq]
          · intro i j hij b hb
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij hb
            · intro hij hb
              simp only [f, Fin.snoc_last] at hb
              refine Fin.lastCases ?_ (fun i' ↦ ?_) i hij
              · intro _; simp only [f, Fin.snoc_last]; exact hb
              · intro _
                simp only [f, Fin.snoc_castSucc]
                have hi' := i'.isLt
                have hle_k : i' ≤ ⟨k + 1 - 1, by omega⟩ :=
                  Fin.le_iff_val_le_val.mpr (by dsimp; omega)
                exact hnest' i' ⟨k + 1 - 1, by omega⟩ hle_k b (hcov' b hb)
            · intro hij hb
              simp only [f, Fin.snoc_castSucc] at hb
              refine Fin.lastCases ?_ (fun i' ↦ ?_) i hij
              · intro hbad
                have : k + 1 ≤ j'.1 := hbad
                omega
              · intro hij'
                simp only [f, Fin.snoc_castSucc]
                exact hnest' i' j' (Fin.castSucc_le_castSucc_iff.mp hij') b hb
          · intro b hb
            have hlast : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
              ext; simp
            rw [hlast]
            simp only [f, Fin.snoc_last]
            exact hcov_aw b hb
  · rintro ⟨f, hflat, hnest, hv⟩
    exact simonEquiv_append_of_factorization hk f hflat hnest hv

/-- Lemma `lem-useful` (3) (`it-diff-let`, Simon 1975 Lemma 5):
if `u ++ a :: v ~_k u ++ b :: v'` and `a ≠ b`, then
`u ++ b :: a :: v ~_k u ++ b :: v'` or `u ++ a :: b :: v' ~_k u ++ a :: v`. -/
theorem simonEquiv_diff_letter {k : ℕ} {u v v' : List A} {a b : A}
    (heq : SimonEquiv k (u ++ a :: v) (u ++ b :: v')) (hab : a ≠ b) :
    SimonEquiv k (u ++ b :: a :: v) (u ++ b :: v') ∨
      SimonEquiv k (u ++ a :: b :: v') (u ++ a :: v) := by
  by_contra hneither
  push Not at hneither
  obtain ⟨h1, h2⟩ := hneither
  have h1' : ¬ SimonEquiv k (u ++ b :: a :: v) (u ++ a :: v) :=
    fun h ↦ h1 (h.trans heq)
  have h2' : ¬ SimonEquiv k (u ++ a :: b :: v') (u ++ b :: v') :=
    fun h ↦ h2 (h.trans heq.symm)
  simp only [simonEquiv_iff, not_forall] at h1' h2'
  obtain ⟨s, hslen, hsiff⟩ := h1'
  obtain ⟨t, htlen, htiff⟩ := h2'
  have hs_in : s.Sublist (u ++ b :: a :: v) := by
    by_contra hnot
    exact hsiff ⟨fun h ↦ absurd h hnot, fun h ↦ absurd
      (h.trans ((List.Sublist.refl u).append (List.sublist_cons_self b (a :: v)))) hnot⟩
  have hs_out : ¬ s.Sublist (u ++ a :: v) := fun h ↦ hsiff ⟨fun _ ↦ h, fun _ ↦ hs_in⟩
  have ht_in : t.Sublist (u ++ a :: b :: v') := by
    by_contra hnot
    exact htiff ⟨fun h ↦ absurd h hnot, fun h ↦ absurd
      (h.trans ((List.Sublist.refl u).append (List.sublist_cons_self a (b :: v')))) hnot⟩
  have ht_out : ¬ t.Sublist (u ++ b :: v') := fun h ↦ htiff ⟨fun _ ↦ h, fun _ ↦ ht_in⟩
  have hs_nu : ¬ s.Sublist u := fun h ↦ hs_out (h.trans (List.sublist_append_left u _))
  obtain ⟨s₁, c, s₂, rfl, hs₁, hns₁, hcs₂⟩ := sublist_append_split_left hs_in hs_nu
  have hcb : c = b := by
    cases hcs₂ with
    | cons _ h' => exact absurd (hs₁.append h') hs_out
    | cons_cons _ _ => rfl
  subst c
  have hs₂_av : s₂.Sublist (a :: v) := by
    cases hcs₂ with
    | cons _ h' => exact absurd (hs₁.append h') hs_out
    | cons_cons _ h' => exact h'
  have hs₂_nv' : ¬ s₂.Sublist v' := by
    intro h
    have hs_ubv' : (s₁ ++ b :: s₂).Sublist (u ++ b :: v') := hs₁.append (h.cons_cons b)
    exact hs_out ((heq.sublist_iff hslen).mpr hs_ubv')
  have ht_nu : ¬ t.Sublist u := fun h ↦ ht_out (h.trans (List.sublist_append_left u _))
  obtain ⟨t₁, d, t₂, rfl, ht₁, hnt₁, hdt₂⟩ := sublist_append_split_left ht_in ht_nu
  have hda : d = a := by
    cases hdt₂ with
    | cons _ h' => exact absurd (ht₁.append h') ht_out
    | cons_cons _ _ => rfl
  subst d
  have ht₂_bv' : t₂.Sublist (b :: v') := by
    cases hdt₂ with
    | cons _ h' => exact absurd (ht₁.append h') ht_out
    | cons_cons _ h' => exact h'
  have ht₂_nv : ¬ t₂.Sublist v := by
    intro h
    have ht_uav : (t₁ ++ a :: t₂).Sublist (u ++ a :: v) := ht₁.append (h.cons_cons a)
    exact ht_out ((heq.sublist_iff htlen).mp ht_uav)
  have hnt₁_ub : ¬ (t₁ ++ [a]).Sublist (u ++ [b]) := fun h ↦
    hnt₁ (sublist_append_left_of_not_mem h (by simp [hab]))
  have hcross1 : k < t₁.length + 1 + s₂.length := by
    by_contra hle
    push Not at hle
    cases hs₂_av with
    | cons _ hs₂_v =>
      have hlen_x : (t₁ ++ a :: s₂).length ≤ k := by simp; omega
      have hx_in : (t₁ ++ a :: s₂).Sublist (u ++ a :: v) := ht₁.append (hs₂_v.cons_cons a)
      have hx_out : ¬ (t₁ ++ a :: s₂).Sublist (u ++ b :: v') := by
        intro hx
        have hx' : (t₁ ++ a :: s₂).Sublist ((u ++ [b]) ++ v') := by
          simpa [List.append_assoc] using hx
        have has2 : (a :: s₂).Sublist v' := suffix_sublist_of_not_prefix_sublist hx' hnt₁_ub
        exact hs₂_nv' ((List.sublist_cons_self a s₂).trans has2)
      exact hx_out ((heq.sublist_iff hlen_x).mp hx_in)
    | cons_cons _ hs₂'_v =>
      rename_i s₂'
      have hlen_x : (t₁ ++ a :: s₂').length ≤ k := by simp at hle ⊢; omega
      have hx_in : (t₁ ++ a :: s₂').Sublist (u ++ a :: v) := ht₁.append (hs₂'_v.cons_cons a)
      have hx_out : ¬ (t₁ ++ a :: s₂').Sublist (u ++ b :: v') := by
        intro hx
        have hx' : (t₁ ++ a :: s₂').Sublist ((u ++ [b]) ++ v') := by
          simpa [List.append_assoc] using hx
        have has2 : (a :: s₂').Sublist v' := suffix_sublist_of_not_prefix_sublist hx' hnt₁_ub
        exact hs₂_nv' has2
      exact hx_out ((heq.sublist_iff hlen_x).mp hx_in)
  have hns₁_ua : ¬ (s₁ ++ [b]).Sublist (u ++ [a]) := fun h ↦
    hns₁ (sublist_append_left_of_not_mem h (by simp [hab.symm]))
  have hcross2 : k < s₁.length + 1 + t₂.length := by
    by_contra hle
    push Not at hle
    cases ht₂_bv' with
    | cons _ ht₂_v' =>
      have hlen_y : (s₁ ++ b :: t₂).length ≤ k := by simp; omega
      have hy_in : (s₁ ++ b :: t₂).Sublist (u ++ b :: v') := hs₁.append (ht₂_v'.cons_cons b)
      have hy_out : ¬ (s₁ ++ b :: t₂).Sublist (u ++ a :: v) := by
        intro hy
        have hy' : (s₁ ++ b :: t₂).Sublist ((u ++ [a]) ++ v) := by
          simpa [List.append_assoc] using hy
        have hbt2 : (b :: t₂).Sublist v := suffix_sublist_of_not_prefix_sublist hy' hns₁_ua
        exact ht₂_nv ((List.sublist_cons_self b t₂).trans hbt2)
      exact hy_out ((heq.sublist_iff hlen_y).mpr hy_in)
    | cons_cons _ ht₂'_v' =>
      rename_i t₂'
      have hlen_y : (s₁ ++ b :: t₂').length ≤ k := by simp at hle ⊢; omega
      have hy_in : (s₁ ++ b :: t₂').Sublist (u ++ b :: v') := hs₁.append (ht₂'_v'.cons_cons b)
      have hy_out : ¬ (s₁ ++ b :: t₂').Sublist (u ++ a :: v) := by
        intro hy
        have hy' : (s₁ ++ b :: t₂').Sublist ((u ++ [a]) ++ v) := by
          simpa [List.append_assoc] using hy
        have hbt2 : (b :: t₂').Sublist v := suffix_sublist_of_not_prefix_sublist hy' hns₁_ua
        exact ht₂_nv hbt2
      exact hy_out ((heq.sublist_iff hlen_y).mpr hy_in)
  simp only [List.length_append, List.length_cons] at hslen htlen
  omega

/-- Helper for Lemma `lem-useful` (4): common prefix upper bound by induction on suffix length. -/
private theorem simonEquiv_exists_upperbound_aux :
    ∀ (n : ℕ) (k : ℕ) (p u v : List A), u.length + v.length = n →
      SimonEquiv k (p ++ u) (p ++ v) →
      ∃ w, SimonSubword k (p ++ u) (p ++ w) ∧ SimonSubword k (p ++ v) (p ++ w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k p u v hlen heq
    match u, v with
    | [], v =>
      exact ⟨v, SimonSubword.mk heq ((List.Sublist.refl p).append (List.nil_sublist v)),
        SimonSubword.mk (SimonEquiv.refl k _) (List.Sublist.refl _)⟩
    | u, [] =>
      exact ⟨u, SimonSubword.mk (SimonEquiv.refl k _) (List.Sublist.refl _),
        SimonSubword.mk heq.symm ((List.Sublist.refl p).append (List.nil_sublist u))⟩
    | a :: u', b :: v' =>
      by_cases hab : a = b
      · subst hab
        have h1 : SimonEquiv k ((p ++ [a]) ++ u') ((p ++ [a]) ++ v') := by
          simpa [List.append_assoc] using heq
        obtain ⟨w', hw1, hw2⟩ := ih (u'.length + v'.length) (by simp at hlen; omega)
          k (p ++ [a]) u' v' rfl h1
        exact ⟨a :: w', by simpa [List.append_assoc] using hw1,
          by simpa [List.append_assoc] using hw2⟩
      · rcases simonEquiv_diff_letter heq hab with hleft | hright
        · have h1 : SimonEquiv k ((p ++ [b]) ++ (a :: u')) ((p ++ [b]) ++ v') := by
            simpa [List.append_assoc] using hleft
          obtain ⟨w', hw1, hw2⟩ := ih ((a :: u').length + v'.length) (by simp at hlen ⊢; omega)
            k (p ++ [b]) (a :: u') v' rfl h1
          have hw1' : SimonSubword k (p ++ b :: a :: u') (p ++ b :: w') := by
            simpa [List.append_assoc] using hw1
          have hw2' : SimonSubword k (p ++ b :: v') (p ++ b :: w') := by
            simpa [List.append_assoc] using hw2
          refine ⟨b :: w', SimonSubword.mk (heq.trans hw2'.equiv) ?_, hw2'⟩
          exact ((List.Sublist.refl p).append (List.sublist_cons_self b (a :: u'))).trans
            hw1'.sublist
        · have h1 : SimonEquiv k ((p ++ [a]) ++ u') ((p ++ [a]) ++ (b :: v')) := by
            simpa [List.append_assoc] using hright.symm
          obtain ⟨w', hw1, hw2⟩ := ih (u'.length + (b :: v').length) (by simp at hlen ⊢; omega)
            k (p ++ [a]) u' (b :: v') rfl h1
          have hw1' : SimonSubword k (p ++ a :: u') (p ++ a :: w') := by
            simpa [List.append_assoc] using hw1
          have hw2' : SimonSubword k (p ++ a :: b :: v') (p ++ a :: w') := by
            simpa [List.append_assoc] using hw2
          refine ⟨a :: w', hw1', SimonSubword.mk (heq.symm.trans hw1'.equiv) ?_⟩
          exact ((List.Sublist.refl p).append (List.sublist_cons_self a (b :: v'))).trans
            hw2'.sublist

/-- Lemma `lem-useful` (4) (`it-upperbound`, Simon 1975 Lemma 6):
if `u ~_k v`, there exists `w` such that `u ≲_k w` and `v ≲_k w`. -/
theorem simonEquiv_exists_upperbound {k : ℕ} {u v : List A} (heq : SimonEquiv k u v) :
    ∃ w, SimonSubword k u w ∧ SimonSubword k v w := by
  obtain ⟨w, h1, h2⟩ := simonEquiv_exists_upperbound_aux (u.length + v.length) k [] u v rfl
    (by simpa using heq)
  exact ⟨w, by simpa using h1, by simpa using h2⟩

/-- One-sided strong letter-insertion lemma: if `p ++ a :: u' ~_k p ++ b :: v'` (`a ≠ b`) and
`p ++ b :: v'` is `k`-reduced, then `p ++ a :: b :: v' ~_k p ++ b :: v'`. -/
private theorem simonEquiv_insert_left_of_isReduced {k : ℕ} {p u' v' : List A} {a b : A}
    (heq : SimonEquiv k (p ++ a :: u') (p ++ b :: v')) (hab : a ≠ b)
    (hred : IsReduced k (p ++ b :: v')) :
    SimonEquiv k (p ++ a :: b :: v') (p ++ b :: v') := by
  by_contra hnot
  simp only [simonEquiv_iff, not_forall] at hnot
  obtain ⟨t, htlen, htiff⟩ := hnot
  have ht_in : t.Sublist (p ++ a :: b :: v') := by
    by_contra h
    exact htiff ⟨fun h' ↦ absurd h' h, fun h' ↦ absurd
      (h'.trans ((List.Sublist.refl p).append (List.sublist_cons_self a (b :: v')))) h⟩
  have ht_out : ¬ t.Sublist (p ++ b :: v') := fun h ↦ htiff ⟨fun _ ↦ h, fun _ ↦ ht_in⟩
  have ht_np : ¬ t.Sublist p := fun h ↦ ht_out (h.trans (List.sublist_append_left p _))
  obtain ⟨t₁, d, t₂, rfl, ht₁, hnt₁, hdt₂⟩ := sublist_append_split_left ht_in ht_np
  have hda : d = a := by
    cases hdt₂ with
    | cons _ h' => exact absurd (ht₁.append h') ht_out
    | cons_cons _ _ => rfl
  subst d
  have ht₂_bv' : t₂.Sublist (b :: v') := by
    cases hdt₂ with
    | cons _ h' => exact absurd (ht₁.append h') ht_out
    | cons_cons _ h' => exact h'
  have ht₂_nu' : ¬ t₂.Sublist u' := by
    intro h
    have ht_pau' : (t₁ ++ a :: t₂).Sublist (p ++ a :: u') := ht₁.append (h.cons_cons a)
    exact ht_out ((heq.sublist_iff htlen).mp ht_pau')
  have hnot_del : ¬ SimonEquiv k (p ++ b :: v') (p ++ v') := by
    refine hred.not_simonEquiv ((List.Sublist.refl p).append (List.sublist_cons_self b v')) ?_
    intro h
    have := congrArg List.length h
    simp at this
  simp only [simonEquiv_iff, not_forall] at hnot_del
  obtain ⟨s, hslen, hsiff⟩ := hnot_del
  have hs_in : s.Sublist (p ++ b :: v') := by
    by_contra h
    exact hsiff ⟨fun h' ↦ absurd h' h, fun h' ↦ absurd
      (h'.trans ((List.Sublist.refl p).append (List.sublist_cons_self b v'))) h⟩
  have hs_out : ¬ s.Sublist (p ++ v') := fun h ↦ hsiff ⟨fun _ ↦ h, fun _ ↦ hs_in⟩
  have hs_np : ¬ s.Sublist p := fun h ↦ hs_out (h.trans (List.sublist_append_left p _))
  obtain ⟨s₁, c, s₂, rfl, hs₁, hns₁, hcs₂⟩ := sublist_append_split_left hs_in hs_np
  have hcb : c = b := by
    cases hcs₂ with
    | cons _ h' => exact absurd (hs₁.append h') hs_out
    | cons_cons _ _ => rfl
  subst c
  have hs₂_v' : s₂.Sublist v' := by
    cases hcs₂ with
    | cons _ h' => exact absurd (hs₁.append h') hs_out
    | cons_cons _ h' => exact h'
  have hbs₂_nv' : ¬ (b :: s₂).Sublist v' := fun h ↦ hs_out (hs₁.append h)
  have hns₁_pa : ¬ (s₁ ++ [b]).Sublist (p ++ [a]) := fun h ↦
    hns₁ (sublist_append_left_of_not_mem h (by simp [hab.symm]))
  have hbs₂_u' : (b :: s₂).Sublist u' := by
    have hs_pau' : (s₁ ++ b :: s₂).Sublist (p ++ a :: u') := (heq.sublist_iff hslen).mpr hs_in
    have hs_pau'' : (s₁ ++ b :: s₂).Sublist ((p ++ [a]) ++ u') := by
      simpa [List.append_assoc] using hs_pau'
    exact suffix_sublist_of_not_prefix_sublist hs_pau'' hns₁_pa
  have hcross : k < s₁.length + 1 + t₂.length := by
    by_contra hle
    push Not at hle
    cases ht₂_bv' with
    | cons _ ht₂_v' =>
      have hlen_y : (s₁ ++ b :: t₂).length ≤ k := by simp; omega
      have hy_in : (s₁ ++ b :: t₂).Sublist (p ++ b :: v') := hs₁.append (ht₂_v'.cons_cons b)
      have hy_out : ¬ (s₁ ++ b :: t₂).Sublist (p ++ a :: u') := by
        intro hy
        have hy' : (s₁ ++ b :: t₂).Sublist ((p ++ [a]) ++ u') := by
          simpa [List.append_assoc] using hy
        have hbt2 : (b :: t₂).Sublist u' := suffix_sublist_of_not_prefix_sublist hy' hns₁_pa
        exact ht₂_nu' ((List.sublist_cons_self b t₂).trans hbt2)
      exact hy_out ((heq.sublist_iff hlen_y).mpr hy_in)
    | cons_cons _ ht₂'_v' =>
      rename_i t₂'
      have hlen_y : (s₁ ++ b :: t₂').length ≤ k := by simp at hle ⊢; omega
      have hy_in : (s₁ ++ b :: t₂').Sublist (p ++ b :: v') := hs₁.append (ht₂'_v'.cons_cons b)
      have hy_out : ¬ (s₁ ++ b :: t₂').Sublist (p ++ a :: u') := by
        intro hy
        have hy' : (s₁ ++ b :: t₂').Sublist ((p ++ [a]) ++ u') := by
          simpa [List.append_assoc] using hy
        have hbt2 : (b :: t₂').Sublist u' := suffix_sublist_of_not_prefix_sublist hy' hns₁_pa
        exact ht₂_nu' hbt2
      exact hy_out ((heq.sublist_iff hlen_y).mpr hy_in)
  simp only [List.length_append, List.length_cons] at hslen htlen
  have hlen_z : (t₁ ++ a :: b :: s₂).length ≤ k := by simp; omega
  have hz_in : (t₁ ++ a :: b :: s₂).Sublist (p ++ a :: u') :=
    ht₁.append (hbs₂_u'.cons_cons a)
  have hnt₁_pb : ¬ (t₁ ++ [a]).Sublist (p ++ [b]) := fun h ↦
    hnt₁ (sublist_append_left_of_not_mem h (by simp [hab]))
  have hz_out : ¬ (t₁ ++ a :: b :: s₂).Sublist (p ++ b :: v') := by
    intro hz
    have hz' : (t₁ ++ a :: b :: s₂).Sublist ((p ++ [b]) ++ v') := by
      simpa [List.append_assoc] using hz
    have habs2 : (a :: b :: s₂).Sublist v' := suffix_sublist_of_not_prefix_sublist hz' hnt₁_pb
    exact hbs₂_nv' ((List.sublist_cons_self a (b :: s₂)).trans habs2)
  exact hz_out ((heq.sublist_iff hlen_z).mp hz_in)

/-- Front-move lemma: if `p ++ a :: u' ~_k p ++ b :: v'` (`a ≠ b`) and both words are
`k`-reduced, then moving the first occurrence of `a` in `v'` immediately after `p` preserves `~_k`
and word length. -/
private theorem exists_front_move_of_isReduced {k : ℕ} {p u' v' : List A} {a b : A}
    (heq : SimonEquiv k (p ++ a :: u') (p ++ b :: v')) (hab : a ≠ b)
    (hred_u : IsReduced k (p ++ a :: u')) (hred_v : IsReduced k (p ++ b :: v')) :
    ∃ v₁ : List A, v₁.length = v'.length ∧ SimonEquiv k (p ++ a :: v₁) (p ++ b :: v') := by
  classical
  have hins : SimonEquiv k (p ++ a :: b :: v') (p ++ b :: v') :=
    simonEquiv_insert_left_of_isReduced heq hab hred_v
  have hred_u_lt : rightDistLetter p a + leftDistLetter a u' < k := by
    by_contra hge
    have hsim : SimonEquiv k (p ++ u') (p ++ a :: u') :=
      simonEquiv_append_insert_iff.mpr (by omega)
    refine hred_u.not_simonEquiv ((List.Sublist.refl p).append (List.sublist_cons_self a u')) ?_
      hsim.symm
    intro h; have := congrArg List.length h; simp at this
  obtain ⟨s₁, hs₁, hns₁, hlen₁⟩ := exists_rightDistLetter_distinguisher p a
  obtain ⟨t₂, ht₂, hnt₂, hlen₂⟩ := exists_leftDistLetter_distinguisher a u'
  have hns₁_pb : ¬ (s₁ ++ [a]).Sublist (p ++ [b]) := fun h ↦
    hns₁ (sublist_append_left_of_not_mem h (by simp [hab]))
  have ha_mem : a ∈ v' := by
    have hlen_s1a : (s₁ ++ [a]).length ≤ k := by simp; omega
    have hs1a_in : (s₁ ++ [a]).Sublist (p ++ a :: u') :=
      hs₁.append (List.singleton_sublist.mpr List.mem_cons_self)
    have hs1a_v : (s₁ ++ [a]).Sublist ((p ++ [b]) ++ v') := by
      simpa [List.append_assoc] using (heq.sublist_iff hlen_s1a).mp hs1a_in
    have ha_sub : ([a]).Sublist v' := suffix_sublist_of_not_prefix_sublist hs1a_v hns₁_pb
    exact List.singleton_sublist.mp ha_sub
  have hex_pos : ∃ i : ℕ, ∃ hi : i < v'.length, v'[i] = a := by
    obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem ha_mem
    exact ⟨i, hi, heqi⟩
  let idx := Nat.find hex_pos
  have ⟨hidx_lt, hidx_eq⟩ := Nat.find_spec hex_pos
  let x := v'.take idx
  let y := v'.drop (idx + 1)
  have hv'_eq : v' = x ++ a :: y := by
    have h1 := (List.take_append_drop idx v').symm
    have h2 : v'.drop idx = a :: y := by rw [List.drop_eq_getElem_cons hidx_lt, hidx_eq]
    rw [h1, h2]
  have ha_nx : a ∉ x := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
    have hj_lt : j < idx := by
      have : x.length ≤ idx := List.length_take_le _ _
      omega
    have hj_v : j < v'.length := lt_trans hj_lt hidx_lt
    have hvj : v'[j] = a := by simpa [x, List.getElem_take] using hjeq
    exact Nat.find_min hex_pos hj_lt ⟨hj_v, hvj⟩
  have hns₁_pbx : ¬ (s₁ ++ [a]).Sublist (p ++ b :: x) := by
    intro h
    have hna : a ∉ b :: x := by simp [hab, ha_nx]
    exact hns₁ (sublist_append_left_of_not_mem h hna)
  have ht₂_y : t₂.Sublist y := by
    have hlen_w0 : (s₁ ++ a :: t₂).length ≤ k := by simp; omega
    have hw0_u : (s₁ ++ a :: t₂).Sublist (p ++ a :: u') := hs₁.append (ht₂.cons_cons a)
    have hw0_v : (s₁ ++ a :: t₂).Sublist ((p ++ b :: x) ++ a :: y) := by
      simpa [hv'_eq, List.append_assoc] using (heq.sublist_iff hlen_w0).mp hw0_u
    have hat2_ay : (a :: t₂).Sublist (a :: y) :=
      suffix_sublist_of_not_prefix_sublist hw0_v hns₁_pbx
    cases hat2_ay with
    | cons _ h' => exact (List.sublist_cons_self a t₂).trans h'
    | cons_cons _ h' => exact h'
  have hA : k ≤ rightDistLetter p a + 1 + leftDistLetter a y := by
    obtain ⟨q₂, hq₂, hnq₂, hq₂len⟩ := exists_leftDistLetter_distinguisher a y
    have hlen_ins := simonEquiv_append_insert_iff.mp hins.symm
    have hle_ly : leftDistLetter a (b :: v') ≤ 1 + leftDistLetter a y := by
      have hna : a ∉ b :: x := by simp [hab, ha_nx]
      have hsub_dist : (a :: a :: q₂).Sublist (a :: b :: x ++ a :: y) :=
        (((List.nil_sublist (b :: x)).append (hq₂.cons_cons a)).cons_cons a)
      have hnsub_dist : ¬ (a :: a :: q₂).Sublist (b :: x ++ a :: y) := by
        intro h
        obtain ⟨r₁, r₂, hreq, hr₁, hr₂⟩ := sublist_append_iff.mp h
        cases r₁ with
        | nil =>
          simp only [List.nil_append] at hreq
          rw [hreq] at hr₂
          cases hr₂ with
          | cons _ h' => exact hnq₂ ((List.sublist_cons_self a (a :: q₂)).trans h')
          | cons_cons _ h' => exact hnq₂ h'
        | cons e r₁' =>
          have hmem : e ∈ b :: x := hr₁.subset List.mem_cons_self
          have hea : e = a := by
            have := congrArg List.head? hreq
            simpa using this
          exact hna (hea ▸ hmem)
      have hdist : IsDistinguisher (a :: a :: q₂) (a :: b :: v') (b :: v') :=
        IsDistinguisher.of_left
          (by simpa [hv'_eq, List.append_assoc] using hsub_dist)
          (by simpa [hv'_eq, List.append_assoc] using hnsub_dist)
      have hlt_nat := leftDistLetter_lt_length_of_distinguisher hdist
      simp only [List.length_cons, hq₂len] at hlt_nat
      omega
    omega
  have hlu'_le_ly : leftDistLetter a u' ≤ leftDistLetter a y := by omega
  have hC : ∀ c ∈ b :: x, k ≤ rightDistLetter p c + 1 + leftDistLetter a y := by
    intro c hc
    have hca : c ≠ a := by
      rcases List.mem_cons.mp hc with rfl | hcx
      · exact hab.symm
      · exact fun h ↦ ha_nx (h ▸ hcx)
    obtain ⟨q₁, hq₁, hnq₁, hq₁len⟩ := exists_rightDistLetter_distinguisher p c
    have hnq₁_pa : ¬ (q₁ ++ [c]).Sublist (p ++ [a]) := fun h ↦
      hnq₁ (sublist_append_left_of_not_mem h (by simp [hca]))
    have hwc_v : (q₁ ++ c :: a :: t₂).Sublist (p ++ b :: v') := by
      rw [hv'_eq]
      have hcx_sub : [c].Sublist (b :: x) := List.singleton_sublist.mpr hc
      have h1 : (q₁ ++ [c]).Sublist (p ++ b :: x) := hq₁.append hcx_sub
      have h2 : (a :: t₂).Sublist (a :: y) := ht₂_y.cons_cons a
      simpa [List.append_assoc] using h1.append h2
    have hwc_nu : ¬ (q₁ ++ c :: a :: t₂).Sublist (p ++ a :: u') := by
      intro hw
      have hw' : (q₁ ++ c :: a :: t₂).Sublist ((p ++ [a]) ++ u') := by
        simpa [List.append_assoc] using hw
      have hcat2 : (c :: a :: t₂).Sublist u' := suffix_sublist_of_not_prefix_sublist hw' hnq₁_pa
      exact hnt₂ ((List.sublist_cons_self c (a :: t₂)).trans hcat2)
    have hgt : k < (q₁ ++ c :: a :: t₂).length := by
      by_contra hle
      push Not at hle
      exact hwc_nu ((heq.sublist_iff hle).mpr hwc_v)
    simp only [List.length_append, List.length_cons, hq₁len, hlen₂] at hgt
    omega
  have hdel_a : SimonEquiv k ((p ++ a :: b :: x) ++ y) ((p ++ a :: b :: x) ++ a :: y) := by
    rw [simonEquiv_append_insert_iff]
    obtain ⟨t, ht, hnt, htlen⟩ := exists_rightDistLetter_distinguisher (p ++ a :: b :: x) a
    have htnp : ¬ t.Sublist p := by
      intro htp
      have h1 : (t ++ [a]).Sublist (p ++ [a]) := htp.append (List.Sublist.refl [a])
      have h2 : (p ++ [a]).Sublist (p ++ a :: b :: x) :=
        (List.Sublist.refl p).append ((List.nil_sublist (b :: x)).cons_cons a)
      exact hnt (h1.trans h2)
    obtain ⟨q, c, r, rfl, hq, hnq, hcr⟩ := sublist_append_split_left ht htnp
    have hcmem : c ∈ a :: b :: x := hcr.subset List.mem_cons_self
    have hdist_c : IsDistinguisher (q ++ [c]) p (p ++ [c]) :=
      IsDistinguisher.of_right hnq (hq.append (List.Sublist.refl [c]))
    have hrc_lt := rightDistLetter_lt_length_of_distinguisher hdist_c
    have hrc_le : rightDistLetter p c ≤ q.length := by
      simp only [List.length_append, List.length_singleton] at hrc_lt
      omega
    have ht_ge : rightDistLetter p c + 1 ≤ rightDistLetter (p ++ a :: b :: x) a := by
      simp only [List.length_append, List.length_cons] at htlen
      omega
    rcases List.mem_cons.mp hcmem with rfl | hcbx
    · omega
    · have := hC c hcbx
      omega
  refine ⟨b :: x ++ y, ?_, ?_⟩
  · simp [hv'_eq]
    omega
  · have : SimonEquiv k (p ++ a :: (b :: x ++ y)) (p ++ a :: b :: v') := by
      simpa [hv'_eq, List.append_assoc] using hdel_a
    exact this.trans hins

/-- Helper for `isReduced_length_eq_of_simonEquiv`: induction on remaining suffix length. -/
private theorem isReduced_length_eq_min_aux :
    ∀ (n : ℕ) (k : ℕ) (p u' v' : List A), u'.length = n →
      SimonEquiv k (p ++ u') (p ++ v') →
      IsReduced k (p ++ u') →
      (∀ w, SimonEquiv k (p ++ u') w → (p ++ v').length ≤ w.length) →
      (p ++ u').length = (p ++ v').length := by
  intro n
  induction n with
  | zero =>
    intro k p u' v' hu' heq _ hmin
    have hu_nil : u' = [] := List.eq_nil_of_length_eq_zero hu'
    subst hu_nil
    have hle := hmin (p ++ []) (SimonEquiv.refl k _)
    simp only [List.append_nil, List.length_append] at hle ⊢
    omega
  | succ n ih =>
    intro k p u' v' hu' heq hred_u hmin
    match u' with
    | [] => simp at hu'
    | a :: u'' =>
      match v' with
      | [] =>
        exfalso
        refine hred_u.not_simonEquiv ((List.Sublist.refl p).append (List.nil_sublist _)) ?_ heq
        intro h; have := congrArg List.length h; simp at this
      | b :: v'' =>
        by_cases hab : a = b
        · subst hab
          have heq' : SimonEquiv k ((p ++ [a]) ++ u'') ((p ++ [a]) ++ v'') := by
            simpa [List.append_assoc] using heq
          have hred' : IsReduced k ((p ++ [a]) ++ u'') := by
            simpa [List.append_assoc] using hred_u
          have hmin' : ∀ w, SimonEquiv k ((p ++ [a]) ++ u'') w →
              ((p ++ [a]) ++ v'').length ≤ w.length := by
            intro w hw
            have := hmin w (by simpa [List.append_assoc] using hw)
            simpa [List.append_assoc] using this
          have hres := ih k (p ++ [a]) u'' v'' (by simpa using hu') heq' hred' hmin'
          simpa [List.append_assoc] using hres
        · have hred_v : IsReduced k (p ++ b :: v'') := IsReduced.mk fun w hsub hne hw ↦ by
            have hle := hmin w (heq.trans hw)
            have hlt : w.length < (p ++ b :: v'').length := by
              rcases lt_or_eq_of_le hsub.length_le with hlt | heql
              · exact hlt
              · exact absurd (hsub.eq_of_length heql) hne
            omega
          obtain ⟨v₁, hv1_len, hv1_eq⟩ := exists_front_move_of_isReduced heq hab hred_u hred_v
          have heq' : SimonEquiv k ((p ++ [a]) ++ u'') ((p ++ [a]) ++ v₁) := by
            simpa [List.append_assoc] using heq.trans hv1_eq.symm
          have hred' : IsReduced k ((p ++ [a]) ++ u'') := by
            simpa [List.append_assoc] using hred_u
          have hmin' : ∀ w, SimonEquiv k ((p ++ [a]) ++ u'') w →
              ((p ++ [a]) ++ v₁).length ≤ w.length := by
            intro w hw
            have := hmin w (by simpa [List.append_assoc] using hw)
            simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
            omega
          have hres := ih k (p ++ [a]) u'' v₁ (by simpa using hu') heq' hred' hmin'
          simp only [List.length_append, List.length_cons, List.length_nil] at hres ⊢
          omega

/-- Simon's Theorem 4 (1972) / Sakarovitch–Simon Theorem 6.2.9: all `k`-reduced words in the same
`~_k`-equivalence class have the same length. -/
theorem isReduced_length_eq_of_simonEquiv {k : ℕ} {u v : List A}
    (heq : SimonEquiv k u v) (hu : IsReduced k u) (hv : IsReduced k v) :
    u.length = v.length := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List A, SimonEquiv k u w ∧ w.length = n :=
    ⟨u.length, u, SimonEquiv.refl k u, rfl⟩
  obtain ⟨w₀, hw₀_eq, hw₀_len⟩ := Nat.find_spec hex
  have hmin : ∀ w, SimonEquiv k u w → w₀.length ≤ w.length := by
    intro w hw
    rw [hw₀_len]
    exact Nat.find_min' hex ⟨w, hw, rfl⟩
  have hu_eq : u.length = w₀.length := by
    simpa using isReduced_length_eq_min_aux u.length k [] u w₀ rfl (by simpa using hw₀_eq)
      (by simpa using hu) (by simpa using hmin)
  have hmin_v : ∀ w, SimonEquiv k v w → w₀.length ≤ w.length :=
    fun w hw ↦ hmin w (heq.trans hw)
  have hv_eq : v.length = w₀.length := by
    simpa using isReduced_length_eq_min_aux v.length k [] v w₀ rfl
      (by simpa using heq.symm.trans hw₀_eq) (by simpa using hv) (by simpa using hmin_v)
  omega

/-- If `u ~_k v` and `|u| < |v|`, then `v` is not `k`-reduced (hence has a 1-letter-shorter
`~_k`-equivalent subword). -/
private theorem exists_pred_subword_of_simonEquiv_lt {k : ℕ} {u v : List A}
    (heq : SimonEquiv k u v) (hlt : u.length < v.length) :
    ∃ v₁ : List A, v₁.length + 1 = v.length ∧ SimonEquiv k u v₁ ∧ v₁.Sublist v := by
  classical
  have hnot_red : ¬ IsReduced k v := by
    intro hv_red
    have hex : ∃ n : ℕ, ∃ w : List A, SimonEquiv k u w ∧ w.length = n :=
      ⟨u.length, u, SimonEquiv.refl k u, rfl⟩
    obtain ⟨w₀, hw₀_eq, hw₀_len⟩ := Nat.find_spec hex
    have hmin : ∀ w, SimonEquiv k u w → w₀.length ≤ w.length := by
      intro w hw
      rw [hw₀_len]
      exact Nat.find_min' hex ⟨w, hw, rfl⟩
    have hw₀_red : IsReduced k w₀ := IsReduced.mk fun w hsub hne hw ↦ by
      have hle := hmin w (hw₀_eq.trans hw)
      have hltw : w.length < w₀.length := by
        rcases lt_or_eq_of_le hsub.length_le with h | h
        · exact h
        · exact absurd (hsub.eq_of_length h) hne
      omega
    have hv_len : v.length = w₀.length :=
      isReduced_length_eq_of_simonEquiv (heq.symm.trans hw₀_eq) hv_red hw₀_red
    have hu_ge : w₀.length ≤ u.length := hmin u (SimonEquiv.refl k u)
    omega
  simp only [isReduced_iff, not_forall, Classical.not_not] at hnot_red
  obtain ⟨w, hw_sub, hw_ne, hw_eq⟩ := hnot_red
  have hw_lt : w.length < v.length := by
    rcases lt_or_eq_of_le hw_sub.length_le with h | h
    · exact h
    · exact absurd (hw_sub.eq_of_length h) hw_ne
  obtain ⟨v₁, hw_v1, hv1_v, hv1_len⟩ := exists_sublist_length_pred hw_sub hw_lt
  have hconv := simonEquiv_convex hw_eq.symm hw_v1 hv1_v
  exact ⟨v₁, hv1_len, heq.trans hconv.2.equiv.symm, hv1_v⟩

/-- Lemma `lem-useful` (5) (`it-shorter`):
if `u ~_k v` and `|u| < |v|`, there exists `v'` with `|v'| = |u|`, `u ~_k v'`, and `v' <+ v`. -/
theorem simonEquiv_exists_shorter_subword {k : ℕ} {u v : List A}
    (heq : SimonEquiv k u v) (hlt : u.length < v.length) :
    ∃ v' : List A, v'.length = u.length ∧ SimonEquiv k u v' ∧ v'.Sublist v := by
  suffices h : ∀ d : ℕ, ∀ v : List A, SimonEquiv k u v → v.length = u.length + d →
      ∃ v' : List A, v'.length = u.length ∧ SimonEquiv k u v' ∧ v'.Sublist v by
    exact h (v.length - u.length) v heq (by omega)
  intro d
  induction d with
  | zero =>
    intro v hv hlen
    exact ⟨v, by omega, hv, List.Sublist.refl v⟩
  | succ d ih =>
    intro v hv hlen
    obtain ⟨v₁, hv1_len, hv1_eq, hv1_sub⟩ := exists_pred_subword_of_simonEquiv_lt hv (by omega)
    obtain ⟨v', hv'_len, hv'_eq, hv'_sub⟩ := ih v₁ hv1_eq (by omega)
    exact ⟨v', hv'_len, hv'_eq, hv'_sub.trans hv1_sub⟩

/-- Lemma `lem-useful` (6) (`it-pumping`, Sakarovitch–Simon Corollary 2.8):
if `u ++ v ~_k u ++ a :: v`, then `u ++ v ~_k u ++ a^m ++ v` for all `m : ℕ`. -/
theorem simonEquiv_pumping {k : ℕ} {u v : List A} {a : A}
    (h : SimonEquiv k (u ++ v) (u ++ a :: v)) (m : ℕ) :
    SimonEquiv k (u ++ v) (u ++ List.replicate m a ++ v) := by
  have hrl : k ≤ rightDistLetter u a + leftDistLetter a v :=
    simonEquiv_append_insert_iff.mp h
  induction m with
  | zero => simpa using SimonEquiv.refl k (u ++ v)
  | succ m ih =>
    refine ih.trans (SimonEquiv.mk fun s hs ↦ ?_)
    constructor
    · intro hsub
      have hrep : (List.replicate m a).Sublist (List.replicate (m + 1) a) :=
        (List.replicate_sublist_replicate a).mpr (Nat.le_succ m)
      exact hsub.trans (((List.Sublist.refl u).append hrep).append (List.Sublist.refl v))
    · intro hsub
      obtain ⟨s₁₂, s₃, rfl, hs₁₂, hs₃⟩ := sublist_append_iff.mp hsub
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := sublist_append_iff.mp hs₁₂
      cases s₂ with
      | nil =>
        simp only [List.append_nil]
        exact (hs₁.trans (List.sublist_append_left u _)).append hs₃
      | cons b s₂' =>
        have hba : b = a := List.eq_of_mem_replicate (hs₂.subset List.mem_cons_self)
        subst hba
        have hall : ∀ c ∈ s₂', c = b := fun c hc ↦
          List.eq_of_mem_replicate (hs₂.subset (List.mem_cons_of_mem b hc))
        have hs2'_len : s₂'.length ≤ m := by
          have := hs₂.length_le
          simp only [List.length_cons, List.length_replicate] at this
          omega
        have hs2'_sub : s₂'.Sublist (List.replicate m b) := by
          rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩, List.replicate_sublist_replicate]
          exact hs2'_len
        simp only [List.length_append, List.length_cons] at hs
        have hor : (s₁ ++ [b]).length ≤ rightDistLetter u b ∨
            (b :: s₃).length ≤ leftDistLetter b v := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rcases hor with hl | hr
        · have hs1b : (s₁ ++ [b]).Sublist u :=
            ((le_rightDistLetter_iff.mp le_rfl).sublist_iff hl).mpr
              (hs₁.append (List.Sublist.refl [b]))
          have : ((s₁ ++ [b]) ++ s₂' ++ s₃).Sublist (u ++ List.replicate m b ++ v) :=
            (hs1b.append hs2'_sub).append hs₃
          simpa [List.append_assoc] using this
        · have hbs3 : (b :: s₃).Sublist v :=
            ((le_leftDistLetter_iff.mp le_rfl).sublist_iff hr).mp (hs₃.cons_cons b)
          have hperm : (s₁ ++ (b :: s₂') ++ s₃) = s₁ ++ s₂' ++ (b :: s₃) := by
            have hrep2 : s₂' = List.replicate s₂'.length b :=
              List.eq_replicate_iff.mpr ⟨rfl, hall⟩
            rw [hrep2]
            simp only [List.append_assoc]
            congr 1
            have hcomm : b :: List.replicate s₂'.length b = List.replicate s₂'.length b ++ [b] := by
              rw [← List.replicate_succ, List.replicate_succ']
            calc
              b :: (List.replicate s₂'.length b ++ s₃)
                  = (b :: List.replicate s₂'.length b) ++ s₃ := rfl
              _ = (List.replicate s₂'.length b ++ [b]) ++ s₃ := by rw [hcomm]
              _ = List.replicate s₂'.length b ++ (b :: s₃) := by simp [List.append_assoc]
          rw [hperm]
          exact (hs₁.append hs2'_sub).append hbs3

/-- Lemma `lem-useful` (7) (`it-sing-inf`):
every equivalence class of `~_k` is either a singleton or infinite. -/
theorem simonEquiv_class_subsingleton_or_infinite (k : ℕ) (u : List A) :
    Set.Subsingleton { v : List A | SimonEquiv k u v } ∨
      Set.Infinite { v : List A | SimonEquiv k u v } := by
  by_cases hsub : Set.Subsingleton { v : List A | SimonEquiv k u v }
  · exact Or.inl hsub
  · right
    simp only [Set.Subsingleton, Set.mem_ofPred_eq, not_forall] at hsub
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := hsub
    obtain ⟨w, hw₁, hw₂⟩ := simonEquiv_exists_upperbound (hv₁.symm.trans hv₂)
    have hex_strict : ∃ x : List A, SimonEquiv k u x ∧ x.Sublist w ∧ x.length < w.length := by
      by_cases h1 : v₁ = w
      · subst h1
        have hlt : v₂.length < v₁.length := by
          rcases lt_or_eq_of_le hw₂.sublist.length_le with h | h
          · exact h
          · exact absurd (hw₂.sublist.eq_of_length h).symm hne
        exact ⟨v₂, hv₂, hw₂.sublist, hlt⟩
      · have hlt : v₁.length < w.length := by
          rcases lt_or_eq_of_le hw₁.sublist.length_le with h | h
          · exact h
          · exact absurd (hw₁.sublist.eq_of_length h) h1
        exact ⟨v₁, hv₁, hw₁.sublist, hlt⟩
    obtain ⟨x, hxu, hxw, hlt⟩ := hex_strict
    obtain ⟨y, hxy, hyw, hylen⟩ := exists_sublist_length_pred hxw hlt
    have hconv := simonEquiv_convex (hxu.symm.trans (hv₁.trans hw₁.equiv)) hxy hyw
    obtain ⟨w₁, a, w₂, hw_eq, hy_eq⟩ := exists_delete_of_sublist_length_pred hyw hylen
    have hstep : SimonEquiv k (w₁ ++ w₂) (w₁ ++ a :: w₂) := by
      rw [← hy_eq, ← hw_eq]
      exact hconv.2.equiv
    have hmem : ∀ m : ℕ, w₁ ++ List.replicate m a ++ w₂ ∈ { v : List A | SimonEquiv k u v } := by
      intro m
      change SimonEquiv k u (w₁ ++ List.replicate m a ++ w₂)
      have huy : SimonEquiv k u (w₁ ++ w₂) := by
        rw [← hy_eq]
        exact hxu.trans hconv.1.equiv
      exact huy.trans (simonEquiv_pumping hstep m)
    refine Set.infinite_of_injective_forall_mem (f := fun m ↦ w₁ ++ List.replicate m a ++ w₂)
      ?_ hmem
    intro m₁ m₂ heq
    have := congrArg List.length heq
    simp only [List.length_append, List.length_replicate] at this
    omega

end LemmaUseful

end Papers.arxiv_2412_16560
