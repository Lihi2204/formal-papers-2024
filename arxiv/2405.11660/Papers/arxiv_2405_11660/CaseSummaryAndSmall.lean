module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lages, Pedro Lopes, "On a
   Conjecture by Hayashi on Finite Connected Quandles", arXiv:2405.11660,
   https://arxiv.org/abs/2405.11660, DOI: https://doi.org/10.26493/1855-3974.3529.4e5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11660.TwoEqualLengths

/-!
# Case Summary Reductions, Small Profile Lengths, and the Example `Q_{9,4}`

Formalization of the Section 3 case-reduction framework, Proposition 3.1 (`c = 3`), Proposition 3.2
(`c = 4`), and the concrete order-9 quandle `Q_{9,4}` (Table 1) from Lages and Lopes
(`arXiv:2405.11660`).

## Main declarations

- `Papers.«arxiv-2405.11660».not_isConnected_of_profile_all_one`,
  `Papers.«arxiv-2405.11660».exists_lt_in_profile_of_length_ge_two`: a finite connected quandle
  with profile length at least `2` cannot have all cycle lengths equal to `1`, and therefore has
  at least one strict increase in its profile.
- `Papers.«arxiv-2405.11660».isHayashi_of_toFinset_card_le_three`,
  `Papers.«arxiv-2405.11660».summary_small_lt_cases`,
  `Papers.«arxiv-2405.11660».summary_remaining_case_count`: profiles with at most two strict
  increases (equivalently at most three distinct cycle lengths) satisfy Hayashi's conjecture,
  leaving `2^(c - 1) - (c - 1) * (c - 2) / 2 - c` cases (`0`, `1`, and `5` for `c = 3, 4, 5`).
- `Papers.«arxiv-2405.11660».isHayashi_of_three_nontrivial_lengths_not_all_nondiv`: when a
  connected quandle has three distinct nontrivial profile lengths `1 < a < b < c'`, any
  divisibility relation among `a`, `b`, `c'` already forces Hayashi's conjecture.
- `Papers.«arxiv-2405.11660».isHayashi_of_profile_length_three`: Hayashi's conjecture for `c = 3`.
- `Papers.«arxiv-2405.11660».isHayashi_of_profile_length_four`: Hayashi's conjecture for `c = 4`.
- `Papers.«arxiv-2405.11660».q94Quandle`, `Papers.«arxiv-2405.11660».q94Quandle_isLatin`,
  `Papers.«arxiv-2405.11660».q94Quandle_isConnected`,
  `Papers.«arxiv-2405.11660».q94Quandle_profile`,
  `Papers.«arxiv-2405.11660».q94Quandle_isHayashi`,
  `Papers.«arxiv-2405.11660».q94CycleDecomp`,
  `Papers.«arxiv-2405.11660».q94_prodSet_two_one`,
  `Papers.«arxiv-2405.11660».q94_prodSet_one_zero`,
  `Papers.«arxiv-2405.11660».q94Table2`,
  `Papers.«arxiv-2405.11660».q94Table2_isCycleQuandleTable`:
  the order-9 quandle `Q_{9,4}` of Table 1 as a plain `def` on `Fin 9`, its profile `[1, 2, 6]`,
  Hayashi witness, cycle sets, explicit `ℛ_{3,2}` / `ℛ_{2,1}` sets, and Table 2 witness.

## Source correspondence

`hayashi-AMC-rev2.tex` (lines 1–738):
- Table 1 (`\label{table:1}`) & Section 3.1 Example: `q94Quandle`, `q94Quandle_isLatin`,
  `q94Quandle_isConnected`, `q94Quandle_profile`, `q94Quandle_isHayashi`.
- Line 334 & Example 2.1 (`\label{table:2}`): `q94CycleDecomp`, `q94_prodSet_two_one`,
  `q94_prodSet_one_zero`, `q94Table2`, `q94Table2_isCycleQuandleTable`.
- Section 3 case analysis & Lemma 3.1 (`\label{lem:summary}`):
  `not_isConnected_of_profile_all_one`, `exists_lt_in_profile_of_length_ge_two`,
  `isHayashi_of_toFinset_card_le_three`, `summary_small_lt_cases`,
  `summary_remaining_case_count`, `isHayashi_of_three_nontrivial_lengths_not_all_nondiv`.
- Proposition 3.1 (`\label{prop:c3}`): `isHayashi_of_profile_length_three`.
- Proposition 3.2 (`\label{prop:c4}`): `isHayashi_of_profile_length_four`.

## Formalization notes

None.
-/

public section

open scoped Quandles Finset

namespace Papers.arxiv_2405_11660

/-! ### Connectedness Obstruction and Strict Increases in Profiles -/

section ConnectedObstruction

private lemma eq_one_of_forall_mem_cycleLengths_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (h1 : ∀ m ∈ σ.cycleLengths, m = 1) : σ = 1 := by
  ext x
  have hcard1 : (σ.permOrbit x).card = 1 :=
    h1 _ (Equiv.Perm.card_permOrbit_mem_cycleLengths σ x)
  simpa using (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd σ x 1).mpr (hcard1 ▸ dvd_rfl)

/-- A finite connected quandle whose profile has length at least `2` cannot have all cycle lengths
equal to `1` (the trivial quandle of order `c ≥ 2` is disconnected). -/
theorem not_isConnected_of_profile_all_one {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : 2 ≤ (Quandle.profile Q hconn).length) :
    ¬ ∀ ℓ ∈ Quandle.profile Q hconn, ℓ = 1 := by
  intro hall
  have htriv : ∀ x : Q, rightTranslation x = 1 := fun x ↦ by
    apply eq_one_of_forall_mem_cycleLengths_eq_one
    intro m hm
    rw [rightTranslation_def, ← Quandle.pointCycleLengths_def,
      Quandle.pointCycleLengths_eq_profile hconn x] at hm
    exact hall m hm
  have hbot : rightMulGroup Q = ⊥ := by
    refine Subgroup.closure_eq_bot_iff.mpr ?_
    rintro σ ⟨x, rfl⟩
    exact Set.mem_singleton_iff.mpr (htriv x)
  have hcard : 2 ≤ Fintype.card Q := by
    rw [← Quandle.sum_profile hconn]
    have hrep : Quandle.profile Q hconn = List.replicate (Quandle.profile Q hconn).length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hsum : (Quandle.profile Q hconn).sum = (Quandle.profile Q hconn).length := by
      conv_lhs => rw [hrep]
      simp
    omega
  have _ : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
  obtain ⟨_, htrans⟩ := (isConnected_iff_transitive_rightMulGroup (Q := Q)).mp hconn
  obtain ⟨g, hg, hgx⟩ := htrans x y
  rw [hbot, Subgroup.mem_bot] at hg
  subst hg
  exact hxy hgx

private lemma getElem_le_getElem_of_pairwise_le {L : List ℕ} (hpair : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    L[i]'(Nat.lt_of_le_of_lt hij hj) ≤ L[j]'hj := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpair i j
      (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt hj)) hj hlt

/-- If a finite connected quandle has profile length at least `2`, then its profile has at least
one strict increase between consecutive entries, and its maximum cycle length exceeds `1`. -/
theorem exists_lt_in_profile_of_length_ge_two {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : 2 ≤ (Quandle.profile Q hconn).length) :
    (∃ i : Fin ((Quandle.profile Q hconn).length - 1),
      (Quandle.profile Q hconn)[i.1]'(by omega) <
        (Quandle.profile Q hconn)[i.1 + 1]'(by omega)) ∧
      1 < (Quandle.profile Q hconn).getLast (Quandle.profile_ne_nil hconn) := by
  set L := Quandle.profile Q hconn
  have hne : L ≠ [] := Quandle.profile_ne_nil hconn
  have hpair : L.Pairwise (· ≤ ·) := Quandle.pairwise_le_profile hconn
  have hhead : L[0]'(by omega) = 1 := by
    simpa [L, List.head_eq_getElem] using Quandle.head_profile_eq_one hconn
  have hex : ∃ i : Fin (L.length - 1), L[i.1]'(by omega) < L[i.1 + 1]'(by omega) := by
    by_contra hno
    push Not at hno
    have hall_idx : ∀ k (hk : k < L.length), L[k]'hk = 1 := by
      intro k hk
      induction k with
      | zero => exact hhead
      | succ n ih =>
        have hle1 : L[n]'(by omega) ≤ L[n + 1]'hk :=
          getElem_le_getElem_of_pairwise_le hpair (Nat.le_succ n) hk
        have hle2 : L[n + 1]'hk ≤ L[n]'(by omega) := hno ⟨n, by omega⟩
        have hn : L[n]'(by omega) = 1 := ih (by omega)
        omega
    refine not_isConnected_of_profile_all_one hconn hlen ?_
    intro ℓ hℓ
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hℓ
    exact hall_idx k hk
  refine ⟨hex, ?_⟩
  obtain ⟨i, hi⟩ := hex
  have h1 : L[0]'(by omega) ≤ L[i.1]'(by omega) :=
    getElem_le_getElem_of_pairwise_le hpair (Nat.zero_le i.1) (by omega)
  have h2 : L[i.1 + 1]'(by omega) ≤ L[L.length - 1]'(by omega) :=
    getElem_le_getElem_of_pairwise_le hpair (by omega) (by omega)
  change 1 < L.getLast hne
  rw [List.getLast_eq_getElem]
  omega

end ConnectedObstruction

/-! ### Small Number of Strict Increases and Three Nontrivial Lengths -/

section CaseSummary

private lemma mem_le_getLast_of_pairwise_le {L : List ℕ} (hne : L ≠ [])
    (hpair : L.Pairwise (· ≤ ·)) {x : ℕ} (hx : x ∈ L) : x ≤ L.getLast hne := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getLast_eq_getElem]
  exact getElem_le_getElem_of_pairwise_le hpair (Nat.le_sub_one_of_lt hk) (by omega)

private lemma lcm_insert_nat (a : ℕ) (s : Finset ℕ) :
    (insert a s).lcm id = Nat.lcm a (s.lcm id) := by
  rw [Finset.lcm_insert]
  rfl

private lemma lcm_singleton_nat (a : ℕ) : ({a} : Finset ℕ).lcm id = a := by
  simp

/-- If the profile of a finite connected quandle `Q` has at most `3` distinct cycle lengths, then
`Q` satisfies Hayashi's conjecture. -/
theorem isHayashi_of_toFinset_card_le_three {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hcard : (Quandle.profile Q hconn).toFinset.card ≤ 3) :
    Quandle.IsHayashi hconn := by
  set L := Quandle.profile Q hconn
  set ℓc := L.getLast (Quandle.profile_ne_nil hconn)
  have h1_mem : (1 : ℕ) ∈ L.toFinset := List.mem_toFinset.mpr (Quandle.one_mem_profile hconn)
  have hlast_mem : ℓc ∈ L.toFinset :=
    List.mem_toFinset.mpr (List.getLast_mem (Quandle.profile_ne_nil hconn))
  have hle_last : ∀ x ∈ L.toFinset, x ≤ ℓc := fun x hx ↦
    mem_le_getLast_of_pairwise_le (Quandle.profile_ne_nil hconn)
      (Quandle.pairwise_le_profile hconn) (List.mem_toFinset.mp hx)
  rw [Quandle.isHayashi_def]
  by_cases h1last : 1 = ℓc
  · intro ℓ hℓ
    have hpos : 0 < ℓ := Quandle.pos_of_mem_profile hℓ
    have hle : ℓ ≤ ℓc := hle_last ℓ (List.mem_toFinset.mpr hℓ)
    exact (show ℓ = 1 by omega) ▸ one_dvd ℓc
  · set R : Finset ℕ := (L.toFinset.erase ℓc).erase 1
    have hR_card : R.card + 2 = L.toFinset.card := by
      have h1 : R.card + 1 = (L.toFinset.erase ℓc).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h1last, h1_mem⟩)
      have h2 : (L.toFinset.erase ℓc).card + 1 = L.toFinset.card :=
        Finset.card_erase_add_one hlast_mem
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : R.card ≤ 1) with hR0 | hR1
    · have hR_empty : R = ∅ := Finset.card_eq_zero.mp hR0
      intro ℓ hℓ
      by_cases hℓ1 : ℓ = 1
      · exact hℓ1 ▸ one_dvd ℓc
      · by_cases hℓc : ℓ = ℓc
        · exact hℓc ▸ dvd_rfl
        · exfalso
          have hmem : ℓ ∈ R :=
            Finset.mem_erase.mpr ⟨hℓ1, Finset.mem_erase.mpr ⟨hℓc, List.mem_toFinset.mpr hℓ⟩⟩
          exact Finset.notMem_empty ℓ (hR_empty ▸ hmem)
    · obtain ⟨a, hRa⟩ := Finset.card_eq_one.mp hR1
      have ha_mem_R : a ∈ R := hRa ▸ Finset.mem_singleton_self a
      have ha_ne_c : a ≠ ℓc := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem_R).2).1
      have ha_mem_L : a ∈ L :=
        List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem_R).2).2
      have ha_pos : 0 < a := Quandle.pos_of_mem_profile ha_mem_L
      have ha_lt : a < ℓc :=
        Nat.lt_of_le_of_ne (hle_last a (List.mem_toFinset.mpr ha_mem_L)) ha_ne_c
      have hunion : ({1, a} : Finset ℕ) ∪ {ℓc} = L.toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | rfl)
          · exact h1_mem
          · exact List.mem_toFinset.mpr ha_mem_L
          · exact hlast_mem
        · intro hx
          by_cases hx1 : x = 1
          · exact Or.inl (Or.inl hx1)
          · by_cases hxc : x = ℓc
            · exact Or.inr hxc
            · have hxR : x ∈ R := Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hxc, hx⟩⟩
              rw [hRa, Finset.mem_singleton] at hxR
              exact Or.inl (Or.inr hxR)
      have hlcm := lcm_dvd_or_dvd_of_union_eq hconn {1, a} {ℓc} hunion
      rw [lcm_insert_nat, lcm_singleton_nat, Nat.lcm_one_left, lcm_singleton_nat] at hlcm
      have ha_dvd : a ∣ ℓc := hlcm.elim id fun h ↦ by
        have := Nat.le_of_dvd ha_pos h; omega
      intro ℓ hℓ
      have hx : ℓ ∈ ({1, a} : Finset ℕ) ∪ {ℓc} := hunion ▸ List.mem_toFinset.mpr hℓ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | rfl
      · exact one_dvd ℓc
      · exact ha_dvd
      · exact dvd_rfl

private lemma toFinset_card_le_strictIncreases_add_one {L : List ℕ} (hne : L ≠ [])
    (hpair : L.Pairwise (· ≤ ·)) :
    L.toFinset.card ≤
      (Finset.univ.filter fun i : Fin (L.length - 1) ↦
        L[i.1]'(by omega) < L[i.1 + 1]'(by omega)).card + 1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
      have ih_bu := ih (List.cons_ne_nil b u) (List.pairwise_cons.mp hpair).2
      set S_all := Finset.univ.filter fun i : Fin ((a :: b :: u).length - 1) ↦
        (a :: b :: u)[i.1]'(by omega) < (a :: b :: u)[i.1 + 1]'(by omega)
      set S_tail := Finset.univ.filter fun i : Fin ((b :: u).length - 1) ↦
        (b :: u)[i.1]'(by omega) < (b :: u)[i.1 + 1]'(by omega)
      let emb : Fin ((b :: u).length - 1) ↪ Fin ((a :: b :: u).length - 1) :=
        ⟨fun i ↦ ⟨i.1 + 1, by simp⟩, fun i j h ↦ Fin.ext (by
          have hv : i.1 + 1 = j.1 + 1 := congrArg Fin.val h; omega)⟩
      have himg_sub : S_tail.map emb ⊆ S_all := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩
      have hzero_not_mem : (⟨0, by simp⟩ : Fin ((a :: b :: u).length - 1)) ∉ S_tail.map emb := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
        have hv : i.1 + 1 = 0 := congrArg Fin.val hi
        omega
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · have htoF : (a :: a :: u).toFinset = (a :: u).toFinset := by ext x; simp
        rw [htoF]
        calc (a :: u).toFinset.card ≤ S_tail.card + 1 := ih_bu
          _ = (S_tail.map emb).card + 1 := by rw [Finset.card_map]
          _ ≤ S_all.card + 1 := Nat.add_le_add_right (Finset.card_le_card himg_sub) 1
      · have hzero_mem : (⟨0, by simp⟩ : Fin ((a :: b :: u).length - 1)) ∈ S_all :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hS_le : S_tail.card + 1 ≤ S_all.card := by
          rw [← Finset.card_map emb, ← Finset.card_insert_of_notMem hzero_not_mem]
          exact Finset.card_le_card (Finset.insert_subset hzero_mem himg_sub)
        calc (a :: b :: u).toFinset.card
            = (insert a (b :: u).toFinset).card := by simp
          _ ≤ (b :: u).toFinset.card + 1 := Finset.card_insert_le a _
          _ ≤ (S_tail.card + 1) + 1 := Nat.add_le_add_right ih_bu 1
          _ ≤ S_all.card + 1 := Nat.add_le_add_right hS_le 1

/-- **Lemma 3.1 (i)**: if a finite connected quandle's profile has at most two strict increases
between consecutive entries, then it has at most three distinct cycle lengths and therefore
satisfies Hayashi's conjecture. -/
theorem summary_small_lt_cases {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q)
    (hlt : (Finset.univ.filter fun i : Fin ((Quandle.profile Q hconn).length - 1) ↦
      (Quandle.profile Q hconn)[i.1]'(by omega) <
        (Quandle.profile Q hconn)[i.1 + 1]'(by omega)).card ≤ 2) :
    (Quandle.profile Q hconn).toFinset.card ≤ 3 ∧ Quandle.IsHayashi hconn := by
  have hcard : (Quandle.profile Q hconn).toFinset.card ≤ 3 :=
    (toFinset_card_le_strictIncreases_add_one (Quandle.profile_ne_nil hconn)
      (Quandle.pairwise_le_profile hconn)).trans (by omega)
  exact ⟨hcard, isHayashi_of_toFinset_card_le_three hconn hcard⟩

/-- Case-count check from Lemma 3.1 (i): the number `2^(c - 1) - (c - 1) * (c - 2) / 2 - c` of
sign patterns with at least three strict increases is `0` for `c = 3`, `1` for `c = 4`, and `5`
for `c = 5`. -/
theorem summary_remaining_case_count :
    (2 ^ (3 - 1) - (3 - 1) * (3 - 2) / 2 - 3 = 0) ∧
    (2 ^ (4 - 1) - (4 - 1) * (4 - 2) / 2 - 4 = 1) ∧
    (2 ^ (5 - 1) - (5 - 1) * (5 - 2) / 2 - 5 = 5) := by
  decide

private lemma isHayashi_of_three_ordered_pair_dvd {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q) {a b c' : ℕ}
    (h1a : 1 < a) (hab : a < b) (hbc : b < c')
    (htoF : (Quandle.profile Q hconn).toFinset = {1, a, b, c'})
    (l₁ l₂ l₃ : ℕ) (hset : ({1, l₁, l₂} : Finset ℕ) ∪ {l₃} = {1, a, b, c'})
    (hl1_pos : 0 < l₁) (hl2_pos : 0 < l₂) (hl3_pos : 0 < l₃)
    (hl1_le : l₁ ≤ c') (hl2_le : l₂ ≤ c') (hl3_le : l₃ ≤ c')
    (hc'_mem : c' = l₁ ∨ c' = l₂ ∨ c' = l₃) (hdvd : l₁ ∣ l₂) :
    Quandle.IsHayashi hconn := by
  set L := Quandle.profile Q hconn
  have hlast_eq : L.getLast (Quandle.profile_ne_nil hconn) = c' := by
    have hmem : L.getLast (Quandle.profile_ne_nil hconn) ∈ ({1, a, b, c'} : Finset ℕ) :=
      htoF ▸ List.mem_toFinset.mpr (List.getLast_mem (Quandle.profile_ne_nil hconn))
    have hle1 : c' ≤ L.getLast (Quandle.profile_ne_nil hconn) :=
      mem_le_getLast_of_pairwise_le (Quandle.profile_ne_nil hconn)
        (Quandle.pairwise_le_profile hconn) (List.mem_toFinset.mp (by rw [htoF]; simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> omega
  have hunion : ({1, l₁, l₂} : Finset ℕ) ∪ {l₃} = L.toFinset := hset.trans htoF.symm
  have hlcm := lcm_dvd_or_dvd_of_union_eq hconn {1, l₁, l₂} {l₃} hunion
  rw [lcm_insert_nat, lcm_insert_nat, lcm_singleton_nat, Nat.lcm_eq_right hdvd, Nat.lcm_one_left,
    lcm_singleton_nat] at hlcm
  have hall_dvd : l₁ ∣ c' ∧ l₂ ∣ c' ∧ l₃ ∣ c' := by
    rcases hlcm with h23 | h32
    · have h13 : l₁ ∣ l₃ := hdvd.trans h23
      have := Nat.le_of_dvd hl3_pos h13
      have := Nat.le_of_dvd hl3_pos h23
      have hl3_eq : l₃ = c' := by rcases hc'_mem with rfl | rfl | rfl <;> omega
      exact ⟨hl3_eq ▸ h13, hl3_eq ▸ h23, hl3_eq ▸ dvd_rfl⟩
    · have := Nat.le_of_dvd hl2_pos hdvd
      have := Nat.le_of_dvd hl2_pos h32
      have hl2_eq : l₂ = c' := by rcases hc'_mem with rfl | rfl | rfl <;> omega
      exact ⟨hl2_eq ▸ hdvd, hl2_eq ▸ dvd_rfl, hl2_eq ▸ h32⟩
  rw [Quandle.isHayashi_def, hlast_eq]
  intro ℓ hℓ
  have hmem : ℓ ∈ ({1, l₁, l₂} : Finset ℕ) ∪ {l₃} := hunion ▸ List.mem_toFinset.mpr hℓ
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with (rfl | rfl | rfl) | rfl
  · exact one_dvd c'
  · exact hall_dvd.1
  · exact hall_dvd.2.1
  · exact hall_dvd.2.2

/-- **Lemma 3.1 (ii)**: if a finite connected quandle's profile takes the four distinct values
`1 < a < b < c'` and at least one of `a ∣ b`, `a ∣ c'`, or `b ∣ c'` holds, then the quandle
satisfies Hayashi's conjecture. -/
theorem isHayashi_of_three_nontrivial_lengths_not_all_nondiv
    {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) {a b c' : ℕ}
    (h1a : 1 < a) (hab : a < b) (hbc : b < c')
    (htoF : (Quandle.profile Q hconn).toFinset = {1, a, b, c'})
    (hdiv : a ∣ b ∨ a ∣ c' ∨ b ∣ c') :
    Quandle.IsHayashi hconn := by
  rcases hdiv with hab_d | hac_d | hbc_d
  · refine isHayashi_of_three_ordered_pair_dvd hconn h1a hab hbc htoF a b c' ?_
      (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl (Or.inr (Or.inr rfl)) hab_d
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine isHayashi_of_three_ordered_pair_dvd hconn h1a hab hbc htoF a c' b ?_
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (Or.inr (Or.inl rfl)) hac_d
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine isHayashi_of_three_ordered_pair_dvd hconn h1a hab hbc htoF b c' a ?_
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (Or.inr (Or.inl rfl)) hbc_d
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

end CaseSummary

/-! ### Propositions 3.1 and 3.2: Hayashi's Conjecture for `c = 3` and `c = 4` -/

section SmallProfileLengths

/-- **Proposition 3.1**: every finite connected quandle whose profile has length `3` satisfies
Hayashi's conjecture. -/
theorem isHayashi_of_profile_length_three {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 3) :
    Quandle.IsHayashi hconn :=
  isHayashi_of_toFinset_card_le_three hconn ((List.toFinset_card_le _).trans (le_of_eq hlen))

private lemma card_le_three_of_subset_triple {s : Finset ℕ} {x y z : ℕ}
    (hsub : s ⊆ {x, y, z}) : s.card ≤ 3 :=
  (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))

/-- **Proposition 3.2**: every finite connected quandle whose profile has length `4` satisfies
Hayashi's conjecture. -/
theorem isHayashi_of_profile_length_four {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 4) :
    Quandle.IsHayashi hconn := by
  set L := Quandle.profile Q hconn
  by_cases hcard : L.toFinset.card ≤ 3
  · exact isHayashi_of_toFinset_card_le_three hconn hcard
  · have hpair_le : L.Pairwise (· ≤ ·) := Quandle.pairwise_le_profile hconn
    let c0 : Fin L.length := ⟨0, by omega⟩
    let c1 : Fin L.length := ⟨1, by omega⟩
    let c2 : Fin L.length := ⟨2, by omega⟩
    let c3 : Fin L.length := ⟨3, by omega⟩
    have hL0 : L[c0] = 1 := by
      simpa [L, List.head_eq_getElem, c0] using Quandle.head_profile_eq_one hconn
    have htoF : L.toFinset = {1, L[c1], L[c2], L[c3]} := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact Or.inl hL0
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Quandle.one_mem_profile hconn
        · exact List.getElem_mem c1.2
        · exact List.getElem_mem c2.2
        · exact List.getElem_mem c3.2
    have h01_le : 1 ≤ L[c1] :=
      hL0 ▸ List.pairwise_iff_getElem.mp hpair_le 0 1 c0.2 c1.2 (by decide)
    have h12_le : L[c1] ≤ L[c2] :=
      List.pairwise_iff_getElem.mp hpair_le 1 2 c1.2 c2.2 (by decide)
    have h23_le : L[c2] ≤ L[c3] :=
      List.pairwise_iff_getElem.mp hpair_le 2 3 c2.2 c3.2 (by decide)
    have h01 : 1 < L[c1] := by
      by_contra h
      refine hcard (card_le_three_of_subset_triple (x := 1) (y := L[c2]) (z := L[c3]) ?_)
      rw [htoF, (show L[c1] = 1 by omega)]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have h12 : L[c1] < L[c2] := by
      by_contra h
      refine hcard (card_le_three_of_subset_triple (x := 1) (y := L[c1]) (z := L[c3]) ?_)
      rw [htoF, (show L[c2] = L[c1] by omega)]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have h23 : L[c2] < L[c3] := by
      by_contra h
      refine hcard (card_le_three_of_subset_triple (x := 1) (y := L[c1]) (z := L[c2]) ?_)
      rw [htoF, (show L[c3] = L[c2] by omega)]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hstrict : L.SortedLT := by
      rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
      intro i j hi hj hij
      have h01' : L[0]'c0.2 < L[1]'c1.2 := hL0.symm ▸ h01
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
      · exact h01'
      · exact h01'.trans h12
      · exact (h01'.trans h12).trans h23
      · omega
      · exact h12
      · exact h12.trans h23
      · omega
      · omega
      · exact h23
    have hlatin : Shelf.IsLatin Q := isLatin_of_strictMono_profile hconn hstrict
    by_cases hdiv : L[c1] ∣ L[c2] ∨ L[c1] ∣ L[c3] ∨ L[c2] ∣ L[c3]
    · exact isHayashi_of_three_nontrivial_lengths_not_all_nondiv hconn h01 h12 h23 htoF hdiv
    · exfalso
      push Not at hdiv
      obtain ⟨_, h13_nd, _⟩ := hdiv
      have h31_nd : ¬ L[c3] ∣ L[c1] := fun h ↦ by
        have := Nat.le_of_dvd (by omega) h; omega
      obtain ⟨d⟩ := exists_cycleDecomposition Q hconn
      have hsub : d.prodSet c1 c3 ⊆ d.cycleSet c2 := by
        intro z hz
        have hcu := d.prodSet_subset_cycleUnion_of_isLatin hlatin h13_nd h31_nd hz
        rw [CycleDecomposition.mem_cycleUnion_iff] at hcu
        obtain ⟨w, hw_mem, hw⟩ := hcu
        rw [Finset.mem_filter] at hw_mem
        have hw3 : ¬ L[w] ∣ L[c3] := hw_mem.2.1
        have hw1 : ¬ L[w] ∣ L[c1] := hw_mem.2.2.1
        have hw_lt : w.1 < 4 := hlen ▸ w.2
        rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3) with h0 | h1 | h2 | h3
        · exact False.elim (hw3 ((Fin.ext h0 : w = c0) ▸ hL0 ▸ one_dvd _))
        · exact False.elim (hw1 ((Fin.ext h1 : w = c1) ▸ dvd_rfl))
        · exact (Fin.ext h2 : w = c2) ▸ hw
        · exact False.elim (hw3 ((Fin.ext h3 : w = c3) ▸ dvd_rfl))
      have himg : (d.cycleSet c3).image (leftTranslation (d.rep c1)) ⊆ d.cycleSet c2 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hsub (d.mem_prodSet_iff.mpr ⟨d.rep c1, d.rep_mem_cycleSet c1, x, hx, rfl⟩)
      have hcard_le : L[c3] ≤ L[c2] := by
        rw [← d.card_cycleSet c3, ← d.card_cycleSet c2,
          ← Finset.card_image_of_injective (d.cycleSet c3) (hlatin (d.rep c1)).injective]
        exact Finset.card_le_card himg
      omega

end SmallProfileLengths

/-! ### Concrete Example: The Order-9 Quandle `Q_{9,4}` of Table 1 -/

section ExampleQ94

/-- Multiplication table (right-quandle operation `i * j`) for `Q_{9,4}` from Table 1, indexed on
`Fin 9` (`0` corresponds to `1`, …, `8` corresponds to `9`). -/
def q94Op (i j : Fin 9) : Fin 9 :=
  let row : Fin 9 → List (Fin 9) := fun
    | 0 => [0, 2, 1, 6, 7, 8, 3, 4, 5]
    | 1 => [2, 1, 0, 8, 5, 4, 7, 6, 3]
    | 2 => [1, 0, 2, 4, 3, 6, 5, 8, 7]
    | 3 => [4, 6, 8, 3, 0, 7, 1, 5, 2]
    | 4 => [5, 3, 7, 1, 4, 0, 8, 2, 6]
    | 5 => [6, 8, 4, 7, 2, 5, 0, 3, 1]
    | 6 => [7, 5, 3, 2, 8, 1, 6, 0, 4]
    | 7 => [8, 4, 6, 5, 1, 3, 2, 7, 0]
    | 8 => [3, 7, 5, 0, 6, 2, 4, 1, 8]
  (row i).getD j.1 0

/-- Right-inverse operation `j ◃⁻¹ i` for `Q_{9,4}` (inverse of each column permutation `R_j`). -/
def q94InvOp (j i : Fin 9) : Fin 9 :=
  let row : Fin 9 → List (Fin 9) := fun
    | 0 => [0, 2, 1, 8, 3, 4, 5, 6, 7]
    | 1 => [2, 1, 0, 4, 7, 6, 3, 8, 5]
    | 2 => [1, 0, 2, 6, 5, 8, 7, 4, 3]
    | 3 => [8, 4, 6, 3, 2, 7, 0, 5, 1]
    | 4 => [3, 7, 5, 2, 4, 1, 8, 0, 6]
    | 5 => [4, 6, 8, 7, 1, 5, 2, 3, 0]
    | 6 => [5, 3, 7, 0, 8, 2, 6, 1, 4]
    | 7 => [6, 8, 4, 5, 0, 3, 1, 7, 2]
    | 8 => [7, 5, 3, 1, 6, 0, 4, 2, 8]
  (row j).getD i.1 0

private lemma q94Op_self : ∀ i : Fin 9, q94Op i i = i := by decide
private lemma q94Op_distrib :
    ∀ x y z : Fin 9, q94Op (q94Op z y) x = q94Op (q94Op z x) (q94Op y x) := by decide
private lemma q94Op_left_inv : ∀ x y : Fin 9, q94InvOp x (q94Op y x) = y := by decide
private lemma q94Op_right_inv : ∀ x y : Fin 9, q94Op (q94InvOp x y) x = y := by decide

/-- The finite quandle `Q_{9,4}` of order `9` from Table 1, defined as an explicit `Quandle (Fin 9)`
value rather than a global instance on `Fin 9`. -/
@[instance_reducible] def q94Quandle : Quandle (Fin 9) where
  act x y := q94Op y x
  self_distrib {x y z} := q94Op_distrib x y z
  invAct := q94InvOp
  left_inv := q94Op_left_inv
  right_inv := q94Op_right_inv
  fix {x} := q94Op_self x

/-- Left action in `q94Quandle` is given by `q94Op y x`. -/
@[simp] theorem q94Quandle_act (x y : Fin 9) :
    @Shelf.act (Fin 9) q94Quandle.toShelf x y = q94Op y x := by
  exact Eq.symm (Eq.symm rfl)

/-- Right-quandle multiplication in `q94Quandle` coincides with `q94Op`. -/
@[simp] theorem q94Quandle_rightOp (i j : Fin 9) :
    @rightOp (Fin 9) q94Quandle i j = q94Op i j := by
  exact q94Quandle_act j i

/-- `Q_{9,4}` is a Latin quandle: every left translation `j ↦ q94Op i j` is bijective. -/
theorem q94Quandle_isLatin : @Shelf.IsLatin (Fin 9) q94Quandle.toShelf := by
  let _ : Quandle (Fin 9) := q94Quandle
  rw [Shelf.isLatin_iff]
  intro i
  refine (Finite.injective_iff_bijective).mp ?_
  have hinj : ∀ y a b : Fin 9, q94Op y a = q94Op y b → a = b := by decide
  exact fun a b h ↦ hinj i a b h

/-- `Q_{9,4}` is a connected quandle. -/
theorem q94Quandle_isConnected : @Rack.IsConnected (Fin 9) q94Quandle.toRack := by
  let _ : Quandle (Fin 9) := q94Quandle
  exact Shelf.IsLatin.isConnected q94Quandle_isLatin

private lemma permOrbit_eq_of_mem_fin9 {σ : Equiv.Perm (Fin 9)} {x y : Fin 9}
    (hy : y ∈ σ.permOrbit x) : σ.permOrbit y = σ.permOrbit x := by
  obtain ⟨k, rfl⟩ := Equiv.Perm.mem_permOrbit.mp hy
  ext z
  simp only [Equiv.Perm.mem_permOrbit]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j + k, by rw [zpow_add, Equiv.Perm.mul_apply, hj]⟩,
    fun ⟨j, hj⟩ ↦ ⟨j - k, by rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hj]⟩⟩

private lemma q94_pow_closed (S : Finset (Fin 9))
    (hS : ∀ x ∈ S, q94Op x 0 ∈ S) :
    ∀ x ∈ S, (@Rack.rightTrans (Fin 9) q94Quandle.toRack 0).permOrbit x ⊆ S := by
  let _ : Quandle (Fin 9) := q94Quandle
  set σ : Equiv.Perm (Fin 9) := Rack.rightTrans (0 : Fin 9)
  intro x hx y hy
  obtain ⟨k, _, rfl⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hy
  have hmem : ∀ n : ℕ, (σ ^ n) x ∈ S := fun n ↦ by
    induction n with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hS _ ih
  exact hmem k

private lemma q94_permOrbit_zero :
    (@Rack.rightTrans (Fin 9) q94Quandle.toRack 0).permOrbit 0 = {0} := by
  let _ : Quandle (Fin 9) := q94Quandle
  set σ : Equiv.Perm (Fin 9) := Rack.rightTrans (0 : Fin 9)
  apply Finset.Subset.antisymm
  · exact q94_pow_closed {0} (by decide) 0 (by decide)
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Equiv.Perm.self_mem_permOrbit σ 0

private lemma q94_permOrbit_one :
    (@Rack.rightTrans (Fin 9) q94Quandle.toRack 0).permOrbit 1 = {1, 2} := by
  let _ : Quandle (Fin 9) := q94Quandle
  set σ : Equiv.Perm (Fin 9) := Rack.rightTrans (0 : Fin 9)
  have hmem_nat : ∀ n : ℕ, (σ ^ n) 1 ∈ σ.permOrbit 1 := fun n ↦
    Equiv.Perm.mem_permOrbit.mpr ⟨(n : ℤ), by simp⟩
  apply Finset.Subset.antisymm
  · exact q94_pow_closed {1, 2} (by intro x hx; revert x hx; decide) 1 (by decide)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Equiv.Perm.self_mem_permOrbit σ 1
    · exact (show (σ ^ 1) 1 = 2 from rfl) ▸ hmem_nat 1

private lemma q94_permOrbit_three :
    (@Rack.rightTrans (Fin 9) q94Quandle.toRack 0).permOrbit 3 = {3, 4, 5, 6, 7, 8} := by
  let _ : Quandle (Fin 9) := q94Quandle
  set σ : Equiv.Perm (Fin 9) := Rack.rightTrans (0 : Fin 9)
  have hmem_nat : ∀ n : ℕ, (σ ^ n) 3 ∈ σ.permOrbit 3 := fun n ↦
    Equiv.Perm.mem_permOrbit.mpr ⟨(n : ℤ), by simp⟩
  apply Finset.Subset.antisymm
  · exact q94_pow_closed {3, 4, 5, 6, 7, 8} (by intro x hx; revert x hx; decide) 3 (by decide)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Equiv.Perm.self_mem_permOrbit σ 3
    · exact (show (σ ^ 1) 3 = 4 from rfl) ▸ hmem_nat 1
    · exact (show (σ ^ 2) 3 = 5 from rfl) ▸ hmem_nat 2
    · exact (show (σ ^ 3) 3 = 6 from rfl) ▸ hmem_nat 3
    · exact (show (σ ^ 4) 3 = 7 from rfl) ▸ hmem_nat 4
    · exact (show (σ ^ 5) 3 = 8 from rfl) ▸ hmem_nat 5

/-- The cycle profile of `Q_{9,4}` is `[1, 2, 6]` (matching the cycle structure
`(1)(2 3)(4 5 6 7 8 9)` of `R_1` in Table 1). -/
theorem q94Quandle_profile :
    @Quandle.profile (Fin 9) q94Quandle _ _ q94Quandle_isConnected = [1, 2, 6] := by
  let _ : Quandle (Fin 9) := q94Quandle
  rw [← Quandle.pointCycleLengths_eq_profile q94Quandle_isConnected (0 : Fin 9),
    Quandle.pointCycleLengths_def]
  set σ : Equiv.Perm (Fin 9) := Rack.rightTrans (0 : Fin 9)
  have horb0 := q94_permOrbit_zero
  have horb1 := q94_permOrbit_one
  have horb3 := q94_permOrbit_three
  have horbs : σ.orbitsFinset = {({0} : Finset (Fin 9)), {1, 2}, {3, 4, 5, 6, 7, 8}} := by
    ext A
    simp only [Equiv.Perm.mem_orbitsFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x
      · exact Or.inl horb0
      · exact Or.inr (Or.inl horb1)
      · exact Or.inr (Or.inl ((permOrbit_eq_of_mem_fin9 (by rw [horb1]; decide)).trans horb1))
      · exact Or.inr (Or.inr horb3)
      · exact Or.inr (Or.inr ((permOrbit_eq_of_mem_fin9 (by rw [horb3]; decide)).trans horb3))
      · exact Or.inr (Or.inr ((permOrbit_eq_of_mem_fin9 (by rw [horb3]; decide)).trans horb3))
      · exact Or.inr (Or.inr ((permOrbit_eq_of_mem_fin9 (by rw [horb3]; decide)).trans horb3))
      · exact Or.inr (Or.inr ((permOrbit_eq_of_mem_fin9 (by rw [horb3]; decide)).trans horb3))
      · exact Or.inr (Or.inr ((permOrbit_eq_of_mem_fin9 (by rw [horb3]; decide)).trans horb3))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, horb0⟩
      · exact ⟨1, horb1⟩
      · exact ⟨3, horb3⟩
  have hparts : σ.partition.parts = ({1, 2, 6} : Multiset ℕ) := by
    rw [← Equiv.Perm.orbitsFinset_card_multiset_eq_parts σ, horbs]
    have h12 : ({0} : Finset (Fin 9)) ∉ ({({1, 2} : Finset (Fin 9)), {3, 4, 5, 6, 7, 8}} :
        Finset (Finset (Fin 9))) := by decide
    have h23 : ({1, 2} : Finset (Fin 9)) ∉ ({({3, 4, 5, 6, 7, 8} : Finset (Fin 9))} :
        Finset (Finset (Fin 9))) := by decide
    rw [Finset.insert_val_of_notMem h12, Finset.insert_val_of_notMem h23, Finset.singleton_val]
    decide
  rw [Equiv.Perm.cycleLengths_def, hparts]
  have hperm : (({1, 2, 6} : Multiset ℕ).sort (· ≤ ·)).Perm [1, 2, 6] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; rfl
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (Multiset.pairwise_sort _ _) (by decide)

/-- `Q_{9,4}` satisfies Hayashi's conjecture (confirming Proposition 3.1 on a concrete non-trivial
quandle of order `9` with profile `(1, 2, 6)`). -/
theorem q94Quandle_isHayashi :
    @Quandle.IsHayashi (Fin 9) q94Quandle _ _ q94Quandle_isConnected := by
  let _ : Quandle (Fin 9) := q94Quandle
  exact isHayashi_of_profile_length_three q94Quandle_isConnected
    (by rw [q94Quandle_profile]; rfl)

/-- The profile of `Q_{9,4}` has length `3`. -/
theorem q94Quandle_profile_length :
    (@Quandle.profile (Fin 9) q94Quandle _ _ q94Quandle_isConnected).length = 3 := by
  rw [q94Quandle_profile]; rfl

private lemma q94_permOrbit_rep (s : Fin 3) :
    (@Rack.rightTrans (Fin 9) q94Quandle.toRack 0).permOrbit (![0, 2, 8] s) =
      match s with
      | 0 => {0}
      | 1 => {1, 2}
      | 2 => {3, 4, 5, 6, 7, 8} := by
  fin_cases s
  · exact q94_permOrbit_zero
  · exact (permOrbit_eq_of_mem_fin9 (by rw [q94_permOrbit_one]; decide)).trans q94_permOrbit_one
  · exact (permOrbit_eq_of_mem_fin9 (by rw [q94_permOrbit_three]; decide)).trans q94_permOrbit_three

/-- Canonical cycle decomposition for `Q_{9,4}` with base `0` (`1` in Table 1) and endpoint
representatives `0, 2, 8` (`1, 3, 9` in Table 1). -/
noncomputable def q94CycleDecomp :
    @CycleDecomposition (Fin 9) q94Quandle _ _ q94Quandle_isConnected := by
  let _ : Quandle (Fin 9) := q94Quandle
  let rep : Fin (Quandle.profile (Fin 9) q94Quandle_isConnected).length → Fin 9 :=
    fun s ↦ ![0, 2, 8] (s.cast q94Quandle_profile_length)
  refine
    { base := 0
      rep := rep
      rep_zero := rfl
      card_permOrbit_rep := fun s ↦ ?_
      pairwise_disjoint_permOrbit := fun s t hst ↦ ?_
      biUnion_permOrbit_eq_univ := ?_ }
  · have hs := q94_permOrbit_rep (s.cast q94Quandle_profile_length)
    change ((Rack.rightTrans (0 : Fin 9)).permOrbit
      (![0, 2, 8] (s.cast q94Quandle_profile_length))).card =
      (Quandle.profile (Fin 9) q94Quandle_isConnected)[s]
    rw [hs]
    rcases s with ⟨k, hlt⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by
      have := q94Quandle_profile_length; omega
    rcases hcases with rfl | rfl | rfl <;>
      simp [q94Quandle_profile]
  · have h1 := q94_permOrbit_rep (s.cast q94Quandle_profile_length)
    have h2 := q94_permOrbit_rep (t.cast q94Quandle_profile_length)
    change Disjoint ((Rack.rightTrans (0 : Fin 9)).permOrbit
      (![0, 2, 8] (s.cast q94Quandle_profile_length)))
      ((Rack.rightTrans (0 : Fin 9)).permOrbit
        (![0, 2, 8] (t.cast q94Quandle_profile_length)))
    rw [h1, h2]
    have hne : s.cast q94Quandle_profile_length ≠ t.cast q94Quandle_profile_length :=
      fun h ↦ hst (Fin.ext (by simpa using congrArg Fin.val h))
    generalize s.cast q94Quandle_profile_length = a at hne
    generalize t.cast q94Quandle_profile_length = b at hne
    revert a b hne
    decide
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, rep]
    constructor
    · intro _; trivial
    · intro _
      have hex : ∃ a : Fin 3, x ∈ (Rack.rightTrans (0 : Fin 9)).permOrbit (![0, 2, 8] a) := by
        have horbs : ∀ a : Fin 3,
            (Rack.rightTrans (0 : Fin 9)).permOrbit (![0, 2, 8] a) =
              match a with | 0 => {0} | 1 => {1, 2} | 2 => {3, 4, 5, 6, 7, 8} :=
          fun a ↦ q94_permOrbit_rep a
        simp only [horbs]
        fin_cases x <;> decide
      obtain ⟨a, ha⟩ := hex
      exact ⟨a.cast q94Quandle_profile_length.symm, ha⟩

/-- The first cycle block `C_1` of `q94CycleDecomp` is `{0}` (`{1}` in Table 1). -/
@[simp] theorem q94CycleDecomp_cycleSet_zero :
    @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected q94CycleDecomp
      ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ = {0} :=
  q94_permOrbit_rep 0

/-- The second cycle block `C_2` of `q94CycleDecomp` is `{1, 2}` (`{2, 3}` in Table 1). -/
@[simp] theorem q94CycleDecomp_cycleSet_one :
    @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected q94CycleDecomp
      ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ = {1, 2} :=
  q94_permOrbit_rep 1

/-- The third cycle block `C_3` of `q94CycleDecomp` is `{3, 4, 5, 6, 7, 8}` (`{4, …, 9}`). -/
@[simp] theorem q94CycleDecomp_cycleSet_two :
    @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected q94CycleDecomp
      ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩ = {3, 4, 5, 6, 7, 8} :=
  q94_permOrbit_rep 2

/-- Verification of line 334 for `Q_{9,4}`: `ℛ_{3, 2} = {4, 5, 6, 7, 8, 9}` (`{3, 4, 5, 6, 7, 8}`
in `Fin 9`). -/
theorem q94_prodSet_two_one :
    @CycleDecomposition.prodSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected q94CycleDecomp
      ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩
      ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ = {3, 4, 5, 6, 7, 8} := by
  let _ : Quandle (Fin 9) := q94Quandle
  ext z
  rw [CycleDecomposition.mem_prodSet_iff]
  change (∃ x ∈ @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩,
    ∃ y ∈ @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩,
    q94Op x y = z) ↔ z ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9))
  rw [q94CycleDecomp_cycleSet_two, q94CycleDecomp_cycleSet_one]
  revert z; decide

/-- Verification of line 334 for `Q_{9,4}`: `ℛ_{2, 1} = {2, 3}` (`{1, 2}` in `Fin 9`). -/
theorem q94_prodSet_one_zero :
    @CycleDecomposition.prodSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected q94CycleDecomp
      ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩
      ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ = {1, 2} := by
  let _ : Quandle (Fin 9) := q94Quandle
  ext z
  rw [CycleDecomposition.mem_prodSet_iff]
  change (∃ x ∈ @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩,
    ∃ y ∈ @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩,
    q94Op x y = z) ↔ z ∈ ({1, 2} : Finset (Fin 9))
  rw [q94CycleDecomp_cycleSet_one, q94CycleDecomp_cycleSet_zero]
  revert z; decide

/-- The cycle quandle table for `Q_{9,4}` from Table 2 (Example 2.1, `\label{table:2}`), with
entry `(2, 2)` left empty (`∅`) just as in Table 2. -/
noncomputable def q94Table2
    (t u : Fin (@Quandle.profile (Fin 9) q94Quandle _ _ q94Quandle_isConnected).length) :
    Finset (Fin (@Quandle.profile (Fin 9) q94Quandle _ _ q94Quandle_isConnected).length) :=
  let c0 : Fin (@Quandle.profile (Fin 9) q94Quandle _ _ q94Quandle_isConnected).length :=
    ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩
  let c1 : Fin (@Quandle.profile (Fin 9) q94Quandle _ _ q94Quandle_isConnected).length :=
    ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩
  let c2 : Fin (@Quandle.profile (Fin 9) q94Quandle _ _ q94Quandle_isConnected).length :=
    ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩
  match t.1, u.1 with
  | 0, 0 => {c0}
  | 0, 1 => {c1}
  | 0, 2 => {c2}
  | 1, 0 => {c1}
  | 1, 1 => {c0, c1}
  | 1, 2 => {c2}
  | 2, 0 => {c2}
  | 2, 1 => {c2}
  | _, _ => ∅

/-- **Example 2.1 (`\label{table:2}`)**: `q94Table2` is a valid cycle quandle table for
`Q_{9,4}`, witnessing `CycleDecomposition.IsCycleQuandleTable`. -/
theorem q94Table2_isCycleQuandleTable :
    @CycleDecomposition.IsCycleQuandleTable (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp q94Table2 := by
  let _ : Quandle (Fin 9) := q94Quandle
  intro t u hne z hz
  rw [CycleDecomposition.mem_prodSet_iff] at hz
  obtain ⟨x, hx, y, hy, hxy_eq⟩ := hz
  have hxy' : q94Op x y = z := hxy_eq
  subst hxy'
  rw [CycleDecomposition.mem_cycleUnion_iff]
  change ∃ w ∈ q94Table2 t u, q94Op x y ∈
    @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected q94CycleDecomp w
  have ht_lt : t.1 < 3 := q94Quandle_profile_length ▸ t.2
  have hu_lt : u.1 < 3 := q94Quandle_profile_length ▸ u.2
  have hc0 : @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ = {0} :=
    q94CycleDecomp_cycleSet_zero
  have hc1 : @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ = {1, 2} :=
    q94CycleDecomp_cycleSet_one
  have hc2 : @CycleDecomposition.cycleSet (Fin 9) q94Quandle _ _ q94Quandle_isConnected
      q94CycleDecomp ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩ = {3, 4, 5, 6, 7, 8} :=
    q94CycleDecomp_cycleSet_two
  rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2) with ht0 | ht1 | ht2 <;>
    rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2) with hu0 | hu1 | hu2
  · have ht : t = ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht0
    have hu : u = ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu0
    subst ht; subst hu; rw [hc0] at hx hy
    refine ⟨⟨0, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], ?_⟩
    rw [hc0]; revert x y hx hy; decide
  · have ht : t = ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht0
    have hu : u = ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu1
    subst ht; subst hu; rw [hc0] at hx; rw [hc1] at hy
    refine ⟨⟨1, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], ?_⟩
    rw [hc1]; revert x y hx hy; decide
  · have ht : t = ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht0
    have hu : u = ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu2
    subst ht; subst hu; rw [hc0] at hx; rw [hc2] at hy
    refine ⟨⟨2, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], ?_⟩
    rw [hc2]; revert x y hx hy; decide
  · have ht : t = ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht1
    have hu : u = ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu0
    subst ht; subst hu; rw [hc1] at hx; rw [hc0] at hy
    refine ⟨⟨1, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], ?_⟩
    rw [hc1]; revert x y hx hy; decide
  · have ht : t = ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht1
    have hu : u = ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu1
    subst ht; subst hu; rw [hc1] at hx hy
    have hxy : q94Op x y ∈ ({0} : Finset (Fin 9)) ∨
        q94Op x y ∈ ({1, 2} : Finset (Fin 9)) := by
      revert x y hx hy; decide
    rcases hxy with h0 | h1
    · refine ⟨⟨0, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], hc0 ▸ h0⟩
    · refine ⟨⟨1, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], hc1 ▸ h1⟩
  · have ht : t = ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht1
    have hu : u = ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu2
    subst ht; subst hu; rw [hc1] at hx; rw [hc2] at hy
    refine ⟨⟨2, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], ?_⟩
    rw [hc2]; revert x y hx hy; decide
  · have ht : t = ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht2
    have hu : u = ⟨0, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu0
    subst ht; subst hu; rw [hc2] at hx; rw [hc0] at hy
    refine ⟨⟨2, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], ?_⟩
    rw [hc2]; revert x y hx hy; decide
  · have ht : t = ⟨2, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext ht2
    have hu : u = ⟨1, q94Quandle_profile_length.symm ▸ by decide⟩ := Fin.ext hu1
    subst ht; subst hu; rw [hc2] at hx; rw [hc1] at hy
    refine ⟨⟨2, q94Quandle_profile_length.symm ▸ by decide⟩, by simp [q94Table2], ?_⟩
    rw [hc2]; revert x y hx hy; decide
  · exfalso
    have hmt : q94Table2 t u = ∅ := by simp [q94Table2, ht2, hu2]
    rw [hmt] at hne
    exact Finset.not_nonempty_empty hne

end ExampleQ94

end Papers.arxiv_2405_11660
