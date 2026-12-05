module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi, and Antti Tölli,
"Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node", arXiv:2402.00465 (v1),
https://arxiv.org/abs/2402.00465v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2402_00465/README.md. -/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

/-!
# Circular Shift Operator, Binomial Identities, and Subpacket Schedule

Formalization of the circular shift operator `\eqref{eq: shift def}`, the combinatorial binomial
identities (`SysModel-MJ.tex`, `\eqref{eq: sum sets A B}`, Appendix A, and the UL/DL NDT counting
identities), and the stage-to-subpacket schedule bijection `qSchedule` for Abolpour, Salehi,
Mohajer, Shariatpanahi, and Tölli, *Coded Multi-User Information Retrieval with a Multi-Antenna
Helper Node* (`arXiv:2402.00465v1`, `main.tex` and
`SysModel-MJ.tex`), proved under standard Lean axioms.

## Main declarations

* Circular shift operator (`cyclicNext`, `cyclicPrev`):
  `cyclicNext_def`, `cyclicPrev_def`, `cyclicNext_mem`, `cyclicPrev_mem`,
  `cyclicNext_ne_self`, `cyclicPrev_ne_self`, `cyclicNext_cyclicPrev`, `cyclicPrev_cyclicNext`,
  `cyclicNext_injOn`, `cyclicPrev_injOn`, `existsUnique_cyclicNext_eq`,
  `mem_erase_cyclicNext_of_card_ge_two`, `cyclicNext_one_two_three`.
* Combinatorial binomial identities:
  `choose_add_sub_two_add`, `choose_sub_one_add_succ`, `mul_choose_sub_eq`,
  `choose_subpacket_mul_stages`, `choose_add_mul_subpacket_eq_sub_mul`.
* Stage-to-subpacket schedule bijection:
  `stageSupersetEquivExt`, `card_stageSupersets`, `qScheduleEquiv`, `qSchedule`,
  `qSchedule_apply`, `qSchedule_bijective`, `qSchedule_injOn`, `qSchedule_qScheduleEquiv_symm`.

## Source correspondence

* `main.tex` (`arXiv:2402.00465v1`,
  lines 352–364):
  `cyclicNext`, `cyclicPrev`, `cyclicNext_def`, `cyclicPrev_def`, `cyclicNext_mem`,
  `cyclicPrev_mem`, `cyclicNext_ne_self`, `cyclicPrev_ne_self`, `cyclicNext_cyclicPrev`,
  `cyclicPrev_cyclicNext`, `cyclicNext_injOn`, `existsUnique_cyclicNext_eq` (`main.tex`,
  lines 872–882), `mem_erase_cyclicNext_of_card_ge_two` (`main.tex`, line 375),
  `cyclicNext_one_two_three` (`main.tex`, line 364).
* `SysModel-MJ.tex` (`arXiv:2402.00465v1`, line 27) and `main.tex`
  (`\label{eq: sum sets A B}`, lines 806–811, 951–955, and Appendix A
  `\label{proof: lemma  power allocation}`, lines 685–700):
  `choose_add_sub_two_add`, `choose_sub_one_add_succ`, `mul_choose_sub_eq`,
  `choose_subpacket_mul_stages`, `choose_add_mul_subpacket_eq_sub_mul`.
* `main.tex` (lines 380 and 949–956) and `SysModel-MJ.tex`
  (lines 29–36): `stageSupersetEquivExt`, `card_stageSupersets`, `qScheduleEquiv`, `qSchedule`,
  `qSchedule_apply`, `qSchedule_bijective`, `qSchedule_injOn`, `qSchedule_qScheduleEquiv_symm`,
  proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_00465

/-! ### 1. Circular shift operator -/

section CyclicShift

variable {α : Type*} [LinearOrder α]

/-- Circular next element in a finite linearly ordered set `T` after `l`: the smallest element of
`T` strictly greater than `l`, wrapping around to `T.min'` when `l` is at or above `T.max'` (or `l`
itself if `T` is empty). -/
def cyclicNext (T : Finset α) (l : α) : α :=
  let above := T.filter (fun i ↦ l < i)
  if h : above.Nonempty then above.min' h
  else if hT : T.Nonempty then T.min' hT
  else l

/-- Circular previous element in a finite linearly ordered set `T` before `k` (dual to
`cyclicNext`): the largest element of `T` strictly less than `k`, wrapping around to `T.max'` when
`k` is at or below `T.min'` (or `k` itself if `T` is empty). -/
def cyclicPrev (T : Finset α) (k : α) : α :=
  let below := T.filter (fun i ↦ i < k)
  if h : below.Nonempty then below.max' h
  else if hT : T.Nonempty then T.max' hT
  else k

/-- Definitional expansion of `cyclicNext`. -/
theorem cyclicNext_def (T : Finset α) (l : α) :
    cyclicNext T l =
      if h : (T.filter (fun i ↦ l < i)).Nonempty then (T.filter (fun i ↦ l < i)).min' h
      else if hT : T.Nonempty then T.min' hT
      else l := by
  rfl

/-- Definitional expansion of `cyclicPrev`. -/
theorem cyclicPrev_def (T : Finset α) (k : α) :
    cyclicPrev T k =
      if h : (T.filter (fun i ↦ i < k)).Nonempty then (T.filter (fun i ↦ i < k)).max' h
      else if hT : T.Nonempty then T.max' hT
      else k := by
  rfl

/-- `cyclicNext` on the empty finset acts as the identity. -/
@[simp]
theorem cyclicNext_empty (l : α) : cyclicNext (∅ : Finset α) l = l := by
  simp [cyclicNext_def]

/-- `cyclicPrev` on the empty finset acts as the identity. -/
@[simp]
theorem cyclicPrev_empty (k : α) : cyclicPrev (∅ : Finset α) k = k := by
  simp [cyclicPrev_def]

/-- `cyclicNext` on a singleton `{a}` always returns `a`. -/
@[simp]
theorem cyclicNext_singleton (a l : α) : cyclicNext ({a} : Finset α) l = a := by
  rw [cyclicNext_def]
  by_cases h : (({a} : Finset α).filter (fun i ↦ l < i)).Nonempty
  · rw [dite_eq_left h]
    exact Finset.mem_singleton.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · rw [dite_eq_right h, dite_eq_left (Finset.singleton_nonempty a)]
    exact Finset.min'_singleton a

/-- `cyclicPrev` on a singleton `{a}` always returns `a`. -/
@[simp]
theorem cyclicPrev_singleton (a k : α) : cyclicPrev ({a} : Finset α) k = a := by
  rw [cyclicPrev_def]
  by_cases h : (({a} : Finset α).filter (fun i ↦ i < k)).Nonempty
  · rw [dite_eq_left h]
    exact Finset.mem_singleton.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · rw [dite_eq_right h, dite_eq_left (Finset.singleton_nonempty a)]
    exact Finset.max'_singleton a

/-- For any nonempty finite set `T`, `cyclicNext T l` belongs to `T`. -/
theorem cyclicNext_mem {T : Finset α} {l : α} (hT : T.Nonempty) : cyclicNext T l ∈ T := by
  rw [cyclicNext_def]
  by_cases h : (T.filter (fun i ↦ l < i)).Nonempty
  · rw [dite_eq_left h]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · rw [dite_eq_right h, dite_eq_left hT]
    exact Finset.min'_mem T hT

/-- For any nonempty finite set `T`, `cyclicPrev T k` belongs to `T`. -/
theorem cyclicPrev_mem {T : Finset α} {k : α} (hT : T.Nonempty) : cyclicPrev T k ∈ T := by
  rw [cyclicPrev_def]
  by_cases h : (T.filter (fun i ↦ i < k)).Nonempty
  · rw [dite_eq_left h]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · rw [dite_eq_right h, dite_eq_left hT]
    exact Finset.max'_mem T hT

/-- When `l < T.max' hT`, `cyclicNext T l` equals the minimum of `{i ∈ T | l < i}`. -/
theorem cyclicNext_of_lt_max' {T : Finset α} (hT : T.Nonempty) {l : α} (hl : l < T.max' hT) :
    cyclicNext T l =
      (T.filter (fun i ↦ l < i)).min' ⟨T.max' hT, Finset.mem_filter.mpr ⟨T.max'_mem hT, hl⟩⟩ := by
  rw [cyclicNext_def, dite_eq_left ⟨T.max' hT, Finset.mem_filter.mpr ⟨T.max'_mem hT, hl⟩⟩]

/-- When `T.max' hT ≤ l`, `cyclicNext T l` wraps around to `T.min' hT`. -/
theorem cyclicNext_of_max'_le {T : Finset α} (hT : T.Nonempty) {l : α} (hl : T.max' hT ≤ l) :
    cyclicNext T l = T.min' hT := by
  have h : ¬ (T.filter (fun i ↦ l < i)).Nonempty := by
    rintro ⟨x, hx⟩
    have hx' := Finset.mem_filter.mp hx
    exact absurd (lt_of_le_of_lt (le_trans (T.le_max' x hx'.1) hl) hx'.2) (lt_irrefl x)
  rw [cyclicNext_def, dite_eq_right h, dite_eq_left hT]

/-- The circular successor of `T.max' hT` is `T.min' hT`. -/
@[simp]
theorem cyclicNext_max' {T : Finset α} (hT : T.Nonempty) :
    cyclicNext T (T.max' hT) = T.min' hT :=
  cyclicNext_of_max'_le hT le_rfl

/-- When `l < T.max' hT`, `l < cyclicNext T l`. -/
theorem lt_cyclicNext_of_lt_max' {T : Finset α} (hT : T.Nonempty) {l : α} (hl : l < T.max' hT) :
    l < cyclicNext T l := by
  rw [cyclicNext_of_lt_max' hT hl]
  exact (Finset.mem_filter.mp ((T.filter (fun i ↦ l < i)).min'_mem _)).2

/-- Any element `i ∈ T` strictly greater than `l` bounds `cyclicNext T l` from above. -/
theorem cyclicNext_le_of_lt {T : Finset α} {l i : α} (hi : i ∈ T) (hli : l < i) :
    cyclicNext T l ≤ i := by
  have h : (T.filter (fun j ↦ l < j)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hli⟩⟩
  rw [cyclicNext_def, dite_eq_left h]
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi, hli⟩)

/-- When `T.min' hT < k`, `cyclicPrev T k` equals the maximum of `{i ∈ T | i < k}`. -/
theorem cyclicPrev_of_min'_lt {T : Finset α} (hT : T.Nonempty) {k : α} (hk : T.min' hT < k) :
    cyclicPrev T k =
      (T.filter (fun i ↦ i < k)).max' ⟨T.min' hT, Finset.mem_filter.mpr ⟨T.min'_mem hT, hk⟩⟩ := by
  rw [cyclicPrev_def, dite_eq_left ⟨T.min' hT, Finset.mem_filter.mpr ⟨T.min'_mem hT, hk⟩⟩]

/-- When `k ≤ T.min' hT`, `cyclicPrev T k` wraps around to `T.max' hT`. -/
theorem cyclicPrev_of_le_min' {T : Finset α} (hT : T.Nonempty) {k : α} (hk : k ≤ T.min' hT) :
    cyclicPrev T k = T.max' hT := by
  have h : ¬ (T.filter (fun i ↦ i < k)).Nonempty := by
    rintro ⟨x, hx⟩
    have hx' := Finset.mem_filter.mp hx
    exact absurd (lt_of_lt_of_le hx'.2 (le_trans hk (T.min'_le x hx'.1))) (lt_irrefl x)
  rw [cyclicPrev_def, dite_eq_right h, dite_eq_left hT]

/-- The circular predecessor of `T.min' hT` is `T.max' hT`. -/
@[simp]
theorem cyclicPrev_min' {T : Finset α} (hT : T.Nonempty) :
    cyclicPrev T (T.min' hT) = T.max' hT :=
  cyclicPrev_of_le_min' hT le_rfl

/-- When `T.min' hT < k`, `cyclicPrev T k < k`. -/
theorem cyclicPrev_lt_of_min'_lt {T : Finset α} (hT : T.Nonempty) {k : α} (hk : T.min' hT < k) :
    cyclicPrev T k < k := by
  rw [cyclicPrev_of_min'_lt hT hk]
  exact (Finset.mem_filter.mp ((T.filter (fun i ↦ i < k)).max'_mem _)).2

/-- Any element `i ∈ T` strictly less than `k` bounds `cyclicPrev T k` from below. -/
theorem le_cyclicPrev_of_lt {T : Finset α} {k i : α} (hi : i ∈ T) (hik : i < k) :
    i ≤ cyclicPrev T k := by
  have h : (T.filter (fun j ↦ j < k)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hik⟩⟩
  rw [cyclicPrev_def, dite_eq_left h]
  exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨hi, hik⟩)

/-- When `T` has at least two elements, `cyclicNext T` has no fixed points. -/
theorem cyclicNext_ne_self {T : Finset α} {l : α} (hT : 2 ≤ T.card) : cyclicNext T l ≠ l := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : T.min' hne < T.max' hne := Finset.min'_lt_max'_of_card T hT
  rcases lt_or_ge l (T.max' hne) with h | h
  · exact ne_of_gt (lt_cyclicNext_of_lt_max' hne h)
  · rw [cyclicNext_of_max'_le hne h]
    exact ne_of_lt (lt_of_lt_of_le hlt h)

/-- When `T` has at least two elements, `cyclicPrev T` has no fixed points. -/
theorem cyclicPrev_ne_self {T : Finset α} {k : α} (hT : 2 ≤ T.card) : cyclicPrev T k ≠ k := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : T.min' hne < T.max' hne := Finset.min'_lt_max'_of_card T hT
  rcases lt_or_ge (T.min' hne) k with h | h
  · exact ne_of_lt (cyclicPrev_lt_of_min'_lt hne h)
  · rw [cyclicPrev_of_le_min' hne h]
    exact ne_of_gt (lt_of_le_of_lt h hlt)

/-- On any finite set `T`, `cyclicNext T` is a left inverse to `cyclicPrev T` at elements of `T`. -/
theorem cyclicNext_cyclicPrev {T : Finset α} {k : α} (hk : k ∈ T) :
    cyclicNext T (cyclicPrev T k) = k := by
  have hne : T.Nonempty := ⟨k, hk⟩
  rcases lt_or_ge (T.min' hne) k with hmin | hmin
  · have hp_lt : cyclicPrev T k < k := cyclicPrev_lt_of_min'_lt hne hmin
    have hp_lt_max : cyclicPrev T k < T.max' hne := lt_of_lt_of_le hp_lt (T.le_max' k hk)
    refine le_antisymm (cyclicNext_le_of_lt hk hp_lt) (le_of_not_gt fun hqk ↦ ?_)
    have hq_mem : cyclicNext T (cyclicPrev T k) ∈ T := cyclicNext_mem hne
    have hp_lt_q : cyclicPrev T k < cyclicNext T (cyclicPrev T k) :=
      lt_cyclicNext_of_lt_max' hne hp_lt_max
    exact absurd (le_cyclicPrev_of_lt hq_mem hqk) (not_le_of_gt hp_lt_q)
  · rw [cyclicPrev_of_le_min' hne hmin, cyclicNext_max' hne]
    exact le_antisymm (T.min'_le k hk) hmin

/-- On any finite set `T`, `cyclicPrev T` is a left inverse to `cyclicNext T` at elements of `T`. -/
theorem cyclicPrev_cyclicNext {T : Finset α} {l : α} (hl : l ∈ T) :
    cyclicPrev T (cyclicNext T l) = l := by
  have hne : T.Nonempty := ⟨l, hl⟩
  rcases lt_or_ge l (T.max' hne) with hmax | hmax
  · have hl_lt_q : l < cyclicNext T l := lt_cyclicNext_of_lt_max' hne hmax
    have hmin_lt_q : T.min' hne < cyclicNext T l := lt_of_le_of_lt (T.min'_le l hl) hl_lt_q
    refine le_antisymm (le_of_not_gt fun hlp ↦ ?_) (le_cyclicPrev_of_lt hl hl_lt_q)
    have hp_mem : cyclicPrev T (cyclicNext T l) ∈ T := cyclicPrev_mem hne
    have hp_lt_q : cyclicPrev T (cyclicNext T l) < cyclicNext T l :=
      cyclicPrev_lt_of_min'_lt hne hmin_lt_q
    exact absurd (cyclicNext_le_of_lt hp_mem hlp) (not_le_of_gt hp_lt_q)
  · rw [cyclicNext_of_max'_le hne hmax, cyclicPrev_min' hne]
    exact le_antisymm hmax (T.le_max' l hl)

/-- `cyclicNext T` is injective on `T`. -/
theorem cyclicNext_injOn (T : Finset α) : Set.InjOn (cyclicNext T) ↑T := by
  intro a ha b hb hab
  have ha' : a ∈ T := ha
  have hb' : b ∈ T := hb
  calc
    a = cyclicPrev T (cyclicNext T a) := (cyclicPrev_cyclicNext ha').symm
    _ = cyclicPrev T (cyclicNext T b) := by rw [hab]
    _ = b := cyclicPrev_cyclicNext hb'

/-- `cyclicPrev T` is injective on `T`. -/
theorem cyclicPrev_injOn (T : Finset α) : Set.InjOn (cyclicPrev T) ↑T := by
  intro a ha b hb hab
  have ha' : a ∈ T := ha
  have hb' : b ∈ T := hb
  calc
    a = cyclicNext T (cyclicPrev T a) := (cyclicNext_cyclicPrev ha').symm
    _ = cyclicNext T (cyclicPrev T b) := by rw [hab]
    _ = b := cyclicNext_cyclicPrev hb'

/-- Every element `k ∈ T` has a unique preimage `l ∈ T` under `cyclicNext T`. -/
theorem existsUnique_cyclicNext_eq {T : Finset α} {k : α} (hk : k ∈ T) :
    ∃! l, l ∈ T ∧ cyclicNext T l = k := by
  refine ⟨cyclicPrev T k, ⟨cyclicPrev_mem ⟨k, hk⟩, cyclicNext_cyclicPrev hk⟩, ?_⟩
  rintro l ⟨hl, hlk⟩
  exact cyclicNext_injOn T hl (cyclicPrev_mem ⟨k, hk⟩) (hlk.trans (cyclicNext_cyclicPrev hk).symm)

/-- When `2 ≤ T.card` and `k ∈ T`, erasing `cyclicNext T k` from `T` preserves `k`. -/
theorem mem_erase_cyclicNext_of_card_ge_two {T : Finset α} {k : α} (hT : 2 ≤ T.card)
    (hk : k ∈ T) : k ∈ T.erase (cyclicNext T k) :=
  Finset.mem_erase.mpr ⟨(cyclicNext_ne_self hT).symm, hk⟩

/-- Concrete circular shift evaluation on `{1, 2, 3}` in `ℕ`. -/
theorem cyclicNext_one_two_three :
    cyclicNext ({1, 2, 3} : Finset ℕ) 1 = 2 ∧
      cyclicNext ({1, 2, 3} : Finset ℕ) 2 = 3 ∧
      cyclicNext ({1, 2, 3} : Finset ℕ) 3 = 1 := by
  decide

end CyclicShift

/-! ### 2. Combinatorial binomial identities -/

section BinomialIdentities

/-- Pascal identity for shifted binomial coefficients:
`(t + L - 2).choose (t - 1) + (t + L - 2).choose t = (t + L - 1).choose t` for `1 ≤ t`, `1 ≤ L`.
-/
theorem choose_add_sub_two_add {t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) :
    (t + L - 2).choose (t - 1) + (t + L - 2).choose t = (t + L - 1).choose t := by
  have h1 : t + L - 2 + 1 = t + L - 1 := by omega
  have h2 : t - 1 + 1 = t := by omega
  calc
    (t + L - 2).choose (t - 1) + (t + L - 2).choose t
      = (t + L - 2).choose (t - 1) + (t + L - 2).choose (t - 1 + 1) := by rw [h2]
    _ = (t + L - 2 + 1).choose (t - 1 + 1) := (Nat.choose_succ_succ (t + L - 2) (t - 1)).symm
    _ = (t + L - 1).choose t := by rw [h1, h2]

/-- Pascal identity for consecutive subset sizes:
`(t + L - 1).choose t + (t + L - 1).choose (t + 1) = (t + L).choose (t + 1)` when `1 ≤ L`. -/
theorem choose_sub_one_add_succ {t L : ℕ} (hL : 1 ≤ L) :
    (t + L - 1).choose t + (t + L - 1).choose (t + 1) = (t + L).choose (t + 1) := by
  have h : t + L - 1 + 1 = t + L := by omega
  calc
    (t + L - 1).choose t + (t + L - 1).choose (t + 1)
      = (t + L - 1 + 1).choose (t + 1) := (Nat.choose_succ_succ (t + L - 1) t).symm
    _ = (t + L).choose (t + 1) := by rw [h]

/-- Binomial absorption identity `K * (K - 1).choose (t - 1) = t * K.choose t` when `1 ≤ t` and
`t ≤ K`. -/
theorem mul_choose_sub_eq {K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) :
    K * (K - 1).choose (t - 1) = t * K.choose t := by
  have hK : K - 1 + 1 = K := by omega
  have ht' : t - 1 + 1 = t := by omega
  calc
    K * (K - 1).choose (t - 1)
      = (K - 1 + 1) * (K - 1).choose (t - 1) := by rw [hK]
    _ = (K - 1 + 1).choose (t - 1 + 1) * (t - 1 + 1) :=
      Nat.add_one_mul_choose_eq (K - 1) (t - 1)
    _ = t * K.choose t := by rw [hK, ht', Nat.mul_comm]

/-- Subpacket delivery plus local cache count equals total subpackets per file:
`(t + L - 1).choose t * (K - 1).choose (t + L - 1) + (K - 1).choose (t - 1) *
(K - t - 1).choose (L - 1) = K.choose t * (K - t - 1).choose (L - 1)` for `1 ≤ t`, `1 ≤ L`, and
`t + L ≤ K`. -/
theorem choose_subpacket_mul_stages {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    (t + L - 1).choose t * (K - 1).choose (t + L - 1) +
        (K - 1).choose (t - 1) * (K - t - 1).choose (L - 1) =
      K.choose t * (K - t - 1).choose (L - 1) := by
  have h1 : t ≤ t + L - 1 := by omega
  have h2 : K - 1 - t = K - t - 1 := by omega
  have h3 : t + L - 1 - t = L - 1 := by omega
  have h4 : K - 1 + 1 = K := by omega
  have h5 : t - 1 + 1 = t := by omega
  have hmul :
      (t + L - 1).choose t * (K - 1).choose (t + L - 1) =
        (K - 1).choose t * (K - t - 1).choose (L - 1) := by
    rw [Nat.mul_comm, Nat.choose_mul h1, h2, h3]
  rw [hmul, ← Nat.add_mul, Nat.add_comm ((K - 1).choose t)]
  have hpas : (K - 1).choose (t - 1) + (K - 1).choose t = K.choose t := by
    calc
      (K - 1).choose (t - 1) + (K - 1).choose t
        = (K - 1).choose (t - 1) + (K - 1).choose (t - 1 + 1) := by rw [h5]
      _ = (K - 1 + 1).choose (t - 1 + 1) := (Nat.choose_succ_succ (K - 1) (t - 1)).symm
      _ = K.choose t := by rw [h4, h5]
  rw [hpas]

/-- Cross-multiplied normalized delivery time identity:
`(K - t) * K.choose t * (K - t - 1).choose (L - 1) = (t + L) * K.choose (t + L) *
(t + L - 1).choose t` when `1 ≤ t`, `1 ≤ L`, and `t + L ≤ K`. -/
theorem choose_add_mul_subpacket_eq_sub_mul {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L)
    (hKL : t + L ≤ K) :
    (K - t) * K.choose t * (K - t - 1).choose (L - 1) =
      (t + L) * K.choose (t + L) * (t + L - 1).choose t := by
  have hLK : L ≤ K - t := by omega
  have hsub : (K - t) * (K - t - 1).choose (L - 1) = L * (K - t).choose L :=
    mul_choose_sub_eq hL hLK
  have hmul : K.choose (t + L) * (t + L).choose t = K.choose t * (K - t).choose L := by
    simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := K) (k := t + L) (s := t) (by omega)
  have hsucc : (t + L - 1).choose t * (t + L) = (t + L).choose t * L := by
    have h1 : t + L - 1 + 1 = t + L := by omega
    have h2 : t + L - t = L := by omega
    simpa [h1, h2] using Nat.choose_mul_succ_eq (t + L - 1) t
  calc
    (K - t) * K.choose t * (K - t - 1).choose (L - 1)
      = K.choose t * ((K - t) * (K - t - 1).choose (L - 1)) := by
        rw [Nat.mul_comm (K - t) (K.choose t), Nat.mul_assoc]
    _ = K.choose t * (L * (K - t).choose L) := by rw [hsub]
    _ = L * (K.choose t * (K - t).choose L) := by rw [Nat.mul_left_comm]
    _ = L * (K.choose (t + L) * (t + L).choose t) := by rw [hmul]
    _ = K.choose (t + L) * ((t + L).choose t * L) := by rw [Nat.mul_left_comm, Nat.mul_comm L]
    _ = K.choose (t + L) * ((t + L - 1).choose t * (t + L)) := by rw [hsucc]
    _ = (t + L) * K.choose (t + L) * (t + L - 1).choose t := by
      rw [Nat.mul_comm _ (t + L), ← Nat.mul_assoc, Nat.mul_comm (K.choose (t + L)) (t + L)]

end BinomialIdentities

/-! ### 3. Stage-to-subpacket schedule bijection -/

section StageSchedule

/-- Equivalence between stages `U` of size `t + L` containing `insert k P` and `(L - 1)`-element
extensions `E ⊆ univ \ insert k P`. -/
def stageSupersetEquivExt (K t L : ℕ) (hL : 1 ≤ L) (k : Fin K) (P : Finset (Fin K))
    (hkP : k ∉ P) (hP : P.card = t) :
    { U : Finset (Fin K) // U.card = t + L ∧ insert k P ⊆ U } ≃
      { E : Finset (Fin K) // E ⊆ Finset.univ \ insert k P ∧ E.card = L - 1 } where
  toFun U := ⟨U.1 \ insert k P, by
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U.1) (Finset.Subset.refl _), ?_⟩
    rw [Finset.card_sdiff_of_subset U.2.2, U.2.1, Finset.card_insert_of_notMem hkP, hP]
    omega⟩
  invFun E := ⟨insert k P ∪ E.1, by
    have hdisj : Disjoint (insert k P) E.1 :=
      disjoint_sdiff_self_right.mono_right E.2.1
    refine ⟨?_, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hkP, hP, E.2.2]
    omega⟩
  left_inv U := Subtype.ext (Finset.union_sdiff_of_subset U.2.2)
  right_inv E := by
    apply Subtype.ext
    have hdisj : Disjoint (insert k P) E.1 :=
      disjoint_sdiff_self_right.mono_right E.2.1
    exact Finset.union_sdiff_cancel_left hdisj

/-- Forward action of `stageSupersetEquivExt` on underlying sets. -/
@[simp]
theorem stageSupersetEquivExt_apply {K t L : ℕ} {hL : 1 ≤ L} {k : Fin K}
    {P : Finset (Fin K)} {hkP : k ∉ P} {hP : P.card = t}
    (U : { U : Finset (Fin K) // U.card = t + L ∧ insert k P ⊆ U }) :
    (stageSupersetEquivExt K t L hL k P hkP hP U).1 = U.1 \ insert k P := by
  rfl

/-- Inverse action of `stageSupersetEquivExt` on underlying sets. -/
@[simp]
theorem stageSupersetEquivExt_symm_apply {K t L : ℕ} {hL : 1 ≤ L} {k : Fin K}
    {P : Finset (Fin K)} {hkP : k ∉ P} {hP : P.card = t}
    (E : { E : Finset (Fin K) // E ⊆ Finset.univ \ insert k P ∧ E.card = L - 1 }) :
    ((stageSupersetEquivExt K t L hL k P hkP hP).symm E).1 = insert k P ∪ E.1 := by
  rfl

/-- Exact count of stages `U` of size `t + L` containing `insert k P`: `(K - t - 1).choose (L - 1)`.
-/
theorem card_stageSupersets {K t L : ℕ} (hL : 1 ≤ L) {k : Fin K} {P : Finset (Fin K)}
    (hkP : k ∉ P) (hP : P.card = t) :
    Fintype.card { U : Finset (Fin K) // U.card = t + L ∧ insert k P ⊆ U } =
      (K - t - 1).choose (L - 1) := by
  classical
  rw [Fintype.card_congr (stageSupersetEquivExt K t L hL k P hkP hP)]
  let e :
      { E : Finset (Fin K) // E ⊆ Finset.univ \ insert k P ∧ E.card = L - 1 } ≃
        { E : Finset (Fin K) // E ∈ (Finset.univ \ insert k P).powersetCard (L - 1) } :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powersetCard.symm
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
    Finset.card_insert_of_notMem hkP, hP, Nat.sub_add_eq]

/-- Bijection between stages `U` delivering packet `P` to user `k` and subpacket indices
`Fin ((K - t - 1).choose (L - 1))`. -/
noncomputable def qScheduleEquiv (K t L : ℕ) (hL : 1 ≤ L) (k : Fin K) (P : Finset (Fin K))
    (hkP : k ∉ P) (hP : P.card = t) :
    { U : Finset (Fin K) // U.card = t + L ∧ insert k P ⊆ U } ≃
      Fin ((K - t - 1).choose (L - 1)) :=
  Fintype.equivFinOfCardEq (card_stageSupersets hL hkP hP)

/-- Totalized subpacket schedule index in `Fin ((K - t - 1).choose (L - 1))` assigned to stage `U`
for packet `P` requested by user `k` (assuming `1 ≤ L` and `t + L ≤ K`); defaults to `0` when
`(k, P, U)` does not satisfy `k ∉ P`, `P.card = t`, `U.card = t + L`, and `insert k P ⊆ U`. -/
noncomputable def qSchedule (K t L : ℕ) (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (k : Fin K) (P U : Finset (Fin K)) : Fin ((K - t - 1).choose (L - 1)) := by
  classical
  exact
    if h : k ∉ P ∧ P.card = t ∧ U.card = t + L ∧ insert k P ⊆ U then
      qScheduleEquiv K t L hL k P h.1 h.2.1 ⟨U, h.2.2⟩
    else
      ⟨0, Nat.choose_pos (by omega)⟩

/-- On valid `(k, P, U)`, `qSchedule` agrees with `qScheduleEquiv`. -/
theorem qSchedule_apply {K t L : ℕ} {hL : 1 ≤ L} {hKL : t + L ≤ K}
    {k : Fin K} {P U : Finset (Fin K)} (hkP : k ∉ P) (hP : P.card = t) (hU : U.card = t + L)
    (hsub : insert k P ⊆ U) :
    qSchedule K t L hL hKL k P U = qScheduleEquiv K t L hL k P hkP hP ⟨U, hU, hsub⟩ := by
  classical
  rw [qSchedule, dite_eq_left ⟨hkP, hP, hU, hsub⟩]

/-- Evaluating `qSchedule` at the stage selected by `(qScheduleEquiv ...).symm q` returns `q`. -/
@[simp]
theorem qSchedule_qScheduleEquiv_symm {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {k : Fin K} {P : Finset (Fin K)} (hkP : k ∉ P) (hP : P.card = t)
    (q : Fin ((K - t - 1).choose (L - 1))) :
    qSchedule K t L hL hKL k P ((qScheduleEquiv K t L hL k P hkP hP).symm q).1 = q := by
  let U := (qScheduleEquiv K t L hL k P hkP hP).symm q
  rw [qSchedule_apply hkP hP U.2.1 U.2.2]
  exact (qScheduleEquiv K t L hL k P hkP hP).apply_symm_apply q

/-- For fixed valid `(k, P)`, `qSchedule` is a bijection on stages `U` of size `t + L`
containing `insert k P`, ensuring distinct stages receive distinct subpacket indices. -/
theorem qSchedule_bijective {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {k : Fin K} {P : Finset (Fin K)} (hkP : k ∉ P) (hP : P.card = t) :
    Function.Bijective
      (fun U : { U : Finset (Fin K) // U.card = t + L ∧ insert k P ⊆ U } ↦
        qSchedule K t L hL hKL k P U.1) := by
  have heq :
      (fun U : { U : Finset (Fin K) // U.card = t + L ∧ insert k P ⊆ U } ↦
        qSchedule K t L hL hKL k P U.1) =
        qScheduleEquiv K t L hL k P hkP hP := by
    funext U
    exact qSchedule_apply hkP hP U.2.1 U.2.2
  rw [heq]
  exact (qScheduleEquiv K t L hL k P hkP hP).bijective

/-- Injectivity of `qSchedule` on the set of valid stages `U` for `(k, P)`. -/
theorem qSchedule_injOn {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {k : Fin K} {P : Finset (Fin K)} (hkP : k ∉ P) (hP : P.card = t) :
    Set.InjOn (qSchedule K t L hL hKL k P)
      { U : Finset (Fin K) | U.card = t + L ∧ insert k P ⊆ U } := by
  intro U₁ hU₁ U₂ hU₂ hEq
  have hinj := (qSchedule_bijective hL hKL hkP hP).injective
  exact congrArg Subtype.val (hinj (a₁ := ⟨U₁, hU₁⟩) (a₂ := ⟨U₂, hU₂⟩) hEq)

end StageSchedule

end Papers.arxiv_2402_00465
