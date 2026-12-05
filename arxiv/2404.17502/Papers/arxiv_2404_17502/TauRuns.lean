module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17502.Duval
public import Papers.arxiv_2404_17502.PartitionSet
public import Papers.arxiv_2404_17502.Strings
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# τ-Runs, Overlap Bounds, and Computation from τ-Partitioning Sets

Formalizes Definition 3.4, Fact 3.5, and Lemma 3.6 from Section 3 of Gabriel Bathie,
Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal Pattern Matching in Small Space
and Applications* (`arXiv:2404.17502`, CPM 2024):

* **Definition 3.4**: `IsTauRun`, `TauRun`, `lyndonRoot`, and
  `firstLyndonOcc` (`firstLyndonOcc_spec`).
* **Fact 3.5**: two distinct `τ`-runs overlap by at most `τ / 2`
  positions (`tauRun_overlap_le`), the number of `τ`-runs is at most `2 * |S| / (5 * τ)`
  (`card_tauRuns_le`), and the total length of all `τ`-runs is at most `2 * |S|`
  (`sum_tauRun_lengths_le`).
* **Lemma 3.6**: natural injection from `τ`-runs to maximal
  `P`-free gaps of length `> τ` (`tauRun_injective_maximal_gap`) and constructive computation of
  all `τ`-runs with Lyndon roots and first occurrences (`computeTauRuns`, `computeTauRuns_spec`).
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section TauRuns

variable {α : Type u}

/-- **Definition 3.4 (`\label{def:tau-runs}`, `τ`-run)**:
a half-open fragment `S[l .. r)` is a `τ`-run iff `|F| > 3τ`, `per(F) ≤ τ / 4`, and `F` cannot
be extended by one character in either direction without its period changing. -/
@[expose] def IsTauRun [DecidableEq α] (S : List α) (τ l r : ℕ) : Prop :=
  l < r ∧ r ≤ S.length ∧ 3 * τ < r - l ∧ 4 * minPeriod (slice S l r) ≤ τ ∧
    (0 < l → minPeriod (slice S (l - 1) r) ≠ minPeriod (slice S l r)) ∧
    (r < S.length → minPeriod (slice S l (r + 1)) ≠ minPeriod (slice S l r))

/-- Bundled endpoints of a fragment `(l, r)` representing a `τ`-run of `S`. -/
@[ext]
structure TauRun where
  /-- Left endpoint (inclusive, 0-based). -/
  l : ℕ
  /-- Right endpoint (exclusive, 0-based). -/
  r : ℕ
  deriving DecidableEq, Repr

/-- Length of a `τ`-run. -/
@[expose] def TauRun.len (R : TauRun) : ℕ := R.r - R.l

/-- The Lyndon root of a fragment `S[l .. r)`: the lexicographically smallest rotation of
`S[l .. l + per(S[l .. r)))` (Definition 3.4, line 353). -/
noncomputable def lyndonRoot [LinearOrder α] (S : List α) (l r : ℕ) : List α :=
  minRotation (slice S l (l + minPeriod (slice S l r)))

/-- Defining equation for `lyndonRoot` in terms of `minRotation`. -/
theorem lyndonRoot_eq_minRotation [LinearOrder α] (S : List α) (l r : ℕ) :
    lyndonRoot S l r = minRotation (slice S l (l + minPeriod (slice S l r))) := by
  rfl

/-- Starting position (in `S`) of the first occurrence of the Lyndon root inside `S[l .. r)`,
computed in `O(per)` time and `O(1)` space via `duvalMinRotation` (Lemma 3.6, line 373). -/
noncomputable def firstLyndonOcc [LinearOrder α] (S : List α) (l r : ℕ) : ℕ :=
  l + (duvalMinRotation (slice S l (l + minPeriod (slice S l r)))).1

/-- `firstLyndonOcc S l r` is indeed an occurrence of `lyndonRoot S l r` inside `S[l .. r)`
starting within the first `per(S[l .. r))` positions. -/
theorem firstLyndonOcc_spec [LinearOrder α] {S : List α} {τ l r : ℕ}
    (hrun : IsTauRun S τ l r) :
    l ≤ firstLyndonOcc S l r ∧
    firstLyndonOcc S l r < l + minPeriod (slice S l r) ∧
    OccursAt (lyndonRoot S l r) S (firstLyndonOcc S l r) := by
  obtain ⟨hlr, hr, hlen, hper, _, _⟩ := hrun
  have hne : slice S l r ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hr, List.length_nil] at this; omega
  let p := minPeriod (slice S l r)
  have hp_pos : 0 < p := minPeriod_pos hne
  have hp_per : IsPeriod (slice S l r) p := isPeriod_minPeriod hne
  have h2p : l + 2 * p ≤ r := by omega
  let w := slice S l (l + p)
  have hw_len : w.length = p := by rw [slice_length S (by omega)]; omega
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hidx_lt, hrot, _⟩ := duvalMinRotation_spec hw_ne
  let idx := (duvalMinRotation w).1
  refine ⟨Nat.le_add_right _ _, by rw [firstLyndonOcc]; change l + idx < l + p; omega, ?_⟩
  rw [firstLyndonOcc, lyndonRoot]
  change OccursAt (minRotation w) S (l + idx)
  rw [← hrot, rotate_eq_slice_append w (le_of_lt hidx_lt)]
  have hww : w ++ w = slice S l (l + 2 * p) := by
    have h2 : slice S (l + p) (l + 2 * p) = w := by
      apply slice_eq_of_getElem? (by omega)
      intro k hk
      have h := hp_per.2 k (by rw [slice_length S hr]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
      have : l + (k + p) = l + p + k := by omega
      rw [this] at h
      exact h.symm
    calc w ++ w = slice S l (l + p) ++ slice S (l + p) (l + 2 * p) := by rw [h2]
      _ = slice S l (l + 2 * p) := slice_append_slice S (by omega) (by omega)
  rw [hww, slice_slice S (by omega), hw_len]
  refine ⟨by rw [slice_length S (by omega)]; omega, ?_⟩
  rw [slice_length S (by omega)]
  have : l + idx + (l + (idx + p) - (l + idx)) = l + (idx + p) := by omega
  rw [this]

/-- **Fact 3.5 part 1 (`\label{fact:runs_overlap}`, overlap bound)**:
any two distinct `τ`-runs overlap by at most `τ / 2` positions. -/
theorem tauRun_overlap_le [DecidableEq α] {S : List α} {τ l₁ r₁ l₂ r₂ : ℕ}
    (h₁ : IsTauRun S τ l₁ r₁) (h₂ : IsTauRun S τ l₂ r₂)
    (hne : (l₁, r₁) ≠ (l₂, r₂)) :
    min r₁ r₂ - max l₁ l₂ ≤ τ / 2 := by
  by_contra hgt
  obtain ⟨hlr₁, hr₁, hlen₁, hper₁, hml₁, hmr₁⟩ := h₁
  obtain ⟨hlr₂, hr₂, hlen₂, hper₂, hml₂, hmr₂⟩ := h₂
  have hne₁ : slice S l₁ r₁ ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hr₁, List.length_nil] at this; omega
  have hne₂ : slice S l₂ r₂ ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hr₂, List.length_nil] at this; omega
  let p₁ := minPeriod (slice S l₁ r₁)
  let p₂ := minPeriod (slice S l₂ r₂)
  have hp₁ : IsPeriod (slice S l₁ r₁) p₁ := isPeriod_minPeriod hne₁
  have hp₂ : IsPeriod (slice S l₂ r₂) p₂ := isPeriod_minPeriod hne₂
  have hov : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ min r₁ r₂ - max l₁ l₂ := by
    have := Nat.gcd_pos_of_pos_left p₂ hp₁.1
    omega
  have hunion := fine_wilf_overlap hr₁ hr₂ hp₁ hp₂ hov
  let d := Nat.gcd p₁ p₂
  have hd_le₁ : d ≤ p₁ := Nat.gcd_le_left p₂ hp₁.1
  have hd_le₂ : d ≤ p₂ := Nat.gcd_le_right p₁ hp₂.1
  have hsub₁ : slice S l₁ r₁ =
      slice (slice S (min l₁ l₂) (max r₁ r₂)) (l₁ - min l₁ l₂) (r₁ - min l₁ l₂) := by
    rw [slice_slice S (by omega)]; congr 1 <;> omega
  have hp₁_le_d : p₁ ≤ d := minPeriod_le_of_isPeriod (by
    rw [hsub₁]; exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega))
  have hsub₂ : slice S l₂ r₂ =
      slice (slice S (min l₁ l₂) (max r₁ r₂)) (l₂ - min l₁ l₂) (r₂ - min l₁ l₂) := by
    rw [slice_slice S (by omega)]; congr 1 <;> omega
  have hp₂_le_d : p₂ ≤ d := minPeriod_le_of_isPeriod (by
    rw [hsub₂]; exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega))
  have hp_eq : p₁ = d ∧ p₂ = d := ⟨le_antisymm hp₁_le_d hd_le₁, le_antisymm hp₂_le_d hd_le₂⟩
  have hmin_eq_l₁ : min l₁ l₂ = l₁ := by
    by_contra hlt
    have hl₂_lt : l₂ < l₁ := by omega
    have hsub_ext : slice S (l₁ - 1) r₁ =
        slice (slice S (min l₁ l₂) (max r₁ r₂)) (l₁ - 1 - min l₁ l₂) (r₁ - min l₁ l₂) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    have hper_ext : IsPeriod (slice S (l₁ - 1) r₁) p₁ := by
      rw [hsub_ext, hp_eq.1]
      exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
    have hle_ext : minPeriod (slice S (l₁ - 1) r₁) ≤ p₁ := minPeriod_le_of_isPeriod hper_ext
    have hge_ext : p₁ ≤ minPeriod (slice S (l₁ - 1) r₁) := by
      have hsub' : slice S l₁ r₁ = slice (slice S (l₁ - 1) r₁) 1 (1 + (r₁ - l₁)) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      rw [show p₁ = minPeriod (slice S l₁ r₁) from rfl, hsub']
      exact minPeriod_slice_le (by rw [slice_length S hr₁]; omega)
    exact hml₁ (by omega) (le_antisymm hle_ext hge_ext)
  have hmin_eq_l₂ : min l₁ l₂ = l₂ := by
    by_contra hlt
    have hl₁_lt : l₁ < l₂ := by omega
    have hsub_ext : slice S (l₂ - 1) r₂ =
        slice (slice S (min l₁ l₂) (max r₁ r₂)) (l₂ - 1 - min l₁ l₂) (r₂ - min l₁ l₂) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    have hper_ext : IsPeriod (slice S (l₂ - 1) r₂) p₂ := by
      rw [hsub_ext, hp_eq.2]
      exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
    have hle_ext : minPeriod (slice S (l₂ - 1) r₂) ≤ p₂ := minPeriod_le_of_isPeriod hper_ext
    have hge_ext : p₂ ≤ minPeriod (slice S (l₂ - 1) r₂) := by
      have hsub' : slice S l₂ r₂ = slice (slice S (l₂ - 1) r₂) 1 (1 + (r₂ - l₂)) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      rw [show p₂ = minPeriod (slice S l₂ r₂) from rfl, hsub']
      exact minPeriod_slice_le (by rw [slice_length S hr₂]; omega)
    exact hml₂ (by omega) (le_antisymm hle_ext hge_ext)
  have hmax_eq_r₁ : max r₁ r₂ = r₁ := by
    by_contra hlt
    have hr₁_lt : r₁ < r₂ := by omega
    have hsub_ext : slice S l₁ (r₁ + 1) =
        slice (slice S (min l₁ l₂) (max r₁ r₂)) (l₁ - min l₁ l₂) (r₁ + 1 - min l₁ l₂) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    have hper_ext : IsPeriod (slice S l₁ (r₁ + 1)) p₁ := by
      rw [hsub_ext, hp_eq.1]
      exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
    have hle_ext : minPeriod (slice S l₁ (r₁ + 1)) ≤ p₁ := minPeriod_le_of_isPeriod hper_ext
    have hge_ext : p₁ ≤ minPeriod (slice S l₁ (r₁ + 1)) := by
      have hsub' : slice S l₁ r₁ = slice (slice S l₁ (r₁ + 1)) 0 (r₁ - l₁) := by
        rw [slice_slice S (by omega)]; simp only [Nat.add_zero]; congr 1; omega
      rw [show p₁ = minPeriod (slice S l₁ r₁) from rfl, hsub']
      exact minPeriod_slice_le (by rw [slice_length S (by omega)]; omega)
    exact hmr₁ (by omega) (le_antisymm hle_ext hge_ext)
  have hmax_eq_r₂ : max r₁ r₂ = r₂ := by
    by_contra hlt
    have hr₂_lt : r₂ < r₁ := by omega
    have hsub_ext : slice S l₂ (r₂ + 1) =
        slice (slice S (min l₁ l₂) (max r₁ r₂)) (l₂ - min l₁ l₂) (r₂ + 1 - min l₁ l₂) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    have hper_ext : IsPeriod (slice S l₂ (r₂ + 1)) p₂ := by
      rw [hsub_ext, hp_eq.2]
      exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
    have hle_ext : minPeriod (slice S l₂ (r₂ + 1)) ≤ p₂ := minPeriod_le_of_isPeriod hper_ext
    have hge_ext : p₂ ≤ minPeriod (slice S l₂ (r₂ + 1)) := by
      have hsub' : slice S l₂ r₂ = slice (slice S l₂ (r₂ + 1)) 0 (r₂ - l₂) := by
        rw [slice_slice S (by omega)]; simp only [Nat.add_zero]; congr 1; omega
      rw [show p₂ = minPeriod (slice S l₂ r₂) from rfl, hsub']
      exact minPeriod_slice_le (by rw [slice_length S (by omega)]; omega)
    exact hmr₂ (by omega) (le_antisymm hle_ext hge_ext)
  exact hne (Prod.ext (hmin_eq_l₁.symm.trans hmin_eq_l₂) (hmax_eq_r₁.symm.trans hmax_eq_r₂))

/-- Distinct `τ`-runs have distinct left endpoints separated by more than `5 * τ / 2`. -/
theorem tauRun_left_sep [DecidableEq α] {S : List α} {τ l₁ r₁ l₂ r₂ : ℕ}
    (h₁ : IsTauRun S τ l₁ r₁) (h₂ : IsTauRun S τ l₂ r₂)
    (hne : (l₁, r₁) ≠ (l₂, r₂)) (hl : l₁ ≤ l₂) :
    l₁ + 3 * τ - τ / 2 < l₂ := by
  have hov := tauRun_overlap_le h₁ h₂ hne
  have hlen₁ := h₁.2.2.1
  have hlen₂ := h₂.2.2.1
  omega

/-- Finite set of all `τ`-runs of `S`. -/
noncomputable def tauRunsFinset [DecidableEq α] (S : List α) (τ : ℕ) : Finset TauRun := by
  classical
  exact ((Finset.range (S.length + 1) ×ˢ Finset.range (S.length + 1)).filter
    fun p => IsTauRun S τ p.1 p.2).image fun p => ⟨p.1, p.2⟩

/-- Membership characterization for `tauRunsFinset`. -/
theorem mem_tauRunsFinset_iff [DecidableEq α] {S : List α} {τ : ℕ} {R : TauRun} :
    R ∈ tauRunsFinset S τ ↔ IsTauRun S τ R.l R.r := by
  classical
  simp only [tauRunsFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨l, r⟩, ⟨_, hrun⟩, hR⟩
    cases hR
    exact hrun
  · intro hrun
    refine ⟨(R.l, R.r), ⟨⟨by have := hrun.1; have := hrun.2.1; omega,
      by have := hrun.2.1; omega⟩, hrun⟩, rfl⟩

/-- **Fact 3.5 part 2 (`\label{fact:runs_overlap}`, count bound)**:
the number of `τ`-runs in a string of length `n` is `O(n / τ)`, specifically at most
`2 * n / (5 * τ)` (for `τ ≥ 1`). -/
theorem card_tauRuns_le [DecidableEq α] (S : List α) {τ : ℕ} (hτ : 1 ≤ τ) :
    (tauRunsFinset S τ).card ≤ 2 * S.length / (5 * τ) := by
  classical
  let R := tauRunsFinset S τ
  let core : TauRun → Finset ℕ := fun x => Finset.Ico x.l (x.r - τ / 2)
  have hcore_card : ∀ x ∈ R, 5 * τ / 2 + 1 ≤ (core x).card := by
    intro x hx
    have hrun := mem_tauRunsFinset_iff.mp hx
    have := hrun.2.2.1
    simp only [core, Nat.card_Ico]
    omega
  have hcore_sub : ∀ x ∈ R, core x ⊆ Finset.range S.length := by
    intro x hx pos hpos
    have hrun := mem_tauRunsFinset_iff.mp hx
    rw [Finset.mem_Ico] at hpos
    rw [Finset.mem_range]
    have := hrun.2.1
    omega
  have hcore_disj : Set.PairwiseDisjoint (R : Set TauRun) core := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pos hpx hpy
    have hrx := mem_tauRunsFinset_iff.mp hx
    have hry := mem_tauRunsFinset_iff.mp hy
    have hne : (x.l, x.r) ≠ (y.l, y.r) := fun h =>
      hxy (TauRun.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hov := tauRun_overlap_le hrx hry hne
    rw [Finset.mem_Ico] at hpx hpy
    omega
  have hsum_le : ∑ x ∈ R, (core x).card ≤ S.length := by
    rw [← Finset.card_biUnion hcore_disj]
    calc (R.biUnion core).card ≤ (Finset.range S.length).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr hcore_sub)
      _ = S.length := Finset.card_range S.length
  have hmul : R.card * (5 * τ) ≤ 2 * S.length := by
    have h1 : R.card * (5 * τ / 2 + 1) ≤ ∑ x ∈ R, (core x).card := by
      calc R.card * (5 * τ / 2 + 1) = ∑ _x ∈ R, (5 * τ / 2 + 1) := by
            simp [Finset.sum_const]
        _ ≤ ∑ x ∈ R, (core x).card := Finset.sum_le_sum hcore_card
    have h2 : 5 * τ ≤ 2 * (5 * τ / 2 + 1) := by omega
    calc R.card * (5 * τ) ≤ R.card * (2 * (5 * τ / 2 + 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 * (R.card * (5 * τ / 2 + 1)) := by ring
      _ ≤ 2 * S.length := Nat.mul_le_mul_left 2 (h1.trans hsum_le)
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

/-- Total length of all `τ`-runs in `S` is at most `2 * |S|` (used in Lemma 3.6, line 374). -/
theorem sum_tauRun_lengths_le [DecidableEq α] (S : List α) {τ : ℕ} (hτ : 1 ≤ τ) :
    ∑ x ∈ tauRunsFinset S τ, x.len ≤ 2 * S.length := by
  classical
  let R := tauRunsFinset S τ
  have hdeg : ∀ pos ∈ Finset.range S.length,
      (R.filter fun x => pos ∈ Finset.Ico x.l x.r).card ≤ 2 := by
    intro pos _
    by_contra hgt
    push Not at hgt
    let A := R.filter fun x => pos ∈ Finset.Ico x.l x.r
    have hcard3 : 3 ≤ A.card := hgt
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have hcard2 : 2 ≤ (A.erase x₁).card := by
      rw [Finset.card_erase_of_mem hx₁]; omega
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (show 0 < (A.erase x₁).card by omega)
    have hcard1 : 1 ≤ ((A.erase x₁).erase x₂).card := by
      rw [Finset.card_erase_of_mem hx₂]; omega
    obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp (show 0 < ((A.erase x₁).erase x₂).card by omega)
    have hne12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂).1.symm
    have hne13 : x₁ ≠ x₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1.symm
    have hne23 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₃).1.symm
    have hx₂A : x₂ ∈ A := (Finset.mem_erase.mp hx₂).2
    have hx₃A : x₃ ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
    have htriple : ∀ (a b c : TauRun), a ∈ A → b ∈ A → c ∈ A →
        a ≠ b → b ≠ c → a ≠ c → a.l ≤ b.l → b.l ≤ c.l → False := by
      intro a b c ha hb hc hab hbc hac hlab hlbc
      have hra := mem_tauRunsFinset_iff.mp (Finset.mem_filter.mp ha).1
      have hrb := mem_tauRunsFinset_iff.mp (Finset.mem_filter.mp hb).1
      have hrc := mem_tauRunsFinset_iff.mp (Finset.mem_filter.mp hc).1
      have hpa := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).2
      have hpb := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).2
      have hpc := Finset.mem_Ico.mp (Finset.mem_filter.mp hc).2
      have hne_ab : (a.l, a.r) ≠ (b.l, b.r) := fun h =>
        hab (TauRun.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      have hne_bc : (b.l, b.r) ≠ (c.l, c.r) := fun h =>
        hbc (TauRun.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      have hov_ab := tauRun_overlap_le hra hrb hne_ab
      have hov_bc := tauRun_overlap_le hrb hrc hne_bc
      have hlen_b := hrb.2.2.1
      have hlen_c := hrc.2.2.1
      omega
    rcases le_total x₁.l x₂.l with h12 | h21
    · rcases le_total x₂.l x₃.l with h23 | h32
      · exact htriple x₁ x₂ x₃ hx₁ hx₂A hx₃A hne12 hne23 hne13 h12 h23
      · rcases le_total x₁.l x₃.l with h13 | h31
        · exact htriple x₁ x₃ x₂ hx₁ hx₃A hx₂A hne13 hne23.symm hne12 h13 h32
        · exact htriple x₃ x₁ x₂ hx₃A hx₁ hx₂A hne13.symm hne12 hne23.symm h31 h12
    · rcases le_total x₁.l x₃.l with h13 | h31
      · exact htriple x₂ x₁ x₃ hx₂A hx₁ hx₃A hne12.symm hne13 hne23 h21 h13
      · rcases le_total x₂.l x₃.l with h23 | h32
        · exact htriple x₂ x₃ x₁ hx₂A hx₃A hx₁ hne23 hne13.symm hne12.symm h23 h31
        · exact htriple x₃ x₂ x₁ hx₃A hx₂A hx₁ hne23.symm hne12.symm hne13.symm h32 h21
  have hsum_eq : ∑ x ∈ R, x.len =
      ∑ pos ∈ Finset.range S.length, (R.filter fun x => pos ∈ Finset.Ico x.l x.r).card := by
    have h1 : ∀ x ∈ R, x.len = ∑ pos ∈ Finset.range S.length,
        if pos ∈ Finset.Ico x.l x.r then 1 else 0 := by
      intro x hx
      have hrx := mem_tauRunsFinset_iff.mp hx
      have hsub : Finset.Ico x.l x.r ⊆ Finset.range S.length := by
        intro pos hpos
        rw [Finset.mem_Ico] at hpos; rw [Finset.mem_range]; have := hrx.2.1; omega
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Nat.card_Ico]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun pos _ => ?_
    rw [Finset.card_filter]
  rw [hsum_eq]
  calc ∑ pos ∈ Finset.range S.length, (R.filter fun x => pos ∈ Finset.Ico x.l x.r).card
      ≤ ∑ _pos ∈ Finset.range S.length, 2 := Finset.sum_le_sum hdeg
    _ = 2 * S.length := by simp [Finset.sum_const, Nat.mul_comm]

/-- A maximal `P`-free open interval `(a, b)` in `S`: represented as `[lo, hi)` (`0 ≤ lo ≤ hi ≤ n`)
containing no element of `P` and bounded on both sides by either `0`/`n` or an element of `P`. -/
@[expose] def IsMaximalPFreeGap (n : ℕ) (P : Finset ℕ) (lo hi : ℕ) : Prop :=
  lo ≤ hi ∧ hi ≤ n ∧
    (∀ k, lo ≤ k → k < hi → k ∉ P) ∧
    (0 < lo → lo - 1 ∈ P) ∧
    (hi < n → hi ∈ P)

/-- **Lemma 3.6 (`\label{lemma:runs_compute}`, core bijection/injection)**:
given a `τ`-partitioning set `P` with `HasPeriodicAvoidance S τ P`, every `τ`-run `R = [l, r)`
contains a nonempty `P`-free core `[l + τ, r - τ)` of length `> τ`, hence maps injectively to the
unique maximal `P`-free gap `[lo, hi)` containing `[l + τ, r - τ)`; moreover, `lo ≤ l + τ`,
`r - τ ≤ hi`, `hi - lo > τ`, `R.l ≤ lo`, `hi ≤ R.r`, and extending `[lo, hi)` by at most `τ`
positions in each direction recovers `R` uniquely. -/
theorem tauRun_injective_maximal_gap [DecidableEq α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    (hP : IsTauPartitioningSet S τ P) (havoid : HasPeriodicAvoidance S τ P) :
    (∀ R ∈ tauRunsFinset S τ, ∃ lo hi,
      IsMaximalPFreeGap S.length P lo hi ∧
      τ < hi - lo ∧
      lo ≤ R.l + τ ∧ R.r - τ ≤ hi ∧
      R.l ≤ lo ∧ hi ≤ R.r ∧ lo - R.l ≤ τ ∧ R.r - hi ≤ τ) ∧
    (∀ R₁ ∈ tauRunsFinset S τ, ∀ R₂ ∈ tauRunsFinset S τ, ∀ lo hi,
      IsMaximalPFreeGap S.length P lo hi →
      lo ≤ R₁.l + τ → R₁.r - τ ≤ hi →
      lo ≤ R₂.l + τ → R₂.r - τ ≤ hi → R₁ = R₂) := by
  classical
  constructor
  · intro R hR
    have hrun := mem_tauRunsFinset_iff.mp hR
    obtain ⟨hlr, hr, hlen, hper, hml, hmr⟩ := hrun
    have hcore_free : ∀ k, R.l + τ ≤ k → k < R.r - τ → k ∉ P := by
      intro k hk1 hk2
      exact havoid R.l (R.r - 1) (by omega) (by omega)
        (by
          have : R.r - 1 + 1 = R.r := by omega
          rwa [this])
        k hk1 (by omega)
    let leftP := P.filter (· < R.l + τ)
    let rightP := P.filter (R.r - τ ≤ ·)
    let lo := if h : leftP.Nonempty then leftP.max' h + 1 else 0
    let hi := if h : rightP.Nonempty then rightP.min' h else S.length
    have hlo_le : lo ≤ R.l + τ := by
      dsimp only [lo]; split_ifs with h
      · have := (Finset.mem_filter.mp (Finset.max'_mem leftP h)).2; omega
      · exact Nat.zero_le _
    have hhi_ge : R.r - τ ≤ hi := by
      dsimp only [hi]; split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem rightP h)).2
      · omega
    have hhi_le_n : hi ≤ S.length := by
      dsimp only [hi]; split_ifs with h
      · exact le_of_lt (hP.subset_range _ (Finset.mem_filter.mp (Finset.min'_mem rightP h)).1)
      · exact le_rfl
    have hgap : IsMaximalPFreeGap S.length P lo hi := by
      refine ⟨by omega, hhi_le_n, ?_, ?_, ?_⟩
      · intro k hk1 hk2 hkP
        by_cases h1 : k < R.l + τ
        · have hne : leftP.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hkP, h1⟩⟩
          have hle := Finset.le_max' leftP k (Finset.mem_filter.mpr ⟨hkP, h1⟩)
          simp only [lo, dite_eq_left hne] at hk1
          omega
        · by_cases h2 : k < R.r - τ
          · exact hcore_free k (by omega) h2 hkP
          · have hne : rightP.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hkP, by omega⟩⟩
            have hge := Finset.min'_le rightP k (Finset.mem_filter.mpr ⟨hkP, by omega⟩)
            simp only [hi, dite_eq_left hne] at hk2
            omega
      · intro hlo_pos
        dsimp only [lo] at hlo_pos ⊢
        split_ifs at hlo_pos ⊢ with h
        · simpa using (Finset.mem_filter.mp (Finset.max'_mem leftP h)).1
        · omega
      · intro hhi_lt
        dsimp only [hi] at hhi_lt ⊢
        split_ifs at hhi_lt ⊢ with h
        · exact (Finset.mem_filter.mp (Finset.min'_mem rightP h)).1
        · omega
    have hgap_per : 4 * minPeriod (slice S lo hi) ≤ τ := by
      by_cases hgt : lo + τ < hi - 1
      · have hc := hP.cond_c lo (hi - 1) (by omega) (by omega) hgt
          (fun k hk1 hk2 => hgap.2.2.1 k (by omega) (by omega))
        have heq : hi - 1 + 1 = hi := by omega
        rwa [heq] at hc
      · have hlo_eq : lo = R.l + τ := by omega
        have hhi_eq : hi = R.r - τ := by omega
        rw [hlo_eq, hhi_eq]
        have hsub : slice S (R.l + τ) (R.r - τ) =
            slice (slice S R.l R.r) τ (R.r - τ - R.l) := by
          rw [slice_slice S (by omega)]; congr 1; omega
        rw [hsub]
        have := minPeriod_slice_le (T := slice S R.l R.r) (l := τ) (r := R.r - τ - R.l)
          (by rw [slice_length S hr]; omega)
        omega
    have hne_R : slice S R.l R.r ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [slice_length S hr, List.length_nil] at this; omega
    have hne_g : slice S lo hi ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [slice_length S hhi_le_n, List.length_nil] at this; omega
    let pR := minPeriod (slice S R.l R.r)
    let pg := minPeriod (slice S lo hi)
    have hpR := isPeriod_minPeriod hne_R
    have hpg := isPeriod_minPeriod hne_g
    have hov : pR + pg - Nat.gcd pR pg ≤ min R.r hi - max R.l lo := by
      have := Nat.gcd_pos_of_pos_left pg hpR.1
      have := hP.tau_ge
      omega
    have hunion := fine_wilf_overlap hr hhi_le_n hpR hpg hov
    have hsub_R : slice S R.l R.r =
        slice (slice S (min R.l lo) (max R.r hi)) (R.l - min R.l lo) (R.r - min R.l lo) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    have hpR_eq : pR = Nat.gcd pR pg :=
      le_antisymm (minPeriod_le_of_isPeriod (by
        rw [hsub_R]; exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)))
        (Nat.gcd_le_left pg hpR.1)
    have hRl_le_lo : R.l ≤ lo := by
      by_contra hlt
      have hsub_ext : slice S (R.l - 1) R.r =
          slice (slice S (min R.l lo) (max R.r hi))
            (R.l - 1 - min R.l lo) (R.r - min R.l lo) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      have hper_ext : IsPeriod (slice S (R.l - 1) R.r) pR := by
        rw [hsub_ext, hpR_eq]
        exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
      have hle_ext := minPeriod_le_of_isPeriod hper_ext
      have hge_ext : pR ≤ minPeriod (slice S (R.l - 1) R.r) := by
        have hsub' : slice S R.l R.r = slice (slice S (R.l - 1) R.r) 1 (1 + (R.r - R.l)) := by
          rw [slice_slice S (by omega)]; congr 1 <;> omega
        rw [show pR = minPeriod (slice S R.l R.r) from rfl, hsub']
        exact minPeriod_slice_le (by rw [slice_length S hr]; omega)
      exact hml (by omega) (le_antisymm hle_ext hge_ext)
    have hhi_le_Rr : hi ≤ R.r := by
      by_contra hlt
      have hsub_ext : slice S R.l (R.r + 1) =
          slice (slice S (min R.l lo) (max R.r hi))
            (R.l - min R.l lo) (R.r + 1 - min R.l lo) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      have hper_ext : IsPeriod (slice S R.l (R.r + 1)) pR := by
        rw [hsub_ext, hpR_eq]
        exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
      have hle_ext := minPeriod_le_of_isPeriod hper_ext
      have hge_ext : pR ≤ minPeriod (slice S R.l (R.r + 1)) := by
        have hsub' : slice S R.l R.r = slice (slice S R.l (R.r + 1)) 0 (R.r - R.l) := by
          rw [slice_slice S (by omega)]; simp only [Nat.add_zero]; congr 1; omega
        rw [show pR = minPeriod (slice S R.l R.r) from rfl, hsub']
        exact minPeriod_slice_le (by rw [slice_length S (by omega)]; omega)
      exact hmr (by omega) (le_antisymm hle_ext hge_ext)
    exact ⟨lo, hi, hgap, by omega, hlo_le, hhi_ge, hRl_le_lo, hhi_le_Rr, by omega, by omega⟩
  · intro R₁ hR₁ R₂ hR₂ lo hi hgap h1l h1r h2l h2r
    by_contra hne
    have hr₁ := mem_tauRunsFinset_iff.mp hR₁
    have hr₂ := mem_tauRunsFinset_iff.mp hR₂
    have hne' : (R₁.l, R₁.r) ≠ (R₂.l, R₂.r) := fun h =>
      hne (TauRun.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hlen1 := hr₁.2.2.1
    have hlen2 := hr₂.2.2.1
    have hgap1 := hgap.1
    have hgap2 := hgap.2.1
    have hgap_len : τ < hi - lo := by omega
    have hgap_per : 4 * minPeriod (slice S lo hi) ≤ τ := by
      by_cases hgt : lo + τ < hi - 1
      · have hc := hP.cond_c lo (hi - 1) (by omega) (by omega) hgt
          (fun k hk1 hk2 => hgap.2.2.1 k (by omega) (by omega))
        have heq : hi - 1 + 1 = hi := by omega
        rwa [heq] at hc
      · have hlo_eq : lo = R₁.l + τ := by omega
        have hhi_eq : hi = R₁.r - τ := by omega
        rw [hlo_eq, hhi_eq]
        have hsub : slice S (R₁.l + τ) (R₁.r - τ) =
            slice (slice S R₁.l R₁.r) τ (R₁.r - τ - R₁.l) := by
          rw [slice_slice S (by omega)]; congr 1; omega
        rw [hsub]
        have := minPeriod_slice_le (T := slice S R₁.l R₁.r) (l := τ) (r := R₁.r - τ - R₁.l)
          (by rw [slice_length S hr₁.2.1]; omega)
        have := hr₁.2.2.2.1
        omega
    have hcontain : ∀ R : TauRun, IsTauRun S τ R.l R.r → lo ≤ R.l + τ → R.r - τ ≤ hi →
        R.l ≤ lo ∧ hi ≤ R.r := by
      intro R hrun hrl hrr
      have hR1 := hrun.1
      have hR2 := hrun.2.1
      have hR3 := hrun.2.2.1
      have hR4 := hrun.2.2.2.1
      have hneR : slice S R.l R.r ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S hR2, List.length_nil] at this; omega
      have hneg : slice S lo hi ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S hgap2, List.length_nil] at this; omega
      let pR := minPeriod (slice S R.l R.r)
      let pg := minPeriod (slice S lo hi)
      have hpR := isPeriod_minPeriod hneR
      have hpg := isPeriod_minPeriod hneg
      have hov : pR + pg - Nat.gcd pR pg ≤ min R.r hi - max R.l lo := by
        have := Nat.gcd_pos_of_pos_left pg hpR.1
        have := hrun.2.2.1; have := hrun.2.2.2.1; have := hP.tau_ge
        omega
      have hunion := fine_wilf_overlap hrun.2.1 hgap2 hpR hpg hov
      have hsubR : slice S R.l R.r =
          slice (slice S (min R.l lo) (max R.r hi)) (R.l - min R.l lo) (R.r - min R.l lo) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      have hpR_eq : pR = Nat.gcd pR pg :=
        le_antisymm (minPeriod_le_of_isPeriod (by
          rw [hsubR]; exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)))
          (Nat.gcd_le_left pg hpR.1)
      constructor
      · by_contra hlt
        have hsub_ext : slice S (R.l - 1) R.r =
            slice (slice S (min R.l lo) (max R.r hi))
              (R.l - 1 - min R.l lo) (R.r - min R.l lo) := by
          rw [slice_slice S (by omega)]; congr 1 <;> omega
        have hper_ext : IsPeriod (slice S (R.l - 1) R.r) pR := by
          rw [hsub_ext, hpR_eq]
          exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
        have hle_ext := minPeriod_le_of_isPeriod hper_ext
        have hge_ext : pR ≤ minPeriod (slice S (R.l - 1) R.r) := by
          have hsub' : slice S R.l R.r = slice (slice S (R.l - 1) R.r) 1 (1 + (R.r - R.l)) := by
            rw [slice_slice S (by omega)]; congr 1 <;> omega
          rw [show pR = minPeriod (slice S R.l R.r) from rfl, hsub']
          exact minPeriod_slice_le (by rw [slice_length S hrun.2.1]; omega)
        exact hrun.2.2.2.2.1 (by omega) (le_antisymm hle_ext hge_ext)
      · by_contra hlt
        have hsub_ext : slice S R.l (R.r + 1) =
            slice (slice S (min R.l lo) (max R.r hi))
              (R.l - min R.l lo) (R.r + 1 - min R.l lo) := by
          rw [slice_slice S (by omega)]; congr 1 <;> omega
        have hper_ext : IsPeriod (slice S R.l (R.r + 1)) pR := by
          rw [hsub_ext, hpR_eq]
          exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
        have hle_ext := minPeriod_le_of_isPeriod hper_ext
        have hge_ext : pR ≤ minPeriod (slice S R.l (R.r + 1)) := by
          have hsub' : slice S R.l R.r = slice (slice S R.l (R.r + 1)) 0 (R.r - R.l) := by
            rw [slice_slice S (by omega)]; simp only [Nat.add_zero]; congr 1; omega
          rw [show pR = minPeriod (slice S R.l R.r) from rfl, hsub']
          exact minPeriod_slice_le (by rw [slice_length S (by omega)]; omega)
        exact hrun.2.2.2.2.2 (by omega) (le_antisymm hle_ext hge_ext)
    obtain ⟨h1a, h1b⟩ := hcontain R₁ hr₁ h1l h1r
    obtain ⟨h2a, h2b⟩ := hcontain R₂ hr₂ h2l h2r
    have hov := tauRun_overlap_le hr₁ hr₂ hne'
    omega

/-- Record returned for each `τ`-run by `computeTauRuns` (Lemma 3.6):
endpoints, period, Lyndon root, and first occurrence of the Lyndon root. -/
@[ext]
structure TauRunInfo (α : Type u) where
  /-- The `τ`-run endpoints `[l, r)`. -/
  run : TauRun
  /-- Minimum period `per(S[l .. r)) ≤ τ / 4`. -/
  period : ℕ
  /-- Lexicographically smallest rotation of the length-`period` prefix. -/
  lyndonRoot : List α
  /-- Starting position in `S` of the first occurrence of `lyndonRoot` inside the run. -/
  firstLyndonPos : ℕ
  deriving DecidableEq, Repr

/-- Extend a fragment `[lo, hi)` with known period `p` maximally left by matching
`S[l - 1] = S[l - 1 + p]`. -/
@[expose] def extendLeft [DecidableEq α] (S : List α) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, l => l
  | fuel + 1, l =>
    if 0 < l ∧ S[l - 1]? = S[l - 1 + p]? then
      extendLeft S p fuel (l - 1)
    else l

@[simp] theorem extendLeft_zero [DecidableEq α] (S : List α) (p l : ℕ) :
    extendLeft S p 0 l = l := rfl

theorem extendLeft_succ [DecidableEq α] (S : List α) (p fuel l : ℕ) :
    extendLeft S p (fuel + 1) l =
      if 0 < l ∧ S[l - 1]? = S[l - 1 + p]? then extendLeft S p fuel (l - 1) else l :=
  rfl

/-- Extend a fragment `[lo, hi)` maximally right while maintaining period `p`. -/
@[expose] def extendRight [DecidableEq α] (S : List α) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r =>
    if r < S.length ∧ S[r]? = S[r - p]? then
      extendRight S p fuel (r + 1)
    else r

@[simp] theorem extendRight_zero [DecidableEq α] (S : List α) (p r : ℕ) :
    extendRight S p 0 r = r := rfl

theorem extendRight_succ [DecidableEq α] (S : List α) (p fuel r : ℕ) :
    extendRight S p (fuel + 1) r =
      if r < S.length ∧ S[r]? = S[r - p]? then extendRight S p fuel (r + 1) else r :=
  rfl

/-- Given a `τ`-partitioning set `P` with periodic avoidance, compute all `τ`-runs of `S`
together with their period, Lyndon root, and first occurrence of the Lyndon root
(Lemma 3.6). -/
noncomputable def computeTauRuns [LinearOrder α] (S : List α) (τ : ℕ) (P : Finset ℕ) :
    Finset (TauRunInfo α) := by
  classical
  let gaps := (Finset.range (S.length + 1) ×ˢ Finset.range (S.length + 1)).filter fun g =>
    IsMaximalPFreeGap S.length P g.1 g.2 ∧ τ < g.2 - g.1
  exact gaps.biUnion fun g =>
    let p := minPeriod (slice S g.1 g.2)
    let l := extendLeft S p τ g.1
    let r := extendRight S p τ g.2
    if 3 * τ < r - l ∧ 4 * p ≤ τ ∧
        (0 < l → S[l - 1]? ≠ S[l - 1 + p]?) ∧
        (r < S.length → S[r]? ≠ S[r - p]?) then
      {⟨⟨l, r⟩, p, lyndonRoot S l r, firstLyndonOcc S l r⟩}
    else ∅

private lemma extendLeft_spec [DecidableEq α] (S : List α) {p : ℕ} (hp : 0 < p) :
    ∀ (fuel l : ℕ),
      let l' := extendLeft S p fuel l
      l' ≤ l ∧ l - l' ≤ fuel ∧
      (∀ x, l' ≤ x → x < l → S[x]? = S[x + p]?) ∧
      (l - l' < fuel → 0 < l' → S[l' - 1]? ≠ S[l' - 1 + p]?)
  | 0, l =>
    ⟨le_rfl, by simp [extendLeft], fun _ h1 h2 => by simp [extendLeft] at h1; omega,
      fun h => by simp [extendLeft] at h⟩
  | fuel + 1, l => by
    simp only [extendLeft]
    by_cases hc : 0 < l ∧ S[l - 1]? = S[l - 1 + p]?
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3, h4⟩ := extendLeft_spec S hp fuel (l - 1)
      refine ⟨by omega, by omega, fun x hx1 hx2 => ?_, fun hlt hpos => h4 (by omega) hpos⟩
      by_cases hxeq : x = l - 1
      · rw [hxeq]; exact hc.2
      · exact h3 x hx1 (by omega)
    · rw [ite_eq_right hc]
      refine ⟨le_rfl, by omega, fun _ h1 h2 => by omega, fun _ hpos heq => hc ⟨hpos, heq⟩⟩

private lemma extendRight_spec [DecidableEq α] (S : List α) {p : ℕ} (hp : 0 < p) :
    ∀ (fuel r : ℕ), p ≤ r → r ≤ S.length →
      let r' := extendRight S p fuel r
      r ≤ r' ∧ r' ≤ S.length ∧ r' - r ≤ fuel ∧
      (∀ x, r ≤ x → x < r' → S[x]? = S[x - p]?) ∧
      (r' - r < fuel → r' < S.length → S[r']? ≠ S[r' - p]?)
  | 0, r, _, hr =>
    ⟨le_rfl, hr, by simp [extendRight], fun _ h1 h2 => by simp [extendRight] at h2; omega,
      fun h => by simp [extendRight] at h⟩
  | fuel + 1, r, hpr, hr => by
    simp only [extendRight]
    by_cases hc : r < S.length ∧ S[r]? = S[r - p]?
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3, h4, h5⟩ := extendRight_spec S hp fuel (r + 1) (by omega) (by omega)
      refine ⟨by omega, h2, by omega, fun x hx1 hx2 => ?_, fun hlt hlt_n => h5 (by omega) hlt_n⟩
      by_cases hxeq : x = r
      · rw [hxeq]; exact hc.2
      · exact h4 x (by omega) hx2
    · rw [ite_eq_right hc]
      refine ⟨le_rfl, hr, by omega, fun _ h1 h2 => by omega, fun _ hlt heq => hc ⟨hlt, heq⟩⟩

/-- **Lemma 3.6 (`\label{lemma:runs_compute}`, correctness)**:
`computeTauRuns S τ P` returns every `τ`-run of `S` exactly once, with exact period, Lyndon root,
and first occurrence of the Lyndon root, using at most `τ` left and `τ` right extension comparisons
per maximal `P`-free gap of length `> τ` (and `O(|R|)` time per run for Duval minimum rotation). -/
theorem computeTauRuns_spec [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    (hP : IsTauPartitioningSet S τ P) (havoid : HasPeriodicAvoidance S τ P) :
    ∀ info : TauRunInfo α, info ∈ computeTauRuns S τ P ↔
      IsTauRun S τ info.run.l info.run.r ∧
      info.period = minPeriod (slice S info.run.l info.run.r) ∧
      info.lyndonRoot = lyndonRoot S info.run.l info.run.r ∧
      info.firstLyndonPos = firstLyndonOcc S info.run.l info.run.r := by
  classical
  have hτ := hP.tau_ge
  intro info
  simp only [computeTauRuns, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨lo, hi⟩, ⟨⟨_, _⟩, hgap, hglen⟩, hmem⟩
    have hgap1 := hgap.1
    have hgap2 := hgap.2.1
    split_ifs at hmem with hcond
    · rw [Finset.mem_singleton] at hmem
      subst hmem
      dsimp only at *
      obtain ⟨h3τ, h4p, hbl, hbr⟩ := hcond
      let p := minPeriod (slice S lo hi)
      let l := extendLeft S p τ lo
      let r := extendRight S p τ hi
      have hne_g : slice S lo hi ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S hgap2, List.length_nil] at this; omega
      have hp_pos : 0 < p := minPeriod_pos hne_g
      have hpg : IsPeriod (slice S lo hi) p := isPeriod_minPeriod hne_g
      have h4p' : 4 * p ≤ τ := h4p
      obtain ⟨hl_le, _, hl_match, _⟩ := extendLeft_spec S hp_pos τ lo
      obtain ⟨hr_ge, hr_le, _, hr_match, _⟩ := extendRight_spec S hp_pos τ hi (by omega) hgap2
      have hper_lr : IsPeriod (slice S l r) p := by
        refine ⟨hp_pos, fun i hi_lt => ?_⟩
        rw [slice_length S hr_le] at hi_lt
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
        by_cases h1 : l + i < lo
        · rw [← Nat.add_assoc]
          exact hl_match (l + i) (by omega) h1
        · by_cases h2 : l + i + p < hi
          · have h := hpg.2 (l + i - lo) (by rw [slice_length S hgap2]; omega)
            rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
              ite_eq_left (by omega)] at h
            have e1 : lo + (l + i - lo) = l + i := by omega
            have e2 : lo + (l + i - lo + p) = l + (i + p) := by omega
            rwa [e1, e2] at h
          · have h := hr_match (l + i + p) (by omega) (by omega)
            have e1 : l + i + p - p = l + i := by omega
            rw [e1] at h
            rw [← Nat.add_assoc]
            exact h.symm
      have hp_eq : minPeriod (slice S l r) = p := by
        apply le_antisymm (minPeriod_le_of_isPeriod hper_lr)
        have hsub : slice S lo hi = slice (slice S l r) (lo - l) (hi - l) := by
          rw [slice_slice S (by omega)]; congr 1 <;> omega
        rw [show p = minPeriod (slice S lo hi) from rfl, hsub]
        exact minPeriod_slice_le (by rw [slice_length S hr_le]; omega)
      have h3τ' : 3 * τ < r - l := h3τ
      refine ⟨⟨by omega, hr_le, h3τ', by rw [hp_eq]; exact h4p', ?_, ?_⟩, hp_eq.symm, rfl, rfl⟩
      · intro hlpos heq
        change 0 < l at hlpos
        change minPeriod (slice S (l - 1) r) = minPeriod (slice S l r) at heq
        have hne_ext : slice S (l - 1) r ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [slice_length S hr_le, List.length_nil] at this; omega
        have hp_ext := isPeriod_minPeriod hne_ext
        rw [heq, hp_eq] at hp_ext
        have h0 := hp_ext.2 0 (by rw [slice_length S hr_le]; omega)
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h0
        simp only [Nat.add_zero, Nat.zero_add] at h0
        exact hbl hlpos h0
      · intro hrlt heq
        change r < S.length at hrlt
        change minPeriod (slice S l (r + 1)) = minPeriod (slice S l r) at heq
        have hne_ext : slice S l (r + 1) ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [slice_length S (by omega), List.length_nil] at this; omega
        have hp_ext := isPeriod_minPeriod hne_ext
        rw [heq, hp_eq] at hp_ext
        have h0 := hp_ext.2 (r - p - l) (by rw [slice_length S (by omega)]; omega)
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h0
        have e1 : l + (r - p - l) = r - p := by omega
        have e2 : l + (r - p - l + p) = r := by omega
        rw [e1, e2] at h0
        exact hbr hrlt h0.symm
    · exact absurd hmem (Finset.notMem_empty _)
  · rintro ⟨hrun, hpeq, hleq, hfeq⟩
    have hR_mem : info.run ∈ tauRunsFinset S τ := mem_tauRunsFinset_iff.mpr hrun
    obtain ⟨lo, hi, hgap, hglen, hlo_le, hhi_ge, hRl_le_lo, hhi_le_Rr, hlo_sub, hhi_sub⟩ :=
      (tauRun_injective_maximal_gap hP havoid).1 info.run hR_mem
    have hgap1 := hgap.1
    have hgap2 := hgap.2.1
    have hrun1 := hrun.1
    have hrun2 := hrun.2.1
    have hrun3 := hrun.2.2.1
    have hrun4 := hrun.2.2.2.1
    refine ⟨(lo, hi), ⟨⟨by omega, by omega⟩, hgap, hglen⟩, ?_⟩
    have hne_R : slice S info.run.l info.run.r ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [slice_length S hrun2, List.length_nil] at this; omega
    let pR := minPeriod (slice S info.run.l info.run.r)
    have hpR : IsPeriod (slice S info.run.l info.run.r) pR := isPeriod_minPeriod hne_R
    have hpR_le : 4 * pR ≤ τ := hrun4
    have hp_gap_eq : minPeriod (slice S lo hi) = pR := by
      have hle : minPeriod (slice S lo hi) ≤ pR := by
        have hsub : slice S lo hi = slice (slice S info.run.l info.run.r)
            (lo - info.run.l) (hi - info.run.l) := by
          rw [slice_slice S (by omega)]; congr 1 <;> omega
        rw [hsub]
        exact minPeriod_slice_le (by rw [slice_length S hrun2]; omega)
      have hneg : slice S lo hi ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S hgap2, List.length_nil] at this; omega
      have hpg := isPeriod_minPeriod hneg
      have hov : pR + minPeriod (slice S lo hi) - Nat.gcd pR (minPeriod (slice S lo hi)) ≤
          min info.run.r hi - max info.run.l lo := by
        have := Nat.gcd_pos_of_pos_left (minPeriod (slice S lo hi)) hpR.1
        omega
      have hunion := fine_wilf_overlap hrun2 hgap2 hpR hpg hov
      rw [min_eq_left hRl_le_lo, max_eq_left hhi_le_Rr] at hunion
      have hge := minPeriod_le_of_isPeriod hunion
      have := Nat.gcd_le_right pR hpg.1
      omega
    have hbl_R : 0 < info.run.l → S[info.run.l - 1]? ≠ S[info.run.l - 1 + pR]? := by
      intro hlpos heq
      have hext : IsPeriod (slice S (info.run.l - 1) info.run.r) pR := by
        refine ⟨hpR.1, fun m hm => ?_⟩
        rw [slice_length S hrun2] at hm
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simpa using heq
        · have h := hpR.2 (m - 1) (by rw [slice_length S hrun2]; omega)
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
          have e1 : info.run.l + (m - 1) = info.run.l - 1 + m := by omega
          have e2 : info.run.l + (m - 1 + pR) = info.run.l - 1 + (m + pR) := by omega
          rwa [e1, e2] at h
      have hle_ext := minPeriod_le_of_isPeriod hext
      have hge_ext : pR ≤ minPeriod (slice S (info.run.l - 1) info.run.r) := by
        have hsub' : slice S info.run.l info.run.r =
            slice (slice S (info.run.l - 1) info.run.r) 1 (1 + (info.run.r - info.run.l)) := by
          rw [slice_slice S (by omega)]; congr 1 <;> omega
        rw [show pR = minPeriod (slice S info.run.l info.run.r) from rfl, hsub']
        exact minPeriod_slice_le (by rw [slice_length S hrun2]; omega)
      exact hrun.2.2.2.2.1 hlpos (le_antisymm hle_ext hge_ext)
    have hbr_R : info.run.r < S.length → S[info.run.r]? ≠ S[info.run.r - pR]? := by
      intro hrlt heq
      have hext : IsPeriod (slice S info.run.l (info.run.r + 1)) pR := by
        refine ⟨hpR.1, fun m hm => ?_⟩
        rw [slice_length S (by omega)] at hm
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
        by_cases hlast : info.run.l + (m + pR) = info.run.r
        · have e1 : info.run.l + m = info.run.r - pR := by omega
          rw [hlast, e1]; exact heq.symm
        · have h := hpR.2 m (by rw [slice_length S hrun2]; omega)
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
          exact h
      have hle_ext := minPeriod_le_of_isPeriod hext
      have hge_ext : pR ≤ minPeriod (slice S info.run.l (info.run.r + 1)) := by
        have hsub' : slice S info.run.l info.run.r =
            slice (slice S info.run.l (info.run.r + 1)) 0 (info.run.r - info.run.l) := by
          rw [slice_slice S (by omega)]; simp only [Nat.add_zero]; congr 1; omega
        rw [show pR = minPeriod (slice S info.run.l info.run.r) from rfl, hsub']
        exact minPeriod_slice_le (by rw [slice_length S (by omega)]; omega)
      exact hrun.2.2.2.2.2 hrlt (le_antisymm hle_ext hge_ext)
    have hl_eq : extendLeft S pR τ lo = info.run.l := by
      obtain ⟨h1, h2, h3, h4⟩ := extendLeft_spec S hpR.1 τ lo
      rcases lt_trichotomy (extendLeft S pR τ lo) info.run.l with hlt | heq | hgt
      · exfalso
        exact hbl_R (by omega) (h3 (info.run.l - 1) (by omega) (by omega))
      · exact heq
      · exfalso
        have hlt_fuel : lo - extendLeft S pR τ lo < τ := by omega
        have hpos : 0 < extendLeft S pR τ lo := by omega
        have hmatch := hpR.2 (extendLeft S pR τ lo - 1 - info.run.l)
          (by rw [slice_length S hrun2]; omega)
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
          ite_eq_left (by omega)] at hmatch
        have e1 : info.run.l + (extendLeft S pR τ lo - 1 - info.run.l) =
            extendLeft S pR τ lo - 1 := by omega
        have e2 : info.run.l + (extendLeft S pR τ lo - 1 - info.run.l + pR) =
            extendLeft S pR τ lo - 1 + pR := by omega
        rw [e1, e2] at hmatch
        exact h4 hlt_fuel hpos hmatch
    have hr_eq : extendRight S pR τ hi = info.run.r := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := extendRight_spec S hpR.1 τ hi (by omega) hgap2
      rcases lt_trichotomy (extendRight S pR τ hi) info.run.r with hlt | heq | hgt
      · exfalso
        have hlt_fuel : extendRight S pR τ hi - hi < τ := by omega
        have hlt_n : extendRight S pR τ hi < S.length := by omega
        have hmatch := hpR.2 (extendRight S pR τ hi - pR - info.run.l)
          (by rw [slice_length S hrun2]; omega)
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
          ite_eq_left (by omega)] at hmatch
        have e1 : info.run.l + (extendRight S pR τ hi - pR - info.run.l) =
            extendRight S pR τ hi - pR := by omega
        have e2 : info.run.l + (extendRight S pR τ hi - pR - info.run.l + pR) =
            extendRight S pR τ hi := by omega
        rw [e1, e2] at hmatch
        exact h5 hlt_fuel hlt_n hmatch.symm
      · exact heq
      · exfalso
        exact hbr_R (by omega) (h4 info.run.r (by omega) hgt)
    rw [hp_gap_eq, hl_eq, hr_eq, ite_eq_left ⟨hrun3, hrun4, hbl_R, hbr_R⟩]
    rw [Finset.mem_singleton]
    ext <;> simp [hpeq, hleq, hfeq, pR]

end TauRuns

end Papers.arxiv_2404_17502
