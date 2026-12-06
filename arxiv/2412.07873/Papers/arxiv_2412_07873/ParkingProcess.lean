module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.Basic

import PaperLib.Combinatorics.ParkingFunction.Excess
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Sequential Parking Process, Lucky Cars, Lucky Spots, and Joint Statistics

Formalization of the sequential greedy parking process, partial parking functions, lucky cars,
lucky spots, the lucky-car/lucky-spot bijection and moment equality, the Figure 1 benchmark,
and joint car-spot enumeration statistics from Steve Butler, Kimberly Hadaway, Victoria Lenius,
Preston Martens, and Marshall Moats, *Lucky cars and lucky spots in parking functions*
(`lucky.tex`, `arXiv:2412.07873v1`, Sections 1–3).

## Main declarations

- **Sequential greedy parking process and partial parking functions**:
  `Papers.arxiv_2412_07873.parkPrefixOccupied`,
  `Papers.arxiv_2412_07873.parkOutcome`,
  `Papers.arxiv_2412_07873.parkPrefixOccupied_zero`,
  `Papers.arxiv_2412_07873.parkPrefixOccupied_succ`,
  `Papers.arxiv_2412_07873.mem_parkPrefixOccupied_iff`,
  `Papers.arxiv_2412_07873.parkOutcome_eq_some_iff`,
  `Papers.arxiv_2412_07873.eq_of_parkOutcome_eq_some`,
  `Papers.arxiv_2412_07873.IsPartialParkingFunction`,
  `Papers.arxiv_2412_07873.partialParkingFunctions`,
  `Papers.arxiv_2412_07873.isPartialParkingFunction_iff_card_ge_le`,
  `Papers.arxiv_2412_07873.IsPartialParkingFunction.le`,
  `Papers.arxiv_2412_07873.isPartialParkingFunction_comp_equiv`,
  `Papers.arxiv_2412_07873.isPartialParkingFunction_iff_isParkingFunction`,
  `Papers.arxiv_2412_07873.partialParkingFunctions_self`.
- **Totalized `parkedSpot`, lucky cars, and lucky spots**:
  `Papers.arxiv_2412_07873.parkedSpot`,
  `Papers.arxiv_2412_07873.parkedSpot_bijective`,
  `Papers.arxiv_2412_07873.parkedEquiv`,
  `Papers.arxiv_2412_07873.IsLuckyCar`,
  `Papers.arxiv_2412_07873.luckyCars`,
  `Papers.arxiv_2412_07873.IsLuckySpot`,
  `Papers.arxiv_2412_07873.luckySpots`,
  `Papers.arxiv_2412_07873.card_luckyCars_eq_card_luckySpots`,
  `Papers.arxiv_2412_07873.sum_pow_card_luckyCars_eq_luckySpots`,
  `Papers.arxiv_2412_07873.expectation_pow_card_luckyCars_eq_luckySpots`.
- **Figure 1 benchmark and joint car-spot statistics**:
  `Papers.arxiv_2412_07873.isParkingFunction_fig1`,
  `Papers.arxiv_2412_07873.luckyCars_fig1`,
  `Papers.arxiv_2412_07873.luckySpots_fig1`,
  `Papers.arxiv_2412_07873.luckyCarSpotCount`,
  `Papers.arxiv_2412_07873.luckyCarCount`,
  `Papers.arxiv_2412_07873.sum_luckyCarSpotCount_right`,
  `Papers.arxiv_2412_07873.luckySpotCount`,
  `Papers.arxiv_2412_07873.sum_luckyCarSpotCount_left`,
  `Papers.arxiv_2412_07873.luckyCarDistCount`,
  `Papers.arxiv_2412_07873.sum_luckyCarDistCount`,
  `Papers.arxiv_2412_07873.sum_luckyCarDistCount_Icc`,
  `Papers.arxiv_2412_07873.luckyCarDistCount_zero_of_pos`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`):
- Section 1 (Figure 1, lines 41–65): sequential parking process,
  parking functions, lucky cars, lucky spots, Figure 1 (`(2, 4, 2, 3, 1)` in `1`-indexed
  coordinates), and the equal-cardinality / equal-moments observation.
- Section 2 (lines 93–108): lucky-car distribution counts `c_k`.
- Section 3 (lines 141–167): joint counts `q_n(i, j)` with row and
  column sums.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics

/-! ### Sequential greedy parking process and partial parking functions -/

section SequentialParking

/-- The set of spots in `Fin t` occupied after the first `m` cars of `x : Fin s → Fin t`
attempt to park sequentially. -/
@[expose, nolint defsWithUnderscore] def parkPrefixOccupied {s t : ℕ} (x : Fin s → Fin t) :
    ℕ → Finset (Fin t)
  | 0 => ∅
  | m + 1 =>
    let prev := parkPrefixOccupied x m
    if hm : m < s then
      let avail := Finset.univ.filter fun k : Fin t ↦ x ⟨m, hm⟩ ≤ k ∧ k ∉ prev
      if h : avail.Nonempty then insert (avail.min' h) prev else prev
    else prev

/-- The parking outcome for car `i : Fin s` under preferences `x : Fin s → Fin t`: `some k` if
`k` is the smallest unoccupied spot `≥ x i` after cars `< i` park, and `none` if the car exits. -/
@[nolint defsWithUnderscore]
def parkOutcome {s t : ℕ} (x : Fin s → Fin t) (i : Fin s) : Option (Fin t) :=
  let avail := Finset.univ.filter fun k : Fin t ↦ x i ≤ k ∧ k ∉ parkPrefixOccupied x i.1
  if h : avail.Nonempty then some (avail.min' h) else none

/-- Before any car enters, no spot is occupied. -/
@[simp, grind =]
theorem parkPrefixOccupied_zero {s t : ℕ} (x : Fin s → Fin t) :
    parkPrefixOccupied x 0 = ∅ := by
  rw [parkPrefixOccupied]

/-- Step recurrence for `Papers.arxiv_2412_07873.parkPrefixOccupied` in terms of
`Papers.arxiv_2412_07873.parkOutcome`. -/
theorem parkPrefixOccupied_succ {s t : ℕ} (x : Fin s → Fin t) (m : ℕ) :
    parkPrefixOccupied x (m + 1) =
      if hm : m < s then
        match parkOutcome x ⟨m, hm⟩ with
        | some k => insert k (parkPrefixOccupied x m)
        | none => parkPrefixOccupied x m
      else parkPrefixOccupied x m := by
  rw [parkPrefixOccupied]
  dsimp only
  by_cases hm : m < s
  · simp only [hm, ↓reduceDIte, parkOutcome]
    split_ifs <;> rfl
  · simp only [hm, ↓reduceDIte]

/-- A spot `k : Fin t` belongs to `parkPrefixOccupied x m` if and only if some car `r` with
`r.1 < m` successfully parked in `k`. -/
theorem mem_parkPrefixOccupied_iff {s t : ℕ} (x : Fin s → Fin t) (m : ℕ) (k : Fin t) :
    k ∈ parkPrefixOccupied x m ↔ ∃ r : Fin s, r.1 < m ∧ parkOutcome x r = some k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [parkPrefixOccupied_succ]
    by_cases hm : m < s
    · rw [dite_eq_left hm]
      cases hpo : parkOutcome x ⟨m, hm⟩ with
      | none =>
        rw [ih]
        refine exists_congr fun r ↦ ?_
        constructor
        · rintro ⟨hr, hk⟩
          exact ⟨Nat.lt_succ_of_lt hr, hk⟩
        · rintro ⟨hr, hk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact ⟨hlt, hk⟩
          · have hreq : r = ⟨m, hm⟩ := Fin.ext heq
            rw [hreq, hpo] at hk
            cases hk
      | some k₀ =>
        rw [Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨r, hr, hk⟩)
          · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hpo⟩
          · exact ⟨r, Nat.lt_succ_of_lt hr, hk⟩
        · rintro ⟨r, hr, hk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact Or.inr ⟨r, hlt, hk⟩
          · have hreq : r = ⟨m, hm⟩ := Fin.ext heq
            rw [hreq, hpo] at hk
            exact Or.inl (Option.some.inj hk).symm
    · rw [dite_eq_right hm, ih]
      refine exists_congr fun r ↦ ?_
      have hrs : r.1 < m ↔ r.1 < m + 1 := by
        have hr := r.isLt
        omega
      exact and_congr_left fun _ ↦ hrs

/-- Monotonicity of the occupied prefix finsets in the step index. -/
theorem parkPrefixOccupied_mono {s t : ℕ} (x : Fin s → Fin t) {m n : ℕ} (hmn : m ≤ n) :
    parkPrefixOccupied x m ⊆ parkPrefixOccupied x n := by
  intro k hk
  obtain ⟨r, hr, hpo⟩ := (mem_parkPrefixOccupied_iff x m k).mp hk
  exact (mem_parkPrefixOccupied_iff x n k).mpr ⟨r, lt_of_lt_of_le hr hmn, hpo⟩

/-- Characterization of `parkOutcome x i = some k`: `k` is unoccupied before step `i`,
satisfies `x i ≤ k`, and every spot in `[x i, k)` was already occupied. -/
theorem parkOutcome_eq_some_iff {s t : ℕ} (x : Fin s → Fin t) (i : Fin s) (k : Fin t) :
    parkOutcome x i = some k ↔
      k ∉ parkPrefixOccupied x i.1 ∧ x i ≤ k ∧
        ∀ j : Fin t, x i ≤ j → j < k → j ∈ parkPrefixOccupied x i.1 := by
  rw [parkOutcome]
  set avail := Finset.univ.filter fun j : Fin t ↦ x i ≤ j ∧ j ∉ parkPrefixOccupied x i.1
  constructor
  · intro h
    split_ifs at h with hne
    have hmin : avail.min' hne = k := Option.some.inj h
    have hkmem : k ∈ avail := hmin ▸ Finset.min'_mem avail hne
    rcases (Finset.mem_filter.mp hkmem).2 with ⟨hxik, hknot⟩
    refine ⟨hknot, hxik, fun j hxij hjk ↦ ?_⟩
    by_contra hjnot
    have hjmem : j ∈ avail := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxij, hjnot⟩
    exact not_lt_of_ge (hmin ▸ Finset.min'_le avail j hjmem) hjk
  · rintro ⟨hknot, hxik, hprev⟩
    have hkmem : k ∈ avail := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxik, hknot⟩
    have hne : avail.Nonempty := ⟨k, hkmem⟩
    rw [dite_eq_left hne, Option.some.injEq]
    refine le_antisymm (Finset.min'_le avail k hkmem) ?_
    by_contra hlt
    have hmlt : avail.min' hne < k := lt_of_not_ge hlt
    have hmmem : avail.min' hne ∈ avail := Finset.min'_mem avail hne
    rcases (Finset.mem_filter.mp hmmem).2 with ⟨hxim, hmnot⟩
    exact hmnot (hprev (avail.min' hne) hxim hmlt)

/-- Two successful cars never park in the same spot. -/
theorem eq_of_parkOutcome_eq_some {s t : ℕ} {x : Fin s → Fin t} {i₁ i₂ : Fin s} {k : Fin t}
    (h₁ : parkOutcome x i₁ = some k) (h₂ : parkOutcome x i₂ = some k) : i₁ = i₂ := by
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have hk₂ := (parkOutcome_eq_some_iff x i₂ k).mp h₂
    have hkmem : k ∈ parkPrefixOccupied x i₂.1 :=
      (mem_parkPrefixOccupied_iff x i₂.1 k).mpr ⟨i₁, hlt, h₁⟩
    exact absurd hkmem hk₂.1
  · exact Fin.ext heq
  · have hk₁ := (parkOutcome_eq_some_iff x i₁ k).mp h₁
    have hkmem : k ∈ parkPrefixOccupied x i₁.1 :=
      (mem_parkPrefixOccupied_iff x i₁.1 k).mpr ⟨i₂, hgt, h₂⟩
    exact absurd hkmem hk₁.1

/-- A preference vector `x : Fin s → Fin t` is a partial parking function if every car
successfully parks in `Fin t` under sequential greedy parking. -/
@[nolint defsWithUnderscore]
def IsPartialParkingFunction {s t : ℕ} (x : Fin s → Fin t) : Prop :=
  ∀ i : Fin s, (parkOutcome x i).isSome

/-- Definitional unfolding of `Papers.arxiv_2412_07873.IsPartialParkingFunction`. -/
theorem isPartialParkingFunction_def {s t : ℕ} (x : Fin s → Fin t) :
    IsPartialParkingFunction x = ∀ i : Fin s, (parkOutcome x i).isSome := by
  rw [IsPartialParkingFunction]

/-- Characterization of `Papers.arxiv_2412_07873.IsPartialParkingFunction` by outcome
definedness. -/
theorem isPartialParkingFunction_iff {s t : ℕ} {x : Fin s → Fin t} :
    IsPartialParkingFunction x ↔ ∀ i : Fin s, (parkOutcome x i).isSome := by
  rw [IsPartialParkingFunction]

/-- Decidability instance for `Papers.arxiv_2412_07873.IsPartialParkingFunction`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsPartialParkingFunction {s t : ℕ} (x : Fin s → Fin t) :
    Decidable (IsPartialParkingFunction x) :=
  decidable_of_iff (∀ i : Fin s, (parkOutcome x i).isSome) isPartialParkingFunction_iff.symm

/-- The finset of all partial parking functions for `s` cars and `t` spots. -/
@[nolint defsWithUnderscore]
def partialParkingFunctions (s t : ℕ) : Finset (Fin s → Fin t) :=
  Finset.univ.filter IsPartialParkingFunction

/-- Definitional unfolding of `Papers.arxiv_2412_07873.partialParkingFunctions`. -/
theorem partialParkingFunctions_def (s t : ℕ) :
    partialParkingFunctions s t = Finset.univ.filter IsPartialParkingFunction := by
  rw [partialParkingFunctions]

/-- Membership characterization for `Papers.arxiv_2412_07873.partialParkingFunctions`. -/
@[simp, grind =]
theorem mem_partialParkingFunctions {s t : ℕ} {x : Fin s → Fin t} :
    x ∈ partialParkingFunctions s t ↔ IsPartialParkingFunction x := by
  simp [partialParkingFunctions_def]

private theorem card_filter_ge_fin {t : ℕ} (j : Fin t) :
    (Finset.univ.filter fun k : Fin t ↦ j ≤ k).card = t - j.1 := by
  rw [← Finset.card_range (t - j.1)]
  refine Finset.card_bij (fun k _ ↦ k.1 - j.1)
    (fun k hk ↦ Finset.mem_range.mpr ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun a ha ↦ ?_)
  · have hle : j.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hlt := k.isLt
    omega
  · have h1 : j.1 ≤ k₁.1 := (Finset.mem_filter.mp hk₁).2
    have h2 : j.1 ≤ k₂.1 := (Finset.mem_filter.mp hk₂).2
    exact Fin.ext (by omega)
  · have ha' : a < t - j.1 := Finset.mem_range.mp ha
    refine ⟨⟨j.1 + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change j.1 ≤ j.1 + a
      omega
    · dsimp only
      omega

/-- Suffix-count characterization of partial parking functions: `x : Fin s → Fin t` is a partial
parking function if and only if for every spot `j : Fin t`, at most `t - j.1` cars prefer a spot
`≥ j`. -/
theorem isPartialParkingFunction_iff_card_ge_le {s t : ℕ} (x : Fin s → Fin t) :
    IsPartialParkingFunction x ↔
      ∀ j : Fin t, (Finset.univ.filter fun i : Fin s ↦ j ≤ x i).card ≤ t - j.1 := by
  constructor
  · intro hx j
    rw [← card_filter_ge_fin j]
    refine Finset.card_le_card_of_injOn (fun i ↦ (parkOutcome x i).getD j)
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hx i)
      have hspec := (parkOutcome_eq_some_iff x i k).mp hk
      have hji : j ≤ x i := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hk,
        Option.getD_some]
      exact hji.trans hspec.2.1
    · obtain ⟨k₁, hk₁⟩ := Option.isSome_iff_exists.mp (hx i₁)
      obtain ⟨k₂, hk₂⟩ := Option.isSome_iff_exists.mp (hx i₂)
      simp only [hk₁, hk₂, Option.getD_some] at h
      exact eq_of_parkOutcome_eq_some hk₁ (h ▸ hk₂)
  · intro hcard
    by_contra hnot
    rw [isPartialParkingFunction_iff] at hnot
    push Not at hnot
    obtain ⟨i, hnone⟩ := hnot
    have hpo_none : parkOutcome x i = none := Option.not_isSome_iff_eq_none.mp hnone
    have hocc_ge : ∀ k : Fin t, x i ≤ k → k ∈ parkPrefixOccupied x i.1 := by
      intro k hk
      by_contra hknot
      let avail := Finset.univ.filter fun j : Fin t ↦ x i ≤ j ∧ j ∉ parkPrefixOccupied x i.1
      have hne : avail.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hknot⟩⟩
      rw [parkOutcome, dite_eq_left hne] at hpo_none
      cases hpo_none
    let E := Finset.univ.filter fun k : Fin t ↦ k < x i ∧ k ∉ parkPrefixOccupied x i.1
    let j : Fin t :=
      if hE : E.Nonempty then
        ⟨(E.max' hE).1 + 1, by
          have hmem := (Finset.mem_filter.mp (Finset.max'_mem E hE)).2.1
          exact lt_of_le_of_lt hmem (x i).isLt⟩
      else ⟨0, (x i).pos⟩
    have hj_le_xi : j ≤ x i := by
      change j.1 ≤ (x i).1
      dsimp only [j]
      split_ifs with hE
      · exact (Finset.mem_filter.mp (Finset.max'_mem E hE)).2.1
      · exact Nat.zero_le _
    have hocc_j : ∀ k : Fin t, j ≤ k → k ∈ parkPrefixOccupied x i.1 := by
      intro k hjk
      rcases le_or_gt (x i) k with hge | hlt
      · exact hocc_ge k hge
      · by_contra hknot
        have hkE : k ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt, hknot⟩
        have hE : E.Nonempty := ⟨k, hkE⟩
        have hkle : k ≤ E.max' hE := Finset.le_max' E k hkE
        have hjle : (E.max' hE).1 + 1 ≤ k.1 := by
          change j.1 ≤ k.1 at hjk
          simpa [j, hE] using hjk
        have : k.1 ≤ (E.max' hE).1 := hkle
        omega
    have hcar_ge_j : ∀ k : Fin t, j ≤ k →
        ∃ r : Fin s, r.1 < i.1 ∧ parkOutcome x r = some k ∧ j ≤ x r := by
      intro k hjk
      obtain ⟨r, hrlt, hpo⟩ := (mem_parkPrefixOccupied_iff x i.1 k).mp (hocc_j k hjk)
      refine ⟨r, hrlt, hpo, ?_⟩
      by_cases hE : E.Nonempty
      · have hm_mem := Finset.max'_mem E hE
        have hm_not : E.max' hE ∉ parkPrefixOccupied x i.1 := (Finset.mem_filter.mp hm_mem).2.2
        have hm_not_r : E.max' hE ∉ parkPrefixOccupied x r.1 := fun hmem ↦
          hm_not (parkPrefixOccupied_mono x hrlt.le hmem)
        have hspec := (parkOutcome_eq_some_iff x r k).mp hpo
        by_contra hxr_lt
        have hxr_le_m : x r ≤ E.max' hE := by
          have : (x r).1 < j.1 := not_le.mp hxr_lt
          change (x r).1 ≤ (E.max' hE).1
          simp only [j, hE, ↓reduceDIte] at this
          omega
        have hk_le_m : k ≤ E.max' hE := by
          by_contra hm_lt_k
          exact hm_not_r (hspec.2.2 (E.max' hE) hxr_le_m (not_le.mp hm_lt_k))
        have hj_le_k : (E.max' hE).1 + 1 ≤ k.1 := by
          change j.1 ≤ k.1 at hjk
          simpa [j, hE] using hjk
        have : k.1 ≤ (E.max' hE).1 := hk_le_m
        omega
      · simp only [j, hE, ↓reduceDIte]
        exact Nat.zero_le _
    let R := Finset.univ.filter fun r : Fin s ↦ r.1 < i.1 ∧ j ≤ x r
    let A := Finset.univ.filter fun k : Fin t ↦ j ≤ k
    have hsubA : A ⊆ R.image (fun r ↦ (parkOutcome x r).getD j) := fun k hk ↦ by
      obtain ⟨r, hrlt, hpo, hjxr⟩ := hcar_ge_j k (Finset.mem_filter.mp hk).2
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt, hjxr⟩,
        by simp [hpo]⟩
    have hA_le_R : t - j.1 ≤ R.card := by
      rw [← card_filter_ge_fin j]
      exact (Finset.card_le_card hsubA).trans Finset.card_image_le
    have hR_ssub : R ⊂ Finset.univ.filter fun r : Fin s ↦ j ≤ x r := by
      rw [Finset.ssubset_iff_of_subset (fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.2⟩)]
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj_le_xi⟩, fun hiR ↦ by
        have := (Finset.mem_filter.mp hiR).2.1; omega⟩
    have hR_lt := Finset.card_lt_card hR_ssub
    have hle := hcard j
    omega

/-- Any partial parking function of `s` cars on `t` spots satisfies `s ≤ t`. -/
theorem IsPartialParkingFunction.le {s t : ℕ} {x : Fin s → Fin t}
    (hx : IsPartialParkingFunction x) : s ≤ t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le t
  · have ht : 0 < t := (x ⟨0, hs⟩).pos
    have hcard := (isPartialParkingFunction_iff_card_ge_le x).mp hx ⟨0, ht⟩
    have hfull : (Finset.univ.filter fun i : Fin s ↦ (⟨0, ht⟩ : Fin t) ≤ x i) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      exact Nat.zero_le _
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
    simpa using hcard

/-- Partial parking functions are invariant under permuting the car indices. -/
@[simp, grind =]
theorem isPartialParkingFunction_comp_equiv {s t : ℕ} (x : Fin s → Fin t)
    (σ : Equiv.Perm (Fin s)) :
    IsPartialParkingFunction (x ∘ σ) ↔ IsPartialParkingFunction x := by
  have hcard : ∀ j : Fin t,
      (Finset.univ.filter fun i : Fin s ↦ j ≤ x (σ i)).card =
        (Finset.univ.filter fun i : Fin s ↦ j ≤ x i).card := fun j ↦
    Finset.card_equiv σ fun i ↦ by simp
  simp only [isPartialParkingFunction_iff_card_ge_le, Function.comp_apply, hcard]

/-- A preference vector `x : Fin n → Fin n` is a partial parking function on `n` spots if and
only if it is a classical parking function. -/
theorem isPartialParkingFunction_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    IsPartialParkingFunction x ↔ IsParkingFunction x := by
  rw [isPartialParkingFunction_iff_card_ge_le, isParkingFunction_iff_card_lt_ge]
  constructor
  · intro h k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hfull : (Finset.univ.filter fun i : Fin k ↦ (x i : ℕ) < k) = Finset.univ := by
        ext i
        simp
      rw [hfull, Finset.card_univ, Fintype.card_fin]
    · have hj := h ⟨k, hlt⟩
      have hpart :
          (Finset.univ.filter fun i : Fin n ↦ (⟨k, hlt⟩ : Fin n) ≤ x i).card +
            (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < k).card = n := by
        have hcompl :
            (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < k) =
              Finset.univ.filter fun i : Fin n ↦ ¬ (⟨k, hlt⟩ : Fin n) ≤ x i := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le]
        rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      dsimp only at hj
      omega
  · intro h j
    have hj := h j.1 j.isLt.le
    have hpart :
        (Finset.univ.filter fun i : Fin n ↦ j ≤ x i).card +
          (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < j.1).card = n := by
      have hcompl :
          (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < j.1) =
            Finset.univ.filter fun i : Fin n ↦ ¬ j ≤ x i := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le]
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega

/-- The finset of partial parking functions with `s = t = n` equals `parkingFunctions n`. -/
theorem partialParkingFunctions_self (n : ℕ) :
    partialParkingFunctions n n = parkingFunctions n := by
  ext x
  simp [isPartialParkingFunction_iff_isParkingFunction]

end SequentialParking

/-! ### Totalized parked spot, lucky cars, lucky spots, and joint statistics -/

section LuckyCarsAndSpots

/-- The totalized spot in which car `i` parks under `x : Fin n → Fin n` (defaulting to `x i` if
the car exits). -/
@[nolint defsWithUnderscore]
def parkedSpot {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Fin n :=
  (parkOutcome x i).getD (x i)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.parkedSpot`. -/
theorem parkedSpot_def {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    parkedSpot x i = (parkOutcome x i).getD (x i) := by
  rw [parkedSpot]

/-- For a parking function `x`, car `i` successfully parks in `parkedSpot x i`. -/
theorem parkOutcome_eq_some_parkedSpot {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (i : Fin n) : parkOutcome x i = some (parkedSpot x i) := by
  have hsome : (parkOutcome x i).isSome :=
    (isPartialParkingFunction_iff_isParkingFunction x).mpr hx i
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  rw [parkedSpot_def, hk, Option.getD_some]

/-- Every car parks at or after its preferred spot. -/
theorem le_parkedSpot {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    x i ≤ parkedSpot x i := by
  rw [parkedSpot_def]
  cases hpo : parkOutcome x i with
  | none => simp
  | some k =>
    rw [Option.getD_some]
    exact ((parkOutcome_eq_some_iff x i k).mp hpo).2.1

/-- The parked-spot map of a parking function is injective. -/
theorem parkedSpot_injective {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    Function.Injective (parkedSpot x) := by
  intro i₁ i₂ h
  have h₁ := parkOutcome_eq_some_parkedSpot hx i₁
  have h₂ := parkOutcome_eq_some_parkedSpot hx i₂
  exact eq_of_parkOutcome_eq_some h₁ (h ▸ h₂)

/-- The parked-spot map of a parking function is bijective. -/
theorem parkedSpot_bijective {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    Function.Bijective (parkedSpot x) :=
  (Fintype.bijective_iff_injective_and_card (parkedSpot x)).mpr
    ⟨parkedSpot_injective hx, rfl⟩

/-- The permutation of `Fin n` sending each car `i` to its parked spot `parkedSpot x i` for a
parking function `x`. -/
@[nolint defsWithUnderscore]
noncomputable def parkedEquiv {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective (parkedSpot x) (parkedSpot_bijective hx)

@[simp]
theorem parkedEquiv_apply {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) (i : Fin n) :
    parkedEquiv hx i = parkedSpot x i := by
  rw [parkedEquiv, Equiv.ofBijective_apply]

@[simp]
theorem parkedSpot_parkedEquiv_symm {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (k : Fin n) : parkedSpot x ((parkedEquiv hx).symm k) = k :=
  (parkedEquiv hx).apply_symm_apply k

/-- Characterization of `parkedSpot x i = k` for a parking function `x`. -/
theorem parkedSpot_eq_iff {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) (i k : Fin n) :
    parkedSpot x i = k ↔
      (∀ r < i, parkedSpot x r ≠ k) ∧ x i ≤ k ∧
        ∀ j : Fin n, x i ≤ j → j < k → ∃ r < i, parkedSpot x r = j := by
  have hmem : ∀ z : Fin n,
      z ∈ parkPrefixOccupied x i.1 ↔ ∃ r : Fin n, r < i ∧ parkedSpot x r = z := by
    intro z
    rw [mem_parkPrefixOccupied_iff]
    refine exists_congr fun r ↦ ?_
    rw [parkOutcome_eq_some_parkedSpot hx r, Option.some.injEq]
    rfl
  constructor
  · intro h
    have hpo : parkOutcome x i = some k := h ▸ parkOutcome_eq_some_parkedSpot hx i
    rcases (parkOutcome_eq_some_iff x i k).mp hpo with ⟨hknot, hxik, hprev⟩
    refine ⟨fun r hr hreq ↦ hknot ((hmem k).mpr ⟨r, hr, hreq⟩), hxik, fun j hxij hjk ↦ ?_⟩
    exact (hmem j).mp (hprev j hxij hjk)
  · rintro ⟨hnot, hxik, hprev⟩
    have hpo : parkOutcome x i = some k := (parkOutcome_eq_some_iff x i k).mpr
      ⟨fun hkmem ↦ by obtain ⟨r, hr, hreq⟩ := (hmem k).mp hkmem; exact hnot r hr hreq,
       hxik, fun j hxij hjk ↦ (hmem j).mpr (hprev j hxij hjk)⟩
    have hpo' := parkOutcome_eq_some_parkedSpot hx i
    rw [hpo] at hpo'
    exact Option.some.inj hpo'.symm

/-- Car `i` is a lucky car for `x : Fin n → Fin n` if it parks in its preferred spot `x i`. -/
@[nolint defsWithUnderscore]
def IsLuckyCar {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Prop :=
  parkOutcome x i = some (x i)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.IsLuckyCar`. -/
theorem isLuckyCar_def {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    IsLuckyCar x i = (parkOutcome x i = some (x i)) := by
  rw [IsLuckyCar]

/-- Characterization of `Papers.arxiv_2412_07873.IsLuckyCar`. -/
theorem isLuckyCar_iff {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    IsLuckyCar x i ↔ parkOutcome x i = some (x i) := by
  rw [IsLuckyCar]

/-- Decidability instance for `Papers.arxiv_2412_07873.IsLuckyCar`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsLuckyCar {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    Decidable (IsLuckyCar x i) :=
  decidable_of_iff (parkOutcome x i = some (x i)) (isLuckyCar_iff x i).symm

/-- The finset of lucky cars for `x : Fin n → Fin n`. -/
@[nolint defsWithUnderscore]
def luckyCars {n : ℕ} (x : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (IsLuckyCar x)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCars`. -/
theorem luckyCars_def {n : ℕ} (x : Fin n → Fin n) :
    luckyCars x = Finset.univ.filter (IsLuckyCar x) := by
  rw [luckyCars]

/-- Membership characterization for `Papers.arxiv_2412_07873.luckyCars`. -/
@[simp, grind =]
theorem mem_luckyCars {n : ℕ} {x : Fin n → Fin n} {i : Fin n} :
    i ∈ luckyCars x ↔ IsLuckyCar x i := by
  simp [luckyCars_def]

/-- Car `i` is lucky if and only if its preferred spot `x i` is unoccupied when car `i`
arrives. -/
theorem isLuckyCar_iff_notMem_parkPrefixOccupied {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    IsLuckyCar x i ↔ x i ∉ parkPrefixOccupied x i.1 := by
  rw [isLuckyCar_iff, parkOutcome_eq_some_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl, fun j hle hlt ↦ absurd (hlt.trans_le hle) (lt_irrefl _)⟩⟩

/-- For a parking function `x`, car `i` is lucky if and only if `parkedSpot x i = x i`. -/
theorem isLuckyCar_iff_parkedSpot_eq {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (i : Fin n) : IsLuckyCar x i ↔ parkedSpot x i = x i := by
  rw [isLuckyCar_iff, parkOutcome_eq_some_parkedSpot hx i, Option.some.injEq]

/-- For a parking function `x`, car `i` is lucky if and only if no earlier car parked in `x i`. -/
theorem isLuckyCar_iff_forall_lt_parkedSpot_ne {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLuckyCar x i ↔ ∀ r < i, parkedSpot x r ≠ x i := by
  rw [isLuckyCar_iff_parkedSpot_eq hx i, parkedSpot_eq_iff hx i (x i)]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl, fun j hle hlt ↦ absurd (hlt.trans_le hle) (lt_irrefl _)⟩⟩

/-- The first car (index `0`) is always lucky. -/
theorem isLuckyCar_of_val_eq_zero {n : ℕ} (x : Fin n → Fin n) {i : Fin n} (hi : i.1 = 0) :
    IsLuckyCar x i := by
  rw [isLuckyCar_iff_notMem_parkPrefixOccupied, hi, parkPrefixOccupied_zero]
  exact Finset.notMem_empty (x i)

/-- Spot `j : Fin n` is a lucky spot for `x : Fin n → Fin n` if some car preferring `j` parks
in spot `j`. -/
@[nolint defsWithUnderscore]
def IsLuckySpot {n : ℕ} (x : Fin n → Fin n) (j : Fin n) : Prop :=
  ∃ i : Fin n, parkOutcome x i = some j ∧ x i = j

/-- Definitional unfolding of `Papers.arxiv_2412_07873.IsLuckySpot`. -/
theorem isLuckySpot_def {n : ℕ} (x : Fin n → Fin n) (j : Fin n) :
    IsLuckySpot x j = ∃ i : Fin n, parkOutcome x i = some j ∧ x i = j := by
  rw [IsLuckySpot]

/-- Characterization of `Papers.arxiv_2412_07873.IsLuckySpot`. -/
theorem isLuckySpot_iff {n : ℕ} (x : Fin n → Fin n) (j : Fin n) :
    IsLuckySpot x j ↔ ∃ i : Fin n, parkOutcome x i = some j ∧ x i = j := by
  rw [IsLuckySpot]

/-- Decidability instance for `Papers.arxiv_2412_07873.IsLuckySpot`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsLuckySpot {n : ℕ} (x : Fin n → Fin n) (j : Fin n) :
    Decidable (IsLuckySpot x j) :=
  decidable_of_iff (∃ i : Fin n, parkOutcome x i = some j ∧ x i = j)
    (isLuckySpot_iff x j).symm

/-- The finset of lucky spots for `x : Fin n → Fin n`. -/
@[nolint defsWithUnderscore]
def luckySpots {n : ℕ} (x : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (IsLuckySpot x)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckySpots`. -/
theorem luckySpots_def {n : ℕ} (x : Fin n → Fin n) :
    luckySpots x = Finset.univ.filter (IsLuckySpot x) := by
  rw [luckySpots]

/-- Membership characterization for `Papers.arxiv_2412_07873.luckySpots`. -/
@[simp, grind =]
theorem mem_luckySpots {n : ℕ} {x : Fin n → Fin n} {j : Fin n} :
    j ∈ luckySpots x ↔ IsLuckySpot x j := by
  simp [luckySpots_def]

/-- For a parking function `x`, spot `j` is lucky if and only if some car `i` has
`parkedSpot x i = j` and `x i = j`. -/
theorem isLuckySpot_iff_exists_parkedSpot {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (j : Fin n) : IsLuckySpot x j ↔ ∃ i : Fin n, parkedSpot x i = j ∧ x i = j := by
  rw [isLuckySpot_iff]
  refine exists_congr fun i ↦ ?_
  rw [parkOutcome_eq_some_parkedSpot hx i, Option.some.injEq]

/-- Spot `j` is lucky for `x` if and only if some lucky car `i` prefers spot `j`. -/
theorem isLuckySpot_iff_exists_isLuckyCar {n : ℕ} (x : Fin n → Fin n) (j : Fin n) :
    IsLuckySpot x j ↔ ∃ i : Fin n, IsLuckyCar x i ∧ x i = j := by
  rw [isLuckySpot_iff]
  refine exists_congr fun i ↦ ?_
  rw [isLuckyCar_iff]
  exact ⟨fun ⟨hpo, hxi⟩ ↦ ⟨hxi.symm ▸ hpo, hxi⟩, fun ⟨hpo, hxi⟩ ↦ ⟨hxi ▸ hpo, hxi⟩⟩

/-- In any parking function on `n ≥ 1` spots, spot `0` is always a lucky spot. -/
theorem isLuckySpot_zero {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) (hn : 0 < n) :
    IsLuckySpot x ⟨0, hn⟩ := by
  obtain ⟨i, hi⟩ := (parkedSpot_bijective hx).2 ⟨0, hn⟩
  have hle : x i ≤ ⟨0, hn⟩ := hi ▸ le_parkedSpot x i
  have hxi : x i = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
  exact (isLuckySpot_iff_exists_parkedSpot hx ⟨0, hn⟩).mpr ⟨i, hi, hxi⟩

/-- The set of lucky spots equals the image of the set of lucky cars under `x`. -/
theorem luckySpots_eq_image_luckyCars {n : ℕ} (x : Fin n → Fin n) :
    luckySpots x = (luckyCars x).image x := by
  ext j
  simp only [mem_luckySpots, isLuckySpot_iff_exists_isLuckyCar, Finset.mem_image, mem_luckyCars]

/-- The preference map `x` is injective on `luckyCars x`. -/
theorem injOn_luckyCars {n : ℕ} (x : Fin n → Fin n) :
    Set.InjOn x (luckyCars x) := by
  intro i₁ hi₁ i₂ hi₂ h
  have h₁ : parkOutcome x i₁ = some (x i₁) := (isLuckyCar_iff x i₁).mp (mem_luckyCars.mp hi₁)
  have h₂ : parkOutcome x i₂ = some (x i₂) := (isLuckyCar_iff x i₂).mp (mem_luckyCars.mp hi₂)
  exact eq_of_parkOutcome_eq_some h₁ (h ▸ h₂)

/-- For any preference vector `x : Fin n → Fin n`, the number of lucky cars equals the number of
lucky spots. -/
@[simp, grind =]
theorem card_luckyCars_eq_card_luckySpots {n : ℕ} (x : Fin n → Fin n) :
    (luckyCars x).card = (luckySpots x).card := by
  rw [luckySpots_eq_image_luckyCars, Finset.card_image_of_injOn (injOn_luckyCars x)]

/-- Across all parking functions of length `n`, the `m`-th power sums of the number of lucky cars
and the number of lucky spots are equal. -/
theorem sum_pow_card_luckyCars_eq_luckySpots (n m : ℕ) :
    (∑ x ∈ parkingFunctions n, ((luckyCars x).card : ℚ) ^ m) =
      ∑ x ∈ parkingFunctions n, ((luckySpots x).card : ℚ) ^ m := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [card_luckyCars_eq_card_luckySpots]

/-- Under the uniform distribution on `parkingFunctions n`, all `m`-th moments of the number of
lucky cars and the number of lucky spots are equal. -/
theorem expectation_pow_card_luckyCars_eq_luckySpots (n m : ℕ) :
    (∑ x ∈ parkingFunctions n, ((luckyCars x).card : ℚ) ^ m) /
        ((parkingFunctions n).card : ℚ) =
      (∑ x ∈ parkingFunctions n, ((luckySpots x).card : ℚ) ^ m) /
        ((parkingFunctions n).card : ℚ) := by
  rw [sum_pow_card_luckyCars_eq_luckySpots]

/-- The 0-indexed preference vector `![1, 3, 1, 2, 0]` (corresponding to `(2, 4, 2, 3, 1)`) is a
parking function. -/
theorem isParkingFunction_fig1 : IsParkingFunction (![1, 3, 1, 2, 0] : Fin 5 → Fin 5) := by
  rw [← isPartialParkingFunction_iff_isParkingFunction]
  decide

/-- The lucky cars for `![1, 3, 1, 2, 0]` are cars `0`, `1`, and `4`. -/
theorem luckyCars_fig1 : luckyCars (![1, 3, 1, 2, 0] : Fin 5 → Fin 5) = {0, 1, 4} := by
  decide

/-- The lucky spots for `![1, 3, 1, 2, 0]` are spots `0`, `1`, and `3`. -/
theorem luckySpots_fig1 : luckySpots (![1, 3, 1, 2, 0] : Fin 5 → Fin 5) = {0, 1, 3} := by
  decide

/-- The number of parking functions of length `n` in which car `i` prefers spot `j` and is
lucky. -/
@[nolint defsWithUnderscore]
def luckyCarSpotCount (n : ℕ) (i j : Fin n) : ℕ :=
  ((parkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCarSpotCount`. -/
theorem luckyCarSpotCount_def (n : ℕ) (i j : Fin n) :
    luckyCarSpotCount n i j =
      ((parkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i).card := by
  rw [luckyCarSpotCount]

/-- The number of parking functions of length `n` in which car `i` is lucky. -/
@[nolint defsWithUnderscore]
def luckyCarCount (n : ℕ) (i : Fin n) : ℕ :=
  ((parkingFunctions n).filter fun x ↦ IsLuckyCar x i).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCarCount`. -/
theorem luckyCarCount_def (n : ℕ) (i : Fin n) :
    luckyCarCount n i = ((parkingFunctions n).filter fun x ↦ IsLuckyCar x i).card := by
  rw [luckyCarCount]

/-- Summing `luckyCarSpotCount n i j` over all spots `j` gives `luckyCarCount n i`. -/
theorem sum_luckyCarSpotCount_right (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, luckyCarSpotCount n i j = luckyCarCount n i := by
  simp only [luckyCarSpotCount_def, luckyCarCount_def]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun j ↦ (parkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i) := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, hx, _, hlucky⟩ ↦ ⟨hx, hlucky⟩, fun ⟨hx, hlucky⟩ ↦ ⟨x i, hx, rfl, hlucky⟩⟩

/-- The number of parking functions of length `n` in which spot `j` is lucky. -/
@[nolint defsWithUnderscore]
def luckySpotCount (n : ℕ) (j : Fin n) : ℕ :=
  ((parkingFunctions n).filter fun x ↦ IsLuckySpot x j).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckySpotCount`. -/
theorem luckySpotCount_def (n : ℕ) (j : Fin n) :
    luckySpotCount n j = ((parkingFunctions n).filter fun x ↦ IsLuckySpot x j).card := by
  rw [luckySpotCount]

/-- Summing `luckyCarSpotCount n i j` over all cars `i` gives `luckySpotCount n j`. -/
theorem sum_luckyCarSpotCount_left (n : ℕ) (j : Fin n) :
    ∑ i : Fin n, luckyCarSpotCount n i j = luckySpotCount n j := by
  simp only [luckyCarSpotCount_def, luckySpotCount_def]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun i ↦ (parkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨_, hxi₁, hl₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hxi₂, hl₂⟩ := Finset.mem_filter.mp hx₂
    exact injOn_luckyCars x (mem_luckyCars.mpr hl₁) (mem_luckyCars.mpr hl₂) (hxi₁.trans hxi₂.symm)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
    isLuckySpot_iff_exists_isLuckyCar]
  exact ⟨fun ⟨i, hx, hxi, hl⟩ ↦ ⟨hx, ⟨i, hl, hxi⟩⟩, fun ⟨hx, ⟨i, hl, hxi⟩⟩ ↦ ⟨i, hx, hxi, hl⟩⟩

/-- The number of parking functions of length `n` having exactly `k` lucky cars. -/
@[nolint defsWithUnderscore]
def luckyCarDistCount (n k : ℕ) : ℕ :=
  ((parkingFunctions n).filter fun x ↦ (luckyCars x).card = k).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCarDistCount`. -/
theorem luckyCarDistCount_def (n k : ℕ) :
    luckyCarDistCount n k = ((parkingFunctions n).filter fun x ↦ (luckyCars x).card = k).card := by
  rw [luckyCarDistCount]

/-- `luckyCarDistCount n k` equally counts parking functions with `k` lucky spots. -/
theorem luckyCarDistCount_eq_filter_luckySpots (n k : ℕ) :
    luckyCarDistCount n k =
      ((parkingFunctions n).filter fun x ↦ (luckySpots x).card = k).card := by
  simp only [luckyCarDistCount_def, card_luckyCars_eq_card_luckySpots]

/-- Summing `luckyCarDistCount n k` over `0 ≤ k ≤ n` yields `(parkingFunctions n).card`. -/
theorem sum_luckyCarDistCount (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), luckyCarDistCount n k = (parkingFunctions n).card := by
  simp only [luckyCarDistCount_def]
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1))
      (fun k ↦ (parkingFunctions n).filter fun x ↦ (luckyCars x).card = k) := by
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦
    ⟨(luckyCars x).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (luckyCars x)),
      hx, rfl⟩⟩

/-- When `1 ≤ n`, no parking function has `0` lucky cars. -/
theorem luckyCarDistCount_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    luckyCarDistCount n 0 = 0 := by
  rw [luckyCarDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hcard
  have hpos : 0 < (luckyCars x).card :=
    Finset.card_pos.mpr ⟨⟨0, hn⟩, mem_luckyCars.mpr (isLuckyCar_of_val_eq_zero x rfl)⟩
  omega

/-- When `1 ≤ n`, summing `luckyCarDistCount n k` over `1 ≤ k ≤ n` yields
`(parkingFunctions n).card`. -/
theorem sum_luckyCarDistCount_Icc {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, luckyCarDistCount n k = (parkingFunctions n).card := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum := sum_luckyCarDistCount n
  rw [hsplit, Finset.sum_insert (by simp), luckyCarDistCount_zero_of_pos hn, zero_add] at hsum
  exact hsum

end LuckyCarsAndSpots


end Papers.arxiv_2412_07873
