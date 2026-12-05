module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import Papers.arxiv_2411_12659.InducedPaths

/-!
# Admissible, Good, and Bad Induced Paths

This module formalizes the admissible/good/bad induced-path hierarchy and path-counting bounds in
Section 3 of Ding, Gao, Liu, Luan, and Sun, *"Induced even cycles in locally sparse graphs"*
(`arXiv:2411.12659v1`), using only standard Lean axioms (`Papers.arxiv_2411_12659.InducedPaths`
and `Papers.arxiv_2411_12659.PathCounting` hold the preceding parts of Section 3.1):

1. **Admissible, good, and bad induced paths**:
   `Papers.arxiv_2411_12659.admissibleInducedPathFinsets`,
   `Papers.arxiv_2411_12659.goodInducedPathFinsets`,
   `Papers.arxiv_2411_12659.badInducedPathFinsets`, and
   `Papers.arxiv_2411_12659.badAdmissibleInducedPathFinsets`, together with their corresponding
   membership predicates (`IsAdmissibleInducedPath`, `IsGoodInducedPath`, `IsBadInducedPath`,
   `IsBadAdmissibleInducedPath`) and recursive characterizations.
2. **Subpath inheritance and good-path upper bound**:
   proper-subpath goodness inheritance
   (`Papers.arxiv_2411_12659.mem_goodInducedPathFinsets_of_subpath`) and the upper bound
   `|V| ^ 2 * (L * t) ^ (s - 1)` on good `s`-paths
   (`Papers.arxiv_2411_12659.card_goodInducedPathFinsets_le`).
3. **Bad admissible congestion and recursive bad-path bound**:
   endpoint congestion (`Papers.arxiv_2411_12659.lt_card_badAdmissible_same_endpoints`),
   starting-vertex selection (`Papers.arxiv_2411_12659.exists_start_card_badAdmissible_ge`), and
   the recursive upper bound on bad `s`-paths
   (`Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_add`).

## Main declarations

* `Papers.arxiv_2411_12659.admissibleInducedPathFinsets`,
  `Papers.arxiv_2411_12659.goodInducedPathFinsets`,
  `Papers.arxiv_2411_12659.badInducedPathFinsets`,
  `Papers.arxiv_2411_12659.badAdmissibleInducedPathFinsets`,
  `Papers.arxiv_2411_12659.IsAdmissibleInducedPath`,
  `Papers.arxiv_2411_12659.IsGoodInducedPath`,
  `Papers.arxiv_2411_12659.IsBadInducedPath`,
  `Papers.arxiv_2411_12659.IsBadAdmissibleInducedPath`.
* `Papers.arxiv_2411_12659.mem_goodInducedPathFinsets_of_subpath`,
  `Papers.arxiv_2411_12659.card_good_same_endpoints_le`,
  `Papers.arxiv_2411_12659.card_goodInducedPathFinsets_le`.
* `Papers.arxiv_2411_12659.badAdmissible_filter_endpoints_eq_admissible_filter_endpoints`,
  `Papers.arxiv_2411_12659.lt_card_badAdmissible_same_endpoints`,
  `Papers.arxiv_2411_12659.exists_start_card_badAdmissible_ge`,
  `Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_add`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 3):
* : `Papers.arxiv_2411_12659.admissibleInducedPathFinsets`,
  `Papers.arxiv_2411_12659.goodInducedPathFinsets`,
  `Papers.arxiv_2411_12659.badInducedPathFinsets`,
  `Papers.arxiv_2411_12659.badAdmissibleInducedPathFinsets`,
  `Papers.arxiv_2411_12659.IsAdmissibleInducedPath`,
  `Papers.arxiv_2411_12659.IsGoodInducedPath`,
  `Papers.arxiv_2411_12659.IsBadInducedPath`,
  `Papers.arxiv_2411_12659.IsBadAdmissibleInducedPath`,
  `Papers.arxiv_2411_12659.admissibleInducedPathFinsets_two`,
  `Papers.arxiv_2411_12659.mem_goodInducedPathFinsets_of_subpath`,
  `Papers.arxiv_2411_12659.card_good_same_endpoints_le`,
  `Papers.arxiv_2411_12659.card_goodInducedPathFinsets_le`,
  `Papers.arxiv_2411_12659.badAdmissible_filter_endpoints_eq_admissible_filter_endpoints`,
  `Papers.arxiv_2411_12659.lt_card_badAdmissible_same_endpoints`,
  `Papers.arxiv_2411_12659.exists_start_card_badAdmissible_ge`,
  `Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

section AdmissibleAndGoodPaths

variable {V : Type*}

private noncomputable def admGoodStep [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ)
    (prevGood : Finset (Finset V)) : Finset (Finset V) × Finset (Finset V) := by
  classical
  let adm := (inducedPathFinsets G (s + 1)).filter fun S ↦
    ∀ S' ∈ inducedPathFinsets G s, S' ⊆ S → S' ∈ prevGood
  let good := adm.filter fun S ↦
    (#(adm.filter fun S' ↦ inducedPathEndpoints G S' = inducedPathEndpoints G S) : ℝ) ≤
      (L * t) ^ s
  exact (adm, good)

private noncomputable def admGoodPair [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    ℕ → Finset (Finset V) × Finset (Finset V)
  | 0 => (inducedPathFinsets G 0, inducedPathFinsets G 0)
  | s + 1 =>
      if s = 0 then (inducedPathFinsets G 1, inducedPathFinsets G 1)
      else admGoodStep G L t s (admGoodPair G L t s).2

/-- Finset of `(L, t)`-admissible induced `s`-paths in `G`. -/
noncomputable def admissibleInducedPathFinsets [Fintype V] (G : SimpleGraph V) (L t : ℝ)
    (s : ℕ) : Finset (Finset V) := (admGoodPair G L t s).1

/-- Finset of `(L, t)`-good induced `s`-paths in `G`. -/
noncomputable def goodInducedPathFinsets [Fintype V] (G : SimpleGraph V) (L t : ℝ)
    (s : ℕ) : Finset (Finset V) := (admGoodPair G L t s).2

/-- Finset of `(L, t)`-bad induced `s`-paths in `G`. -/
noncomputable def badInducedPathFinsets [Fintype V] (G : SimpleGraph V) (L t : ℝ)
    (s : ℕ) : Finset (Finset V) := by
  classical exact inducedPathFinsets G s \ goodInducedPathFinsets G L t s

/-- Finset of `(L, t)`-bad admissible induced `s`-paths in `G`. -/
noncomputable def badAdmissibleInducedPathFinsets [Fintype V] (G : SimpleGraph V) (L t : ℝ)
    (s : ℕ) : Finset (Finset V) := by
  classical exact admissibleInducedPathFinsets G L t s \ goodInducedPathFinsets G L t s

/-- Predicate asserting that `S` is an `(L, t)`-admissible induced `s`-path in `G`. -/
def IsAdmissibleInducedPath [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) (S : Finset V) :
    Prop := S ∈ admissibleInducedPathFinsets G L t s

/-- Definitional expansion of `Papers.arxiv_2411_12659.IsAdmissibleInducedPath`. -/
theorem isAdmissibleInducedPath_def [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ)
    (S : Finset V) :
    IsAdmissibleInducedPath G L t s S = (S ∈ admissibleInducedPathFinsets G L t s) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2411_12659.IsAdmissibleInducedPath`. -/
@[simp, grind =]
theorem isAdmissibleInducedPath_iff [Fintype V] {G : SimpleGraph V} {L t : ℝ} {s : ℕ}
    {S : Finset V} :
    IsAdmissibleInducedPath G L t s S ↔ S ∈ admissibleInducedPathFinsets G L t s :=
  Iff.rfl

/-- Predicate asserting that `S` is an `(L, t)`-good induced `s`-path in `G`. -/
def IsGoodInducedPath [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) (S : Finset V) : Prop :=
  S ∈ goodInducedPathFinsets G L t s

/-- Definitional expansion of `Papers.arxiv_2411_12659.IsGoodInducedPath`. -/
theorem isGoodInducedPath_def [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) (S : Finset V) :
    IsGoodInducedPath G L t s S = (S ∈ goodInducedPathFinsets G L t s) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2411_12659.IsGoodInducedPath`. -/
@[simp, grind =]
theorem isGoodInducedPath_iff [Fintype V] {G : SimpleGraph V} {L t : ℝ} {s : ℕ} {S : Finset V} :
    IsGoodInducedPath G L t s S ↔ S ∈ goodInducedPathFinsets G L t s :=
  Iff.rfl

/-- Predicate asserting that `S` is an `(L, t)`-bad induced `s`-path in `G`. -/
def IsBadInducedPath [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) (S : Finset V) : Prop :=
  S ∈ badInducedPathFinsets G L t s

/-- Definitional expansion of `Papers.arxiv_2411_12659.IsBadInducedPath`. -/
theorem isBadInducedPath_def [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) (S : Finset V) :
    IsBadInducedPath G L t s S = (S ∈ badInducedPathFinsets G L t s) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2411_12659.IsBadInducedPath`. -/
@[simp, grind =]
theorem isBadInducedPath_iff [Fintype V] {G : SimpleGraph V} {L t : ℝ} {s : ℕ} {S : Finset V} :
    IsBadInducedPath G L t s S ↔ S ∈ badInducedPathFinsets G L t s :=
  Iff.rfl

/-- Predicate asserting that `S` is an `(L, t)`-bad admissible induced `s`-path in `G`. -/
def IsBadAdmissibleInducedPath [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ)
    (S : Finset V) : Prop := S ∈ badAdmissibleInducedPathFinsets G L t s

/-- Definitional expansion of `Papers.arxiv_2411_12659.IsBadAdmissibleInducedPath`. -/
theorem isBadAdmissibleInducedPath_def [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ)
    (S : Finset V) :
    IsBadAdmissibleInducedPath G L t s S = (S ∈ badAdmissibleInducedPathFinsets G L t s) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2411_12659.IsBadAdmissibleInducedPath`. -/
@[simp, grind =]
theorem isBadAdmissibleInducedPath_iff [Fintype V] {G : SimpleGraph V} {L t : ℝ} {s : ℕ}
    {S : Finset V} :
    IsBadAdmissibleInducedPath G L t s S ↔ S ∈ badAdmissibleInducedPathFinsets G L t s :=
  Iff.rfl

/-- Every induced `0`-path is admissible. -/
@[simp, grind =]
theorem admissibleInducedPathFinsets_zero [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    admissibleInducedPathFinsets G L t 0 = inducedPathFinsets G 0 := by
  rfl

/-- Every induced `1`-path is admissible. -/
@[simp, grind =]
theorem admissibleInducedPathFinsets_one [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    admissibleInducedPathFinsets G L t 1 = inducedPathFinsets G 1 := by
  rfl

/-- Every induced `0`-path is good. -/
@[simp, grind =]
theorem goodInducedPathFinsets_zero [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    goodInducedPathFinsets G L t 0 = inducedPathFinsets G 0 := by
  rfl

/-- Every induced `1`-path is good. -/
@[simp, grind =]
theorem goodInducedPathFinsets_one [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    goodInducedPathFinsets G L t 1 = inducedPathFinsets G 1 := by
  rfl

/-- Definitional expansion of `Papers.arxiv_2411_12659.badInducedPathFinsets`. -/
theorem badInducedPathFinsets_def [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) :
    badInducedPathFinsets G L t s = by
      classical exact inducedPathFinsets G s \ goodInducedPathFinsets G L t s := by
  rfl

/-- Definitional expansion of `Papers.arxiv_2411_12659.badAdmissibleInducedPathFinsets`. -/
theorem badAdmissibleInducedPathFinsets_def [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) :
    badAdmissibleInducedPathFinsets G L t s = by
      classical exact admissibleInducedPathFinsets G L t s \ goodInducedPathFinsets G L t s := by
  rfl

/-- Membership characterization for `Papers.arxiv_2411_12659.badInducedPathFinsets`. -/
@[simp, grind =]
theorem mem_badInducedPathFinsets [Fintype V] {G : SimpleGraph V} {L t : ℝ} {s : ℕ}
    {S : Finset V} :
    S ∈ badInducedPathFinsets G L t s ↔
      S ∈ inducedPathFinsets G s ∧ S ∉ goodInducedPathFinsets G L t s := by
  classical
  rw [badInducedPathFinsets_def]
  exact mem_sdiff

/-- Membership characterization for `Papers.arxiv_2411_12659.badAdmissibleInducedPathFinsets`. -/
@[simp, grind =]
theorem mem_badAdmissibleInducedPathFinsets [Fintype V] {G : SimpleGraph V} {L t : ℝ} {s : ℕ}
    {S : Finset V} :
    S ∈ badAdmissibleInducedPathFinsets G L t s ↔
      S ∈ admissibleInducedPathFinsets G L t s ∧ S ∉ goodInducedPathFinsets G L t s := by
  classical
  rw [badAdmissibleInducedPathFinsets_def]
  exact mem_sdiff

/-- There are no bad induced `1`-paths. -/
@[simp]
theorem badInducedPathFinsets_one [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    badInducedPathFinsets G L t 1 = ∅ := by ext S; simp

/-- There are no bad admissible induced `1`-paths. -/
@[simp]
theorem badAdmissibleInducedPathFinsets_one [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    badAdmissibleInducedPathFinsets G L t 1 = ∅ := by ext S; simp

/-- Recursive characterization of `admissibleInducedPathFinsets G L t (m + 2)`. -/
theorem mem_admissibleInducedPathFinsets_add_two [Fintype V] {G : SimpleGraph V} {L t : ℝ}
    {m : ℕ} {S : Finset V} :
    S ∈ admissibleInducedPathFinsets G L t (m + 2) ↔
      S ∈ inducedPathFinsets G (m + 2) ∧
        ∀ S' ∈ inducedPathFinsets G (m + 1), S' ⊆ S →
          S' ∈ goodInducedPathFinsets G L t (m + 1) := by
  classical
  have hpair : admGoodPair G L t (m + 2) =
      admGoodStep G L t (m + 1) (goodInducedPathFinsets G L t (m + 1)) := by
    change (if m + 1 = 0 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
  change S ∈ (admGoodPair G L t (m + 2)).1 ↔ _
  rw [hpair]; dsimp only [admGoodStep]; rw [mem_filter]

/-- Recursive characterization of `goodInducedPathFinsets G L t (m + 2)` under
`[DecidableEq V]`. -/
theorem mem_goodInducedPathFinsets_add_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t : ℝ} {m : ℕ} {S : Finset V} :
    S ∈ goodInducedPathFinsets G L t (m + 2) ↔
      S ∈ admissibleInducedPathFinsets G L t (m + 2) ∧
        (#((admissibleInducedPathFinsets G L t (m + 2)).filter
          fun S' ↦ inducedPathEndpoints G S' = inducedPathEndpoints G S) : ℝ) ≤
            (L * t) ^ (m + 1) := by
  classical
  have hpair : admGoodPair G L t (m + 2) =
      admGoodStep G L t (m + 1) (goodInducedPathFinsets G L t (m + 1)) := by
    change (if m + 1 = 0 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
  have hadm : admissibleInducedPathFinsets G L t (m + 2) =
      (admGoodStep G L t (m + 1) (goodInducedPathFinsets G L t (m + 1))).1 :=
    congrArg Prod.fst hpair
  change S ∈ (admGoodPair G L t (m + 2)).2 ↔ _
  rw [hpair, hadm]; dsimp only [admGoodStep]; rw [mem_filter]
  exact and_congr_right fun _ ↦ (congrArg (· ≤ (L * t) ^ (m + 1)) (congrArg Nat.cast
    (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)))).to_iff

/-- Every admissible induced `s`-path belongs to `inducedPathFinsets G s`. -/
theorem admissibleInducedPathFinsets_subset [Fintype V] (G : SimpleGraph V) (L t : ℝ)
    (s : ℕ) : admissibleInducedPathFinsets G L t s ⊆ inducedPathFinsets G s := by
  rcases s with _ | _ | m
  · exact Subset.rfl
  · exact Subset.rfl
  · exact fun _ hS ↦ (mem_admissibleInducedPathFinsets_add_two.mp hS).1

/-- Every good induced `s`-path is admissible. -/
theorem goodInducedPathFinsets_subset_admissible [Fintype V] (G : SimpleGraph V) (L t : ℝ)
    (s : ℕ) : goodInducedPathFinsets G L t s ⊆ admissibleInducedPathFinsets G L t s := by
  classical
  rcases s with _ | _ | m
  · exact Subset.rfl
  · exact Subset.rfl
  · exact fun _ hS ↦ (mem_goodInducedPathFinsets_add_two.mp hS).1

/-- Every good induced `s`-path belongs to `inducedPathFinsets G s`. -/
theorem goodInducedPathFinsets_subset [Fintype V] (G : SimpleGraph V) (L t : ℝ) (s : ℕ) :
    goodInducedPathFinsets G L t s ⊆ inducedPathFinsets G s :=
  (goodInducedPathFinsets_subset_admissible G L t s).trans
    (admissibleInducedPathFinsets_subset G L t s)

/-- Every induced `2`-path is admissible. -/
@[simp, grind =]
theorem admissibleInducedPathFinsets_two [Fintype V] (G : SimpleGraph V) (L t : ℝ) :
    admissibleInducedPathFinsets G L t 2 = inducedPathFinsets G 2 := by
  ext S
  rw [mem_admissibleInducedPathFinsets_add_two (m := 0), goodInducedPathFinsets_one]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hS' _ ↦ hS'⟩⟩

/-- Every proper induced `i`-subpath (`1 ≤ i < s`) of an admissible `s`-path is good. -/
theorem mem_goodInducedPathFinsets_of_subpath [Fintype V] {G : SimpleGraph V} {L t : ℝ}
    {i s : ℕ} (hi : 1 ≤ i) (his : i < s) {S S' : Finset V}
    (hS : S ∈ admissibleInducedPathFinsets G L t s)
    (hS' : S' ∈ inducedPathFinsets G i) (hsub : S' ⊆ S) :
    S' ∈ goodInducedPathFinsets G L t i := by
  classical
  induction s generalizing S with
  | zero => omega
  | succ s ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ his) with rfl | hi_lt_s
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      exact (mem_admissibleInducedPathFinsets_add_two.mp hS).2 S' hS' hsub
    · obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
      obtain ⟨f, rfl⟩ := IsInducedPathSet.exists_pathEmbedding_eq
        (mem_inducedPathFinsets.mp (admissibleInducedPathFinsets_subset G L t (m + 3) hS))
      rcases not_both_endpoints_mem_of_subpath (by omega : i < m + 3) f
        (mem_inducedPathFinsets.mp hS') hsub with hnot0 | hnots
      · let S'' := Finset.univ.image fun j : Fin ((m + 2) + 1) ↦ f ⟨1 + j.1, by omega⟩
        have hS''_good : S'' ∈ goodInducedPathFinsets G L t (m + 2) :=
          (mem_admissibleInducedPathFinsets_add_two (m := m + 1).mp hS).2 S''
            (mem_inducedPathFinsets_subinterval (by omega : 1 + (m + 2) ≤ m + 3) f)
            (isInducedPathSet_subinterval (by omega : 1 + (m + 2) ≤ m + 3) f).2.1
        refine ih hi_lt_s (goodInducedPathFinsets_subset_admissible G L t (m + 2) hS''_good)
          fun v hv ↦ ?_
        obtain ⟨j, _, rfl⟩ := mem_map.mp (hsub hv)
        have hj0 : j.1 ≠ 0 := fun h0 ↦ hnot0 ((Fin.ext h0 : j = ⟨0, by omega⟩) ▸ hv)
        exact mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, mem_univ _,
          congrArg f (Fin.ext (by dsimp; omega))⟩
      · let S'' := Finset.univ.image fun j : Fin ((m + 2) + 1) ↦ f ⟨0 + j.1, by omega⟩
        have hS''_good : S'' ∈ goodInducedPathFinsets G L t (m + 2) :=
          (mem_admissibleInducedPathFinsets_add_two (m := m + 1).mp hS).2 S''
            (mem_inducedPathFinsets_subinterval (by omega : 0 + (m + 2) ≤ m + 3) f)
            (isInducedPathSet_subinterval (by omega : 0 + (m + 2) ≤ m + 3) f).2.1
        refine ih hi_lt_s (goodInducedPathFinsets_subset_admissible G L t (m + 2) hS''_good)
          fun v hv ↦ ?_
        obtain ⟨j, _, rfl⟩ := mem_map.mp (hsub hv)
        have hjs : j.1 ≠ m + 3 := fun hs' ↦ hnots ((Fin.ext hs' : j = ⟨m + 3, by omega⟩) ▸ hv)
        exact mem_image.mpr ⟨⟨j.1, by omega⟩, mem_univ _, congrArg f (Fin.ext (by dsimp; omega))⟩

/-- At most `(L * t) ^ (s - 1)` good induced `s`-paths (`1 ≤ s`, `0 ≤ L * t`) share a given
endpoint set `{u, v}`. -/
theorem card_good_same_endpoints_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t : ℝ} {s : ℕ} (hs : 1 ≤ s) (u v : V) (hLt : 0 ≤ L * t) :
    (#((goodInducedPathFinsets G L t s).filter
      fun S ↦ inducedPathEndpoints G S = {u, v}) : ℝ) ≤ (L * t) ^ (s - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs_gt1
  · simp only [goodInducedPathFinsets_one, Nat.sub_self, pow_zero]
    have hsub : (inducedPathFinsets G 1).filter (fun S ↦ inducedPathEndpoints G S = {u, v}) ⊆
        {{u, v}} := by
      intro S hS
      obtain ⟨hS_mem, hend⟩ := mem_filter.mp hS
      have hS_ind := mem_inducedPathFinsets.mp hS_mem
      have heq : inducedPathEndpoints G S = S :=
        eq_of_subset_of_card_le hS_ind.inducedPathEndpoints_subset
          (by rw [hS_ind.card_eq, hS_ind.card_inducedPathEndpoints le_rfl])
      rw [mem_singleton, ← heq, hend]
    exact_mod_cast (card_le_card hsub).trans_eq (card_singleton _)
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
    let F := (goodInducedPathFinsets G L t (m + 2)).filter
      fun S ↦ inducedPathEndpoints G S = {u, v}
    by_cases hF : F.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hF
      obtain ⟨hS₀_good, hS₀_end⟩ := mem_filter.mp hS₀
      obtain ⟨_, hS₀_ub⟩ := mem_goodInducedPathFinsets_add_two.mp hS₀_good
      have hsub : F ⊆ (admissibleInducedPathFinsets G L t (m + 2)).filter
          fun S' ↦ inducedPathEndpoints G S' = inducedPathEndpoints G S₀ :=
        fun S hS ↦ mem_filter.mpr
          ⟨goodInducedPathFinsets_subset_admissible G L t (m + 2) (mem_filter.mp hS).1,
            (mem_filter.mp hS).2.trans hS₀_end.symm⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by simpa using hS₀_ub)
    · rw [not_nonempty_iff_eq_empty] at hF
      change (#F : ℝ) ≤ _; rw [hF, card_empty, Nat.cast_zero]; exact pow_nonneg hLt _

/-- Total number of good induced `s`-paths (`1 ≤ s`, `0 ≤ L * t`) is at most
`|V| ^ 2 * (L * t) ^ (s - 1)`. -/
theorem card_goodInducedPathFinsets_le [Fintype V] {G : SimpleGraph V} {L t : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hLt : 0 ≤ L * t) :
    (#(goodInducedPathFinsets G L t s) : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * (L * t) ^ (s - 1) := by
  classical
  let Pairs := (Finset.univ ×ˢ Finset.univ : Finset (V × V))
  have hsub : goodInducedPathFinsets G L t s ⊆ Pairs.biUnion fun p ↦
      (goodInducedPathFinsets G L t s).filter
        fun S ↦ inducedPathEndpoints G S = {p.1, p.2} := by
    intro S hS
    have hS_ind := mem_inducedPathFinsets.mp (goodInducedPathFinsets_subset G L t s hS)
    obtain ⟨u, v, _, hend⟩ := card_eq_two.mp (hS_ind.card_inducedPathEndpoints hs)
    exact mem_biUnion.mpr ⟨(u, v), mem_product.mpr ⟨mem_univ u, mem_univ v⟩,
      mem_filter.mpr ⟨hS, hend⟩⟩
  have h1 : (#(goodInducedPathFinsets G L t s) : ℝ) ≤
      ∑ p ∈ Pairs, (#((goodInducedPathFinsets G L t s).filter
        fun S ↦ inducedPathEndpoints G S = {p.1, p.2}) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : (∑ p ∈ Pairs, (#((goodInducedPathFinsets G L t s).filter
        fun S ↦ inducedPathEndpoints G S = {p.1, p.2}) : ℝ)) ≤
      (#Pairs : ℝ) * (L * t) ^ (s - 1) :=
    (Finset.sum_le_sum fun p _ ↦ card_good_same_endpoints_le hs p.1 p.2 hLt).trans_eq (by simp)
  have hPairs_eq : (#Pairs : ℝ) = (Fintype.card V : ℝ) ^ 2 := by simp [Pairs, sq]
  exact h1.trans (hPairs_eq ▸ h2)

/-- If `S` is a bad admissible induced `s`-path (`2 ≤ s`), then every admissible `s`-path sharing
the same endpoints with `S` is also bad admissible. -/
theorem badAdmissible_filter_endpoints_eq_admissible_filter_endpoints [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L t : ℝ} {s : ℕ} (hs : 2 ≤ s) {S : Finset V}
    (hS : S ∈ badAdmissibleInducedPathFinsets G L t s) :
    (badAdmissibleInducedPathFinsets G L t s).filter
      (fun S' ↦ inducedPathEndpoints G S' = inducedPathEndpoints G S) =
    (admissibleInducedPathFinsets G L t s).filter
      (fun S' ↦ inducedPathEndpoints G S' = inducedPathEndpoints G S) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  obtain ⟨hS_adm, hS_not_good⟩ := mem_badAdmissibleInducedPathFinsets.mp hS
  ext S'
  simp only [mem_filter, mem_badAdmissibleInducedPathFinsets]
  refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨hS'_adm, hend⟩ ↦ ⟨⟨hS'_adm, fun hS'_good ↦ ?_⟩, hend⟩⟩
  obtain ⟨_, hub⟩ := mem_goodInducedPathFinsets_add_two.mp hS'_good
  rw [hend] at hub
  exact hS_not_good (mem_goodInducedPathFinsets_add_two.mpr ⟨hS_adm, hub⟩)

/-- Every bad admissible induced `s`-path (`2 ≤ s`) shares its endpoints with strictly more than
`(L * t) ^ (s - 1)` bad admissible `s`-paths. -/
theorem lt_card_badAdmissible_same_endpoints [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t : ℝ} {s : ℕ} (hs : 2 ≤ s) {S : Finset V}
    (hS : S ∈ badAdmissibleInducedPathFinsets G L t s) :
    (L * t) ^ (s - 1) <
      (#((badAdmissibleInducedPathFinsets G L t s).filter
        fun S' ↦ inducedPathEndpoints G S' = inducedPathEndpoints G S) : ℝ) := by
  rw [badAdmissible_filter_endpoints_eq_admissible_filter_endpoints hs hS]
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  obtain ⟨hS_adm, hS_not_good⟩ := mem_badAdmissibleInducedPathFinsets.mp hS
  by_contra! hle
  exact hS_not_good (mem_goodInducedPathFinsets_add_two.mpr ⟨hS_adm, by simpa using hle⟩)

/-- Pigeonhole starting-vertex lemma: if a nonempty finite graph `G` has at least `B` bad
admissible `s`-paths (`1 ≤ s`), then some vertex `x : V` starts at least `B / |V|` ordered bad
admissible `s`-paths. -/
theorem exists_start_card_badAdmissible_ge [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {L t B : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hB : B ≤ (#(badAdmissibleInducedPathFinsets G L t s) : ℝ)) :
    ∃ x : V, B / (Fintype.card V : ℝ) ≤
      (Nat.card {f : pathGraph (s + 1) ↪g G //
        f ⟨0, by omega⟩ = x ∧
        Finset.univ.map f.toEmbedding ∈ badAdmissibleInducedPathFinsets G L t s} : ℝ) := by
  classical
  let BA := badAdmissibleInducedPathFinsets G L t s
  have hBA_ind : BA ⊆ inducedPathFinsets G s := fun S hS ↦
    admissibleInducedPathFinsets_subset G L t s (mem_badAdmissibleInducedPathFinsets.mp hS).1
  let cnt (x : V) : ℕ := #(BA.filter fun S ↦ x ∈ inducedPathEndpoints G S)
  have hsum : ∑ x : V, cnt x = 2 * #BA := by
    dsimp only [cnt]; simp_rw [card_filter]; rw [Finset.sum_comm]
    have h2 : ∀ S ∈ BA, (∑ x : V, if x ∈ inducedPathEndpoints G S then 1 else 0) = 2 := by
      intro S hS; rw [← card_filter, filter_mem_eq_inter, univ_inter]
      exact (mem_inducedPathFinsets.mp (hBA_ind hS)).card_inducedPathEndpoints hs
    rw [Finset.sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  obtain ⟨x, _, hx_max⟩ := exists_max_image Finset.univ cnt univ_nonempty
  have havg : 2 * #BA ≤ Fintype.card V * cnt x := by
    rw [← hsum]
    exact (Finset.sum_le_sum fun y _ ↦ hx_max y (mem_univ y)).trans_eq (by simp)
  have hbij : Nat.card {f : pathGraph (s + 1) ↪g G //
      f ⟨0, by omega⟩ = x ∧ Finset.univ.map f.toEmbedding ∈ BA} = cnt x := by
    let eqv := pathEmbeddingFixedStartEquiv G hs x
    let eSub : {f : pathGraph (s + 1) ↪g G //
        f ⟨0, by omega⟩ = x ∧ Finset.univ.map f.toEmbedding ∈ BA} ≃
        {S : Finset V // S ∈ BA ∧ x ∈ inducedPathEndpoints G S} :=
      { toFun := fun f ↦
          ⟨Finset.univ.map f.1.toEmbedding, f.2.2,
            (coe_pathEmbeddingFixedStartEquiv_apply G hs x ⟨f.1, f.2.1⟩) ▸
              (eqv ⟨f.1, f.2.1⟩).2.2⟩
        invFun := fun S ↦
          let f := eqv.symm ⟨S.1, hBA_ind S.2.1, S.2.2⟩
          ⟨f.1, f.2, by
            have h : (eqv f).1 = S.1 := congrArg Subtype.val
              (eqv.apply_symm_apply ⟨S.1, hBA_ind S.2.1, S.2.2⟩)
            rw [coe_pathEmbeddingFixedStartEquiv_apply] at h
            rw [h]; exact S.2.1⟩
        left_inv := fun f ↦ Subtype.ext
          ((congrArg (fun S ↦ (eqv.symm S).1)
            (Subtype.ext (coe_pathEmbeddingFixedStartEquiv_apply G hs x ⟨f.1, f.2.1⟩).symm)).trans
            (congrArg Subtype.val (eqv.symm_apply_apply ⟨f.1, f.2.1⟩)))
        right_inv := fun S ↦ Subtype.ext (by
          dsimp
          rw [← coe_pathEmbeddingFixedStartEquiv_apply G hs x]
          exact congrArg Subtype.val (eqv.apply_symm_apply ⟨S.1, hBA_ind S.2.1, S.2.2⟩)) }
    rw [Nat.card_congr eSub, Nat.card_eq_fintype_card]; dsimp only [cnt]; rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun s ↦ ⟨s.1, mem_filter.mpr s.2⟩
        invFun := fun s ↦ ⟨s.1, mem_filter.mp s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine ⟨x, ?_⟩
  rw [hbij, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have havg' : #BA ≤ cnt x * Fintype.card V := by
    rw [Nat.mul_comm]
    omega
  have havgR : (#BA : ℝ) ≤ (cnt x : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast havg'
  exact hB.trans havgR

/-- Recursive upper bound on bad induced `s`-paths (`2 ≤ s`): every bad induced `s`-path is either
bad admissible or extends a bad induced `(s - 1)`-path at one of its `2` endpoints by one of at
most `G.maxDegree` neighbors. -/
theorem card_badInducedPathFinsets_le_add [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L t : ℝ} {s : ℕ} (hs : 2 ≤ s) :
    #(badInducedPathFinsets G L t s) ≤
      2 * G.maxDegree * #(badInducedPathFinsets G L t (s - 1)) +
        #(badAdmissibleInducedPathFinsets G L t s) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  let NonAdm := inducedPathFinsets G (m + 2) \ admissibleInducedPathFinsets G L t (m + 2)
  have hpart : badInducedPathFinsets G L t (m + 2) ⊆
      NonAdm ∪ badAdmissibleInducedPathFinsets G L t (m + 2) := fun S hS ↦ by
    obtain ⟨hS_ind, hS_ng⟩ := mem_badInducedPathFinsets.mp hS
    by_cases hS_adm : S ∈ admissibleInducedPathFinsets G L t (m + 2)
    · exact mem_union.mpr (Or.inr (mem_badAdmissibleInducedPathFinsets.mpr ⟨hS_adm, hS_ng⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hS_ind, hS_adm⟩))
  let Ext := (badInducedPathFinsets G L t (m + 1)).biUnion fun S' ↦
    (inducedPathEndpoints G S').biUnion fun u ↦
      (G.neighborFinset u).image fun v ↦ insert v S'
  have hNonAdm_sub : NonAdm ⊆ Ext := by
    intro S hS
    obtain ⟨hS_ind, hS_nadm⟩ := mem_sdiff.mp hS
    rw [mem_admissibleInducedPathFinsets_add_two] at hS_nadm
    push Not at hS_nadm
    obtain ⟨S', hS'_ind, hS'_sub, hS'_ng⟩ := hS_nadm hS_ind
    have hS'_bad : S' ∈ badInducedPathFinsets G L t (m + 1) :=
      mem_badInducedPathFinsets.mpr ⟨hS'_ind, hS'_ng⟩
    obtain ⟨f, rfl⟩ := IsInducedPathSet.exists_pathEmbedding_eq
      (mem_inducedPathFinsets.mp hS_ind)
    rcases eq_prefix_or_suffix_of_subpath_pred (by omega : 2 ≤ m + 2) f
      (mem_inducedPathFinsets.mp hS'_ind) hS'_sub with hpre | hsuf
    · have hend : inducedPathEndpoints G S' =
          {f ⟨0, by omega⟩, f ⟨0 + (m + 1), by omega⟩} :=
        hpre ▸ (isInducedPathSet_subinterval (by omega : 0 + (m + 1) ≤ m + 2) f).2.2 (by omega)
      let u := f ⟨0 + (m + 1), by omega⟩
      let v := f ⟨m + 2, by omega⟩
      have hadj_uv : G.Adj u v := f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl (by dsimp; omega)))
      have hins : insert v S' = Finset.univ.map f.toEmbedding := by
        ext z
        simp only [mem_insert, hpre, mem_image, mem_univ, true_and, mem_map, v]
        refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨⟨m + 2, by omega⟩, rfl⟩
          · exact ⟨⟨0 + j.1, by omega⟩, rfl⟩
        · rw [← hj]
          by_cases hjm : j.1 = m + 2
          · exact Or.inl (congrArg f (Fin.ext hjm))
          · exact Or.inr ⟨⟨j.1, by omega⟩, congrArg f (Fin.ext (by dsimp; omega))⟩
      exact mem_biUnion.mpr ⟨S', hS'_bad, mem_biUnion.mpr ⟨u, by rw [hend]; simp [u],
        mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj_uv, hins⟩⟩⟩
    · have hend : inducedPathEndpoints G S' =
          {f ⟨1, by omega⟩, f ⟨1 + (m + 1), by omega⟩} :=
        hsuf ▸ (isInducedPathSet_subinterval (by omega : 1 + (m + 1) ≤ m + 2) f).2.2 (by omega)
      let u := f ⟨1, by omega⟩
      let v := f ⟨0, by omega⟩
      have hadj_uv : G.Adj u v := f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inr rfl))
      have hins : insert v S' = Finset.univ.map f.toEmbedding := by
        ext z
        simp only [mem_insert, hsuf, mem_image, mem_univ, true_and, mem_map, v]
        refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1 + j.1, by omega⟩, rfl⟩
        · rw [← hj]
          by_cases hj0 : j.1 = 0
          · exact Or.inl (congrArg f (Fin.ext hj0))
          · exact Or.inr ⟨⟨j.1 - 1, by omega⟩, congrArg f (Fin.ext (by dsimp; omega))⟩
      exact mem_biUnion.mpr ⟨S', hS'_bad, mem_biUnion.mpr ⟨u, by rw [hend]; simp [u],
        mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj_uv, hins⟩⟩⟩
  have hExt_le : #Ext ≤ 2 * G.maxDegree * #(badInducedPathFinsets G L t (m + 1)) := by
    calc #Ext
        ≤ ∑ S' ∈ badInducedPathFinsets G L t (m + 1),
            #((inducedPathEndpoints G S').biUnion fun u ↦
              (G.neighborFinset u).image fun v ↦ insert v S') := card_biUnion_le
      _ ≤ ∑ _S' ∈ badInducedPathFinsets G L t (m + 1), (2 * G.maxDegree) := by
          refine Finset.sum_le_sum fun S' hS' ↦ ?_
          have hS'_ind := mem_inducedPathFinsets.mp (mem_badInducedPathFinsets.mp hS').1
          have hend_card := hS'_ind.card_inducedPathEndpoints (by omega)
          calc #((inducedPathEndpoints G S').biUnion fun u ↦
                (G.neighborFinset u).image fun v ↦ insert v S')
              ≤ ∑ u ∈ inducedPathEndpoints G S',
                  #((G.neighborFinset u).image fun v ↦ insert v S') := card_biUnion_le
            _ ≤ ∑ _u ∈ inducedPathEndpoints G S', G.maxDegree :=
                Finset.sum_le_sum fun u _ ↦ card_image_le.trans
                  ((card_neighborFinset_eq_degree _ u).le.trans (G.degree_le_maxDegree u))
            _ = 2 * G.maxDegree := by rw [sum_const, smul_eq_mul, hend_card]
      _ = 2 * G.maxDegree * #(badInducedPathFinsets G L t (m + 1)) := by
          rw [sum_const, smul_eq_mul, mul_comm]
  calc #(badInducedPathFinsets G L t (m + 2))
      ≤ #(NonAdm ∪ badAdmissibleInducedPathFinsets G L t (m + 2)) := card_le_card hpart
    _ ≤ #NonAdm + #(badAdmissibleInducedPathFinsets G L t (m + 2)) := card_union_le _ _
    _ ≤ #Ext + #(badAdmissibleInducedPathFinsets G L t (m + 2)) :=
        Nat.add_le_add_right (card_le_card hNonAdm_sub) _
    _ ≤ 2 * G.maxDegree * #(badInducedPathFinsets G L t ((m + 2) - 1)) +
        #(badAdmissibleInducedPathFinsets G L t (m + 2)) :=
        Nat.add_le_add_right hExt_le _

end AdmissibleAndGoodPaths

end Papers.arxiv_2411_12659
