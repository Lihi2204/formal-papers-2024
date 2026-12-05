module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Grzelec, Tomáš Madaras, Alfréd
   Onderko, "On uniqueness of packing of three copies of 2-factors", arXiv:2403.11721,
   https://arxiv.org/abs/2403.11721v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11721.Basic
public import Papers.arxiv_2403_11721.Circulants
public import Papers.arxiv_2403_11721.ConnectedPacking
public import Papers.arxiv_2403_11721.FamiliesK5
public import Papers.arxiv_2403_11721.FamiliesK5Free
public import Papers.arxiv_2403_11721.SmallCases

/-!
# Main Classification Theorem and Structural Induction for 2-Factors

This module combines the cycle results (`Basic`, `ConnectedPacking`, `Circulants`), the five
infinite `K₅` and `K₅`-free families (`FamiliesK5`, `FamiliesK5Free`), and the small cases
(`SmallCases`) to prove the unified single-cycle classification (`Lemma k=1`), the
three-packing existence theorem for `k ≥ 2` cycles (`Lemma eg`), and the main uniqueness
classification (`Theorem main`) of `arXiv:2403.11721v1`.

## Main declarations

- `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C3_Cx`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C4_Cx`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C5_Cx`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C6_Cx`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_two_C3_Cx`: distinct three-packings for
  the five families (`x ≥ 11`, Section 4).
- `Papers.arxiv_2403_11721.lemma_k1`: complete single-cycle classification (`Lemma k=1`).
- `Papers.arxiv_2403_11721.lemma_eg`: existence of three-copy packings for all `2`-factors with
  `k ≥ 2` cycles except `2C₃` (`Lemma eg`).
- `Papers.arxiv_2403_11721.main`, `Papers.arxiv_2403_11721.main_iff`: complete tripartition and
  biconditionals (`Theorem main`).

## Source correspondence

- `main.tex:126-128` (`Theorem main`): `main`, `main_iff`.
- `main.tex:155-182` (`Lemma k=1`): `lemma_k1`.
- `main.tex:186-220` (`Lemma eg` and Section 3 reduction): `lemma_eg`.
- `main.tex:222-375` (Section 4): `hasTwoDistinctThreePackings_{C3_Cx..two_C3_Cx}`.

## Formalization Notes

Uses the repaired Section 2 and Section 4 constructions and the four additional `k = 3` small
cases (`C₃ ∪ 2C₅`, `C₃ ∪ C₅ ∪ C₆`, `C₃ ∪ 2C₆`, `C₄ ∪ 2C₆`) omitted from `main.tex:205-212` and
Table 2, as documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph

section Section4Families

private lemma hasTwoDistinctThreePackings_of_k5_and_k5Free {L : List ℕ}
    {V₁ V₂ : Type*} {H₁ : Fin 3 → SimpleGraph V₁} {H₂ : Fin 3 → SimpleGraph V₂}
    (h₁ : IsThreePacking (twoFactor L) H₁) (hk5 : ¬ (packingGraph H₁).CliqueFree 5)
    (h₂ : IsThreePacking (twoFactor L) H₂) (hk5Free : (packingGraph H₂).CliqueFree 5) :
    HasTwoDistinctThreePackings (twoFactor L) := by
  refine HasTwoDistinctThreePackings.of_packings h₁ h₂ ⟨fun e ↦ hk5 fun S hS ↦ ?_⟩
  refine hk5Free (S.map e.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by
    rw [Finset.card_map]; exact hS.2⟩
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
  exact e.map_rel_iff.mpr (hS.1 ha' hb' fun h ↦ hab (congrArg e h))

public section

/-- `C₃ ∪ C_x` (`x ≥ 11`) admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_Cx {x : ℕ} (hx : 11 ≤ x) :
    HasTwoDistinctThreePackings (twoFactor [3, x]) :=
  let ⟨_, _, h₁, hk5⟩ := exists_k5_threePacking_C3_Cx.{0} hx
  let ⟨_, _, h₂, hk5Free⟩ := exists_k5Free_threePacking_C3_Cx.{0} hx
  hasTwoDistinctThreePackings_of_k5_and_k5Free h₁ hk5 h₂ hk5Free

/-- `C₄ ∪ C_x` (`x ≥ 11`) admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_Cx {x : ℕ} (hx : 11 ≤ x) :
    HasTwoDistinctThreePackings (twoFactor [4, x]) :=
  let ⟨_, _, h₁, hk5⟩ := exists_k5_threePacking_C4_Cx.{0} hx
  let ⟨_, _, h₂, hk5Free⟩ := exists_k5Free_threePacking_C4_Cx.{0} hx
  hasTwoDistinctThreePackings_of_k5_and_k5Free h₁ hk5 h₂ hk5Free

/-- `C₅ ∪ C_x` (`x ≥ 11`) admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_Cx {x : ℕ} (hx : 11 ≤ x) :
    HasTwoDistinctThreePackings (twoFactor [5, x]) :=
  let ⟨_, _, h₁, hk5⟩ := exists_k5_threePacking_C5_Cx.{0} hx
  let ⟨_, _, h₂, hk5Free⟩ := exists_k5Free_threePacking_C5_Cx.{0} hx
  hasTwoDistinctThreePackings_of_k5_and_k5Free h₁ hk5 h₂ hk5Free

/-- `C₆ ∪ C_x` (`x ≥ 11`) admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C6_Cx {x : ℕ} (hx : 11 ≤ x) :
    HasTwoDistinctThreePackings (twoFactor [6, x]) :=
  let ⟨_, _, h₁, hk5⟩ := exists_k5_threePacking_C6_Cx.{0} hx
  let ⟨_, _, h₂, hk5Free⟩ := exists_k5Free_threePacking_C6_Cx.{0} hx
  hasTwoDistinctThreePackings_of_k5_and_k5Free h₁ hk5 h₂ hk5Free

/-- `2C₃ ∪ C_x` (`x ≥ 11`) admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_Cx {x : ℕ} (hx : 11 ≤ x) :
    HasTwoDistinctThreePackings (twoFactor [3, 3, x]) :=
  let ⟨_, _, h₁, hk5⟩ := exists_k5_threePacking_two_C3_Cx.{0} hx
  let ⟨_, _, h₂, hk5Free⟩ := exists_k5Free_threePacking_two_C3_Cx.{0} hx
  hasTwoDistinctThreePackings_of_k5_and_k5Free h₁ hk5 h₂ hk5Free

end

end Section4Families

section SingleCyclesAndSorting

public section

/-- For every cycle `C_n` (`n ≥ 3`), there is no packing of three copies when `n ≤ 6`, a unique
packing when `n ∈ {7, 8}`, and at least two distinct packings when `n ≥ 9`. -/
theorem lemma_k1 {n : ℕ} (hn : 3 ≤ n) :
    ((n ≤ 6) → ¬ HasThreePacking (twoFactor [n])) ∧
    ((n = 7 ∨ n = 8) → HasUniqueThreePacking (twoFactor [n])) ∧
    ((9 ≤ n) → HasTwoDistinctThreePackings (twoFactor [n])) :=
  ⟨fun hn6 ↦ not_hasThreePacking_cycle_three_to_six hn hn6,
   fun h78 ↦ h78.elim (fun h ↦ h ▸ hasUniqueThreePacking_C7) (fun h ↦ h ▸ hasUniqueThreePacking_C8),
   fun hn9 ↦ hasTwoDistinctThreePackings_cycle_ge_nine hn9⟩

end

private lemma hasThreePacking_cycle_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    HasThreePacking (twoFactor [n]) := by
  rcases lt_trichotomy n 8 with hn7 | rfl | hn9
  · obtain rfl : n = 7 := by omega
    exact hasThreePacking_C7
  · exact hasThreePacking_C8
  · exact (hasTwoDistinctThreePackings_cycle_ge_nine hn9).hasThreePacking

private lemma hasThreePacking_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂)
    (hp : HasThreePacking (twoFactor L₂)) : HasThreePacking (twoFactor L₁) :=
  let ⟨e⟩ := twoFactor_iso_of_perm h
  (hasThreePacking_congr e).mpr hp

private lemma hasUniqueThreePacking_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂)
    (hu : HasUniqueThreePacking (twoFactor L₂)) : HasUniqueThreePacking (twoFactor L₁) :=
  let ⟨e⟩ := twoFactor_iso_of_perm h
  (hasUniqueThreePacking_congr e).mpr hu

private lemma hasTwoDistinctThreePackings_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂)
    (hd : HasTwoDistinctThreePackings (twoFactor L₂)) :
    HasTwoDistinctThreePackings (twoFactor L₁) :=
  let ⟨e⟩ := twoFactor_iso_of_perm h
  (hasTwoDistinctThreePackings_congr e).mpr hd

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private lemma insertNat_perm (x : ℕ) : ∀ xs : List ℕ, (insertNat x xs).Perm (x :: xs)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp only [insertNat]
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

private lemma sortNat_perm : ∀ xs : List ℕ, (sortNat xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (insertNat_perm x (sortNat xs)).trans ((sortNat_perm xs).cons x)

private lemma mem_insertNat {x a : ℕ} : ∀ {xs : List ℕ},
    a ∈ insertNat x xs ↔ a = x ∨ a ∈ xs
  | [] => by simp [insertNat]
  | y :: ys => by
    dsimp only [insertNat]
    split_ifs
    · simp
    · simp only [List.mem_cons, mem_insertNat]; tauto

private lemma insertNat_pairwise (x : ℕ) : ∀ {xs : List ℕ},
    xs.Pairwise (· ≤ ·) → (insertNat x xs).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    dsimp only [insertNat]
    split_ifs with hxy
    · rw [List.pairwise_cons] at h ⊢
      exact ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact hxy.trans (h.1 z hz), List.pairwise_cons.mpr h⟩
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz ↦ ?_, insertNat_pairwise x h.2⟩
      rcases mem_insertNat.mp hz with rfl | hz
      · omega
      · exact h.1 z hz

private lemma sortNat_pairwise : ∀ xs : List ℕ, (sortNat xs).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertNat_pairwise x (sortNat_pairwise xs)

private lemma pair_le {a b : ℕ} (h : [a, b].Pairwise (· ≤ ·)) : a ≤ b :=
  (List.pairwise_cons.mp h).1 b (by simp)

private lemma triple_le {a b c : ℕ} (h : [a, b, c].Pairwise (· ≤ ·)) : a ≤ b ∧ b ≤ c :=
  ⟨(List.pairwise_cons.mp h).1 b (by simp), pair_le (List.pairwise_cons.mp h).2⟩

private lemma quad_le {a b c d : ℕ} (h : [a, b, c, d].Pairwise (· ≤ ·)) :
    a ≤ b ∧ b ≤ c ∧ c ≤ d :=
  ⟨(List.pairwise_cons.mp h).1 b (by simp), triple_le (List.pairwise_cons.mp h).2⟩

private lemma quint_le {a b c d e : ℕ} (h : [a, b, c, d, e].Pairwise (· ≤ ·)) :
    a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e :=
  ⟨(List.pairwise_cons.mp h).1 b (by simp), quad_le (List.pairwise_cons.mp h).2⟩

end SingleCyclesAndSorting

section StructuralReduction

private lemma twoDistinct_sorted_pair {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b)
    (hne33 : ¬ (a = 3 ∧ b = 3)) (hne34 : ¬ (a = 3 ∧ b = 4))
    (hne44 : ¬ (a = 4 ∧ b = 4)) (hne35 : ¬ (a = 3 ∧ b = 5)) :
    HasTwoDistinctThreePackings (twoFactor [a, b]) := by
  by_cases ha7 : 7 ≤ a
  · exact hasTwoDistinctThreePackings_sum_of_hasThreePacking (L₁ := [a]) (L₂ := [b])
      (by simp) (by simp) (by simp; omega) (by simp; omega)
      (hasThreePacking_cycle_ge_seven ha7) (hasThreePacking_cycle_ge_seven (ha7.trans hab))
  · rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with rfl | rfl | rfl | rfl
    · by_cases hb11 : 11 ≤ b
      · exact hasTwoDistinctThreePackings_C3_Cx hb11
      · rcases (show b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 by omega) with
          rfl | rfl | rfl | rfl | rfl
        · exact hasTwoDistinctThreePackings_C3_C6
        · exact hasTwoDistinctThreePackings_C3_C7
        · exact hasTwoDistinctThreePackings_C3_C8
        · exact hasTwoDistinctThreePackings_C3_C9
        · exact hasTwoDistinctThreePackings_C3_C10
    · by_cases hb11 : 11 ≤ b
      · exact hasTwoDistinctThreePackings_C4_Cx hb11
      · rcases (show b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact hasTwoDistinctThreePackings_C4_C5
        · exact hasTwoDistinctThreePackings_C4_C6
        · exact hasTwoDistinctThreePackings_C4_C7
        · exact hasTwoDistinctThreePackings_C4_C8
        · exact hasTwoDistinctThreePackings_C4_C9
        · exact hasTwoDistinctThreePackings_C4_C10
    · by_cases hb11 : 11 ≤ b
      · exact hasTwoDistinctThreePackings_C5_Cx hb11
      · rcases (show b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact hasTwoDistinctThreePackings_C5_C5
        · exact hasTwoDistinctThreePackings_C5_C6
        · exact hasTwoDistinctThreePackings_C5_C7
        · exact hasTwoDistinctThreePackings_C5_C8
        · exact hasTwoDistinctThreePackings_C5_C9
        · exact hasTwoDistinctThreePackings_C5_C10
    · by_cases hb11 : 11 ≤ b
      · exact hasTwoDistinctThreePackings_C6_Cx hb11
      · rcases (show b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 by omega) with
          rfl | rfl | rfl | rfl | rfl
        · exact hasTwoDistinctThreePackings_C6_C6
        · exact hasTwoDistinctThreePackings_C6_C7
        · exact hasTwoDistinctThreePackings_C6_C8
        · exact hasTwoDistinctThreePackings_C6_C9
        · exact hasTwoDistinctThreePackings_C6_C10

private lemma hasThreePacking_pair {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hne : ¬ (a = 3 ∧ b = 3)) : HasThreePacking (twoFactor [a, b]) := by
  have aux : ∀ x y, 3 ≤ x → x ≤ y → ¬ (x = 3 ∧ y = 3) → HasThreePacking (twoFactor [x, y]) := by
    intro x y hx hxy hne'
    by_cases h34 : x = 3 ∧ y = 4
    · rw [h34.1, h34.2]; exact hasThreePacking_C3_C4
    · by_cases h44 : x = 4 ∧ y = 4
      · rw [h44.1, h44.2]; exact hasThreePacking_C4_C4
      · by_cases h35 : x = 3 ∧ y = 5
        · rw [h35.1, h35.2]; exact hasThreePacking_C3_C5
        · exact (twoDistinct_sorted_pair hx hxy hne' h34 h44 h35).hasThreePacking
  by_cases hab : a ≤ b
  · exact aux a b ha hab hne
  · exact hasThreePacking_of_perm (List.Perm.swap b a [])
      (aux b a hb (by omega) fun ⟨hb3, ha3⟩ ↦ hne ⟨ha3, hb3⟩)

private lemma twoDistinct_sorted_triple {a b c : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hne333 : ¬ (a = 3 ∧ b = 3 ∧ c = 3)) :
    HasTwoDistinctThreePackings (twoFactor [a, b, c]) := by
  by_cases ha3b3 : a = 3 ∧ b = 3
  · rcases ha3b3 with ⟨rfl, rfl⟩
    by_cases hc11 : 11 ≤ c
    · exact hasTwoDistinctThreePackings_two_C3_Cx hc11
    · rcases (show c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hasTwoDistinctThreePackings_two_C3_C4
      · exact hasTwoDistinctThreePackings_two_C3_C5
      · exact hasTwoDistinctThreePackings_two_C3_C6
      · exact hasTwoDistinctThreePackings_two_C3_C7
      · exact hasTwoDistinctThreePackings_two_C3_C8
      · exact hasTwoDistinctThreePackings_two_C3_C9
      · exact hasTwoDistinctThreePackings_two_C3_C10
  · by_cases hc7 : 7 ≤ c
    · exact hasTwoDistinctThreePackings_sum_of_hasThreePacking (L₁ := [a, b]) (L₂ := [c])
        (by simp) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        (by simp; omega)
        (hasThreePacking_pair ha (by omega) ha3b3)
        (hasThreePacking_cycle_ge_seven hc7)
    · rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with rfl | rfl | rfl | rfl
      · rcases (show b = 4 ∨ b = 5 ∨ b = 6 by omega) with rfl | rfl | rfl
        · rcases (show c = 4 ∨ c = 5 ∨ c = 6 by omega) with rfl | rfl | rfl
          · exact hasTwoDistinctThreePackings_C3_two_C4
          · exact hasTwoDistinctThreePackings_C3_C4_C5
          · exact hasTwoDistinctThreePackings_C3_C4_C6
        · rcases (show c = 5 ∨ c = 6 by omega) with rfl | rfl
          · exact hasTwoDistinctThreePackings_C3_two_C5
          · exact hasTwoDistinctThreePackings_C3_C5_C6
        · obtain rfl : c = 6 := by omega
          exact hasTwoDistinctThreePackings_C3_two_C6
      · rcases (show b = 4 ∨ b = 5 ∨ b = 6 by omega) with rfl | rfl | rfl
        · rcases (show c = 4 ∨ c = 5 ∨ c = 6 by omega) with rfl | rfl | rfl
          · exact hasTwoDistinctThreePackings_three_C4
          · exact hasTwoDistinctThreePackings_two_C4_C5
          · exact hasTwoDistinctThreePackings_two_C4_C6
        · rcases (show c = 5 ∨ c = 6 by omega) with rfl | rfl
          · exact hasTwoDistinctThreePackings_C4_two_C5
          · exact hasTwoDistinctThreePackings_C4_C5_C6
        · obtain rfl : c = 6 := by omega
          exact hasTwoDistinctThreePackings_C4_two_C6
      · rcases (show b = 5 ∨ b = 6 by omega) with rfl | rfl
        · rcases (show c = 5 ∨ c = 6 by omega) with rfl | rfl
          · exact hasTwoDistinctThreePackings_three_C5
          · exact hasTwoDistinctThreePackings_two_C5_C6
        · obtain rfl : c = 6 := by omega
          exact hasTwoDistinctThreePackings_C5_two_C6
      · obtain rfl : b = 6 := by omega
        obtain rfl : c = 6 := by omega
        exact hasTwoDistinctThreePackings_three_C6

private lemma hasThreePacking_triple {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) :
    HasThreePacking (twoFactor [a, b, c]) := by
  let S := sortNat [a, b, c]
  have hperm : S.Perm [a, b, c] := sortNat_perm [a, b, c]
  have hlen : S.length = 3 := hperm.length_eq
  have hpair : S.Pairwise (· ≤ ·) := sortNat_pairwise [a, b, c]
  have hm : ∀ m ∈ S, 3 ≤ m := fun m hm ↦ by
    have hm' := hperm.subset hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl | rfl <;> omega
  match hS : S with
  | [x, y, z] =>
    have hp := triple_le hpair
    have hx : 3 ≤ x := hm x (by simp)
    have hpS : HasThreePacking (twoFactor [x, y, z]) := by
      by_cases h333 : x = 3 ∧ y = 3 ∧ z = 3
      · rw [h333.1, h333.2.1, h333.2.2]; exact hasThreePacking_three_C3
      · exact (twoDistinct_sorted_triple hx hp.1 hp.2 h333).hasThreePacking
    exact hasThreePacking_of_perm hperm.symm hpS
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma twoDistinct_sorted_quad {a b c d : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) : HasTwoDistinctThreePackings (twoFactor [a, b, c, d]) := by
  by_cases hd7 : 7 ≤ d
  · exact hasTwoDistinctThreePackings_sum_of_hasThreePacking (L₁ := [a, b, c]) (L₂ := [d])
      (by simp) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp; omega)
      (hasThreePacking_triple ha (by omega) (by omega))
      (hasThreePacking_cycle_ge_seven hd7)
  · by_cases hc4 : 4 ≤ c
    · have hperm : [a, b, c, d].Perm ([a, c] ++ [b, d]) :=
        List.Perm.cons a (List.Perm.swap c b [d])
      exact hasTwoDistinctThreePackings_of_perm hperm
        (hasTwoDistinctThreePackings_sum_of_hasThreePacking (L₁ := [a, c]) (L₂ := [b, d])
          (by simp) (by simp)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (hasThreePacking_pair ha (by omega) (by omega))
          (hasThreePacking_pair (by omega) (by omega) (by omega)))
    · have ha3 : a = 3 := by omega
      have hb3 : b = 3 := by omega
      have hc3 : c = 3 := by omega
      subst ha3 hb3 hc3
      rcases (show d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with rfl | rfl | rfl | rfl
      · exact hasTwoDistinctThreePackings_four_C3
      · exact hasTwoDistinctThreePackings_three_C3_C4
      · exact hasTwoDistinctThreePackings_three_C3_C5
      · exact hasTwoDistinctThreePackings_three_C3_C6

private lemma twoDistinct_sorted_quint {a b c d e : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) : HasTwoDistinctThreePackings (twoFactor [a, b, c, d, e]) := by
  by_cases he4 : 4 ≤ e
  · exact hasTwoDistinctThreePackings_sum_of_hasThreePacking (L₁ := [a, b, c]) (L₂ := [d, e])
      (by simp) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (hasThreePacking_triple ha (by omega) (by omega))
      (hasThreePacking_pair (by omega) (by omega) (by omega))
  · have ha3 : a = 3 := by omega
    have hb3 : b = 3 := by omega
    have hc3 : c = 3 := by omega
    have hd3 : d = 3 := by omega
    have he3 : e = 3 := by omega
    subst ha3 hb3 hc3 hd3 he3
    exact hasTwoDistinctThreePackings_five_C3

private lemma hasThreePacking_len_ge_two (n : ℕ) (L : List ℕ)
    (hlen : L.length = n) (hk2 : 2 ≤ L.length) (hm : ∀ m ∈ L, 3 ≤ m)
    (hne33 : ¬ L.Perm [3, 3]) : HasThreePacking (twoFactor L) := by
  by_cases hk6 : 6 ≤ L.length
  · let L₁ := L.take 3
    let L₂ := L.drop 3
    have hl₁ : L₁.length = 3 := by dsimp only [L₁]; rw [List.length_take]; omega
    have hl₂ : L₂.length = L.length - 3 := by dsimp only [L₂]; rw [List.length_drop]
    have hne₁ : ¬ L₁.Perm [3, 3] := fun h ↦ by have hl := h.length_eq; simp [hl₁] at hl
    have hne₂ : ¬ L₂.Perm [3, 3] := fun h ↦ by have hl := h.length_eq; simp at hl; omega
    have hp₁ : HasThreePacking (twoFactor L₁) :=
      hasThreePacking_len_ge_two 3 L₁ hl₁ (by omega)
        (fun m h ↦ hm m (List.mem_of_mem_take h)) hne₁
    have hp₂ : HasThreePacking (twoFactor L₂) :=
      hasThreePacking_len_ge_two L₂.length L₂ rfl (by omega)
        (fun m h ↦ hm m (List.mem_of_mem_drop h)) hne₂
    rw [← List.take_append_drop 3 L]
    exact (hasThreePacking_congr (twoFactorAppendIso L₁ L₂)).mpr (hp₁.sum hp₂)
  · let S := sortNat L
    have hperm : S.Perm L := sortNat_perm L
    have hS_len : S.length = L.length := hperm.length_eq
    have hS_pair : S.Pairwise (· ≤ ·) := sortNat_pairwise L
    have hS_m : ∀ m ∈ S, 3 ≤ m := fun m h ↦ hm m (hperm.subset h)
    have hS_ne33 : ¬ S.Perm [3, 3] := fun h ↦ hne33 (hperm.symm.trans h)
    have hS_pack : HasThreePacking (twoFactor S) := by
      match hS : S with
      | [] | [_] => simp at hS_len; omega
      | [a, b] =>
        have ha : 3 ≤ a := hS_m a (by simp)
        have hb : 3 ≤ b := hS_m b (by simp)
        have hne : ¬ (a = 3 ∧ b = 3) := fun ⟨ha3, hb3⟩ ↦ by
          apply hS_ne33
          rw [ha3, hb3]
        exact hasThreePacking_pair ha hb hne
      | [a, b, c] =>
        exact hasThreePacking_triple (hS_m a (by simp)) (hS_m b (by simp)) (hS_m c (by simp))
      | [a, b, c, d] =>
        have hp := quad_le hS_pair
        exact (twoDistinct_sorted_quad (hS_m a (by simp)) hp.1 hp.2.1 hp.2.2).hasThreePacking
      | [a, b, c, d, e] =>
        have hp := quint_le hS_pair
        exact (twoDistinct_sorted_quint (hS_m a (by simp)) hp.1 hp.2.1
          hp.2.2.1 hp.2.2.2).hasThreePacking
      | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hS_len; omega
    exact hasThreePacking_of_perm hperm.symm hS_pack
termination_by n
decreasing_by
  · omega
  · rw [List.length_drop]; omega

public section

/-- Every vertex-disjoint union of `k ≥ 2` cycles has a packing of three copies except `2C₃`. -/
theorem lemma_eg {L : List ℕ} (hk : 2 ≤ L.length) (hm : ∀ m ∈ L, 3 ≤ m) :
    HasThreePacking (twoFactor L) ↔ ¬ L.Perm [3, 3] :=
  ⟨fun hp h33 ↦ hasThreePacking_of_perm h33.symm hp |> not_hasThreePacking_two_C3,
   fun hne33 ↦ hasThreePacking_len_ge_two L.length L rfl hk hm hne33⟩

/-- Complete classification of three-copy packings of `2`-factors `C_{n₁} ∪ ... ∪ C_{n_k}`
(`k ≥ 1`, `n_i ≥ 3`): no three-packing exists for `C₃, C₄, C₅, C₆, 2C₃`; a unique three-packing
exists for `C₇, C₈, C₃ ∪ C₄, C₄ ∪ C₄, C₃ ∪ C₅, 3C₃`; and every other `2`-factor has at least two
distinct three-packings. -/
theorem main {L : List ℕ} (hL : L ≠ []) (hm : ∀ m ∈ L, 3 ≤ m) :
    ((L.Perm [3] ∨ L.Perm [4] ∨ L.Perm [5] ∨ L.Perm [6] ∨ L.Perm [3, 3]) →
      ¬ HasThreePacking (twoFactor L)) ∧
    ((L.Perm [7] ∨ L.Perm [8] ∨ L.Perm [3, 4] ∨ L.Perm [4, 4] ∨ L.Perm [3, 5] ∨
        L.Perm [3, 3, 3]) →
      HasUniqueThreePacking (twoFactor L)) ∧
    ((¬ (L.Perm [3] ∨ L.Perm [4] ∨ L.Perm [5] ∨ L.Perm [6] ∨ L.Perm [3, 3]) ∧
      ¬ (L.Perm [7] ∨ L.Perm [8] ∨ L.Perm [3, 4] ∨ L.Perm [4, 4] ∨ L.Perm [3, 5] ∨
          L.Perm [3, 3, 3])) →
      HasTwoDistinctThreePackings (twoFactor L)) := by
  refine ⟨fun h1 hp ↦ ?_, fun h2 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rcases h1 with h | h | h | h | h
    · exact not_hasThreePacking_cycle_three_to_six (by omega) (by omega)
        (hasThreePacking_of_perm h.symm hp)
    · exact not_hasThreePacking_cycle_three_to_six (by omega) (by omega)
        (hasThreePacking_of_perm h.symm hp)
    · exact not_hasThreePacking_cycle_three_to_six (by omega) (by omega)
        (hasThreePacking_of_perm h.symm hp)
    · exact not_hasThreePacking_cycle_three_to_six (by omega) (by omega)
        (hasThreePacking_of_perm h.symm hp)
    · exact not_hasThreePacking_two_C3 (hasThreePacking_of_perm h.symm hp)
  · rcases h2 with h | h | h | h | h | h
    · exact hasUniqueThreePacking_of_perm h hasUniqueThreePacking_C7
    · exact hasUniqueThreePacking_of_perm h hasUniqueThreePacking_C8
    · exact hasUniqueThreePacking_of_perm h hasUniqueThreePacking_C3_C4
    · exact hasUniqueThreePacking_of_perm h hasUniqueThreePacking_C4_C4
    · exact hasUniqueThreePacking_of_perm h hasUniqueThreePacking_C3_C5
    · exact hasUniqueThreePacking_of_perm h hasUniqueThreePacking_three_C3
  · by_cases hk6 : 6 ≤ L.length
    · let L₁ := L.take 3
      let L₂ := L.drop 3
      have hl₁ : L₁.length = 3 := by dsimp only [L₁]; rw [List.length_take]; omega
      have hl₂ : 3 ≤ L₂.length := by dsimp only [L₂]; rw [List.length_drop]; omega
      have hk₁' : 2 ≤ L₁.length := by omega
      have hk₂' : 2 ≤ L₂.length := by omega
      have hne₁ : ¬ L₁.Perm [3, 3] := fun h ↦ by have hl := h.length_eq; simp [hl₁] at hl
      have hne₂ : ¬ L₂.Perm [3, 3] := fun h ↦ by have hl := h.length_eq; simp at hl; omega
      have hp₁ := (lemma_eg hk₁' fun m h ↦ hm m (List.mem_of_mem_take h)).mpr hne₁
      have hp₂ := (lemma_eg hk₂' fun m h ↦ hm m (List.mem_of_mem_drop h)).mpr hne₂
      rw [← List.take_append_drop 3 L]
      exact hasTwoDistinctThreePackings_sum_of_hasThreePacking
        (List.ne_nil_of_length_pos (show 0 < L₁.length by omega))
        (List.ne_nil_of_length_pos (show 0 < L₂.length by omega))
        (fun m h ↦ hm m (List.mem_of_mem_take h)) (fun m h ↦ hm m (List.mem_of_mem_drop h))
        hp₁ hp₂
    · let S := sortNat L
      have hperm : S.Perm L := sortNat_perm L
      have hS_len : S.length = L.length := hperm.length_eq
      have hS_pair : S.Pairwise (· ≤ ·) := sortNat_pairwise L
      have hS_m : ∀ m ∈ S, 3 ≤ m := fun m h ↦ hm m (hperm.subset h)
      have hS1 : ¬ (S.Perm [3] ∨ S.Perm [4] ∨ S.Perm [5] ∨ S.Perm [6] ∨ S.Perm [3, 3]) :=
        fun h ↦ h1 (h.elim (fun x ↦ Or.inl (hperm.symm.trans x))
          (fun h ↦ h.elim (fun x ↦ Or.inr (Or.inl (hperm.symm.trans x)))
          (fun h ↦ h.elim (fun x ↦ Or.inr (Or.inr (Or.inl (hperm.symm.trans x))))
          (fun h ↦ h.elim (fun x ↦ Or.inr (Or.inr (Or.inr (Or.inl (hperm.symm.trans x)))))
          (fun x ↦ Or.inr (Or.inr (Or.inr (Or.inr (hperm.symm.trans x)))))))))
      have hS2 : ¬ (S.Perm [7] ∨ S.Perm [8] ∨ S.Perm [3, 4] ∨ S.Perm [4, 4] ∨ S.Perm [3, 5] ∨
          S.Perm [3, 3, 3]) :=
        fun h ↦ h2 (h.elim (fun x ↦ Or.inl (hperm.symm.trans x))
          (fun h ↦ h.elim (fun x ↦ Or.inr (Or.inl (hperm.symm.trans x)))
          (fun h ↦ h.elim (fun x ↦ Or.inr (Or.inr (Or.inl (hperm.symm.trans x))))
          (fun h ↦ h.elim (fun x ↦ Or.inr (Or.inr (Or.inr (Or.inl (hperm.symm.trans x)))))
          (fun h ↦ h.elim (fun x ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hperm.symm.trans x))))))
          (fun x ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hperm.symm.trans x)))))))))))
      have hS_dist : HasTwoDistinctThreePackings (twoFactor S) := by
        match hS : S with
        | [] => exact (hL (List.eq_nil_of_length_eq_zero (by simpa using hS_len.symm))).elim
        | [a] =>
          have ha : 3 ≤ a := hS_m a (by simp)
          have hn9 : 9 ≤ a := by
            by_contra hlt
            rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact hS1 (Or.inl (List.Perm.refl _))
            · exact hS1 (Or.inr (Or.inl (List.Perm.refl _)))
            · exact hS1 (Or.inr (Or.inr (Or.inl (List.Perm.refl _))))
            · exact hS1 (Or.inr (Or.inr (Or.inr (Or.inl (List.Perm.refl _)))))
            · exact hS2 (Or.inl (List.Perm.refl _))
            · exact hS2 (Or.inr (Or.inl (List.Perm.refl _)))
          exact hasTwoDistinctThreePackings_cycle_ge_nine hn9
        | [a, b] =>
          exact twoDistinct_sorted_pair (hS_m a (by simp)) (pair_le hS_pair)
            (fun ⟨ha3, hb3⟩ ↦ by
              subst ha3 hb3
              exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (List.Perm.refl _))))))
            (fun ⟨ha3, hb4⟩ ↦ by
              subst ha3 hb4
              exact hS2 (Or.inr (Or.inr (Or.inl (List.Perm.refl _)))))
            (fun ⟨ha4, hb4⟩ ↦ by
              subst ha4 hb4
              exact hS2 (Or.inr (Or.inr (Or.inr (Or.inl (List.Perm.refl _))))))
            (fun ⟨ha3, hb5⟩ ↦ by
              subst ha3 hb5
              exact hS2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.Perm.refl _)))))))
        | [a, b, c] =>
          have hp := triple_le hS_pair
          exact twoDistinct_sorted_triple (hS_m a (by simp)) hp.1 hp.2
            (fun ⟨ha3, hb3, hc3⟩ ↦ by
              subst ha3 hb3 hc3
              exact hS2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.Perm.refl _)))))))
        | [a, b, c, d] =>
          have hp := quad_le hS_pair
          exact twoDistinct_sorted_quad (hS_m a (by simp)) hp.1 hp.2.1 hp.2.2
        | [a, b, c, d, e] =>
          have hp := quint_le hS_pair
          exact twoDistinct_sorted_quint (hS_m a (by simp)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
        | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hS_len; omega
      exact hasTwoDistinctThreePackings_of_perm hperm.symm hS_dist

/-- Exact biconditional form of `main`. -/
theorem main_iff {L : List ℕ} (hL : L ≠ []) (hm : ∀ m ∈ L, 3 ≤ m) :
    (¬ HasThreePacking (twoFactor L) ↔
      L.Perm [3] ∨ L.Perm [4] ∨ L.Perm [5] ∨ L.Perm [6] ∨ L.Perm [3, 3]) ∧
    (HasUniqueThreePacking (twoFactor L) ↔
      L.Perm [7] ∨ L.Perm [8] ∨ L.Perm [3, 4] ∨ L.Perm [4, 4] ∨ L.Perm [3, 5] ∨
        L.Perm [3, 3, 3]) ∧
    (HasTwoDistinctThreePackings (twoFactor L) ↔
      ¬ (L.Perm [3] ∨ L.Perm [4] ∨ L.Perm [5] ∨ L.Perm [6] ∨ L.Perm [3, 3]) ∧
      ¬ (L.Perm [7] ∨ L.Perm [8] ∨ L.Perm [3, 4] ∨ L.Perm [4, 4] ∨ L.Perm [3, 5] ∨
          L.Perm [3, 3, 3])) := by
  obtain ⟨h1, h2, h3⟩ := main hL hm
  refine ⟨⟨fun hnp ↦ ?_, h1⟩, ⟨fun hu ↦ ?_, h2⟩, ⟨fun hd ↦ ?_, h3⟩⟩
  · by_contra hc1
    by_cases hc2 : L.Perm [7] ∨ L.Perm [8] ∨ L.Perm [3, 4] ∨ L.Perm [4, 4] ∨
        L.Perm [3, 5] ∨ L.Perm [3, 3, 3]
    · exact hnp (hasUniqueThreePacking_iff.mp (h2 hc2)).1
    · exact hnp (h3 ⟨hc1, hc2⟩).hasThreePacking
  · by_contra hc2
    by_cases hc1 : L.Perm [3] ∨ L.Perm [4] ∨ L.Perm [5] ∨ L.Perm [6] ∨ L.Perm [3, 3]
    · exact h1 hc1 (hasUniqueThreePacking_iff.mp hu).1
    · exact (h3 ⟨hc1, hc2⟩).not_hasUniqueThreePacking hu
  · exact ⟨fun hc1 ↦ h1 hc1 hd.hasThreePacking,
      fun hc2 ↦ hd.not_hasUniqueThreePacking (h2 hc2)⟩

end

end StructuralReduction

end Papers.arxiv_2403_11721
