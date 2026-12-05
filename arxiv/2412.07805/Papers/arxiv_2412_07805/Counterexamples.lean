module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

import Mathlib.Tactic.FinCases
public import Papers.arxiv_2412_07805.ConcreteWitnesses

/-!
# Machine-Checked Source-Precision Counterexamples

This module provides explicit, machine-checked counterexamples justifying the two mathematical
clarifications documented in `Papers/arxiv_2412_07805/README.md`:

1. **`arxiv_copy.tex` line 807 (Definition 3.5 set-builder typo)**:
   Line 807 writes `{\eta \subset \nu \mid \nu \in A, \diam(\nu) \leq r}` instead of
   `{\eta \subset \nu \mid \nu \in A, \diam(\eta) \leq r}`. On `Square4` at scale `r = 1`, every
   `2`-simplex `ν ∈ A` has `diam(ν) = 2 > 1`, so the literal formula produces the EMPTY set of
   faces at `r = 1` (losing the live `H_1(𝒱_1(Square4)) ≅ ZMod 2` cycle!), whereas filtering by
   `diam(η) ≤ r` preserves `H_1` unconditionally (Lemma 3.8 & Theorem 3.9).

2. **`arxiv_copy.tex` lines 769–776 (Lemma 3.2 `q ≥ 1` and coface tie-avoidance)**:
   - At `q = 0` (`twoPt_q_zero_lune_diam_counterexample`), `0 ∈ lune({1})` on a 2-point space yet
     `diam({0, 1}) = 1 ≠ 0 = diam({1})`, showing `q ≥ 1` is required in Lemma 3.2 and Lemma 3.4.
   - Without equal-diameter coface tie-avoidance (`tiedFour_lune_not_apparent_pair`), on the
     4-point planar `L¹` cloud `{(0,0), (-2,2), (3,3), (5,5)}` with `d(0,3) = d(1,3) = 10`,
     `lune({0,3}) = {2}` has unique vertex `2`, yet `{0,1,3} < {0,2,3}` in
     `simplexWiseVietorisRipsFiltration`, so `({0,3}, {0,2,3})` is NOT an apparent pair—confirming
     a tie-avoidance hypothesis (`NoEqualDiamCofaceTie`, or stronger global
     `HasDistinctEdgeDiameters`) is needed for Lemma 3.2 (even though `reducedMatching` in
     Definition 3.3 remains unconditionally acyclic).
-/

public section

namespace Papers.arxiv_2412_07805

open Finset

/-! ## Counterexample 1: Definition 3.5 Literal Set-Builder Typo (`arxiv_copy.tex:807`) -/

/-- The literal set of simplices written in the display equation of `arxiv_copy.tex:807`,
conditioning face inclusion on `diam(ν) ≤ r` instead of `diam(η) ≤ r`. -/
noncomputable def literalDisplay807Faces {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) : Set (Finset X) :=
  {η : Finset X |
    η.Nonempty ∧ ∃ ν ∈ distilledSeedSet ψ q L hL, simplexDiam ν.1 ≤ r ∧ η ⊆ ν.1}

/-- **Counterexample to literal `arxiv_copy.tex:807`**:
On `Square4` at scale `r = 1`, `literalDisplay807Faces` is completely EMPTY (`= ∅`) because every
`2`-simplex in `Square4` has diameter `≥ 2 > 1`, even though `H_1(𝒱_1(Square4))` is nontrivial! -/
theorem sq4_literalDisplay807Faces_at_one_eq_empty :
    literalDisplay807Faces ψSq4 1 (luneFunction ψSq4 1) (luneFunction_isLuneFunction ψSq4 1) 1 =
      ∅ ∧
    Nontrivial (homology (vietorisRipsComplex Square4 1) 1) := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr ?_, nontrivial_homology_vr_square4_at_one⟩
  rintro η ⟨_, ν, _, hdiam, _⟩
  exact sq4_no_two_simplex_at_scale_one ν ⟨ν.nonempty, hdiam⟩

/-! ## Counterexample 2a: Lemma 3.2 & Lemma 3.4 Fail at `q = 0` (`arxiv_copy.tex:770,774`) -/

/-- Planar `L¹` coordinates of the 2-point unit segment `TwoPt`. -/
def twoPtCoords : Fin 2 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)

instance : InjectiveCoords twoPtCoords where
  injective u v huv := by
    fin_cases u
    · fin_cases v
      · rfl
      · norm_num [twoPtCoords] at huv
    · fin_cases v
      · norm_num [twoPtCoords] at huv
      · rfl

/-- 2-point planar `L¹` metric space refuting Lemma 3.2 at `q = 0`. -/
abbrev TwoPt := PlanarL1Cloud twoPtCoords

/-- Canonical vertex labeling `ψ` on `TwoPt`. -/
abbrev ψTwo : TwoPt ≃ Fin (Fintype.card TwoPt) := planarLabelEquiv twoPtCoords

/-- At `q = 0`, `⟨0⟩ ∈ lune({⟨1⟩})` on `TwoPt`, yet `diam(insert ⟨0⟩ {⟨1⟩}) = 1 ≠ 0 = diam({⟨1⟩})`,
refuting `diam(⟨x τ⟩) = diam(τ)` (`arxiv_copy.tex:774`) when `q = 0`. -/
theorem twoPt_q_zero_lune_diam_counterexample :
    (⟨0⟩ : TwoPt) ∈ lune ψTwo ({(⟨1⟩ : TwoPt)} : Finset TwoPt) ∧
    simplexDiam (insert (⟨0⟩ : TwoPt) ({⟨1⟩} : Finset TwoPt)) ≠
      simplexDiam ({(⟨1⟩ : TwoPt)} : Finset TwoPt) := by
  refine ⟨?_, ?_⟩
  · rw [mem_lune_iff]
    intro y hy
    have hy1 : y = ⟨1⟩ := Finset.mem_singleton.mp hy
    subst hy1
    have her : insert (⟨0⟩ : TwoPt) (({⟨1⟩} : Finset TwoPt).erase ⟨1⟩) = {⟨0⟩} := by decide
    rw [her]
    exact (simplexLT_singleton_iff ψTwo ⟨0⟩ ⟨1⟩).mpr (by decide)
  · rw [show insert (⟨0⟩ : TwoPt) ({⟨1⟩} : Finset TwoPt) = {⟨0⟩, ⟨1⟩} from rfl,
      simplexDiam_pair, simplexDiam_singleton]
    have hd01 : dist (⟨0⟩ : TwoPt) ⟨1⟩ = 1 := by
      change |(0 : ℝ) - 1| + |(0 : ℝ) - 0| = 1
      norm_num
    rw [hd01]
    norm_num

/-! ## Counterexample 2b: Tied Edge Diameters Break Lemma 3.2 (`arxiv_copy.tex:771,775`) -/

/-- Planar `L¹` coordinates of the 4-point tied-distance space `TiedFour`. -/
def tiedFourCoords : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (-2, 2)
  | 2 => (3, 3)
  | 3 => (5, 5)

instance : InjectiveCoords tiedFourCoords where
  injective u v huv := by
    fin_cases u
    · fin_cases v
      · rfl
      · norm_num [tiedFourCoords] at huv
      · norm_num [tiedFourCoords] at huv
      · norm_num [tiedFourCoords] at huv
    · fin_cases v
      · norm_num [tiedFourCoords] at huv
      · rfl
      · norm_num [tiedFourCoords] at huv
      · norm_num [tiedFourCoords] at huv
    · fin_cases v
      · norm_num [tiedFourCoords] at huv
      · norm_num [tiedFourCoords] at huv
      · rfl
      · norm_num [tiedFourCoords] at huv
    · fin_cases v
      · norm_num [tiedFourCoords] at huv
      · norm_num [tiedFourCoords] at huv
      · norm_num [tiedFourCoords] at huv
      · rfl

/-- 4-point planar `L¹` metric space with tied edge diameters `d(0,3) = d(1,3) = 10`. -/
abbrev TiedFour := PlanarL1Cloud tiedFourCoords

/-- Canonical vertex labeling `ψ` on `TiedFour`. -/
abbrev ψTied : TiedFour ≃ Fin (Fintype.card TiedFour) := planarLabelEquiv tiedFourCoords

theorem tied_dist_03 : dist (⟨0⟩ : TiedFour) ⟨3⟩ = 10 := by
  change |(0 : ℝ) - 5| + |(0 : ℝ) - 5| = 10
  norm_num

theorem tied_dist_13 : dist (⟨1⟩ : TiedFour) ⟨3⟩ = 10 := by
  change |(-2 : ℝ) - 5| + |(2 : ℝ) - 5| = 10
  norm_num

theorem tied_dist_01 : dist (⟨0⟩ : TiedFour) ⟨1⟩ = 4 := by
  change |(0 : ℝ) - -2| + |(0 : ℝ) - 2| = 4
  norm_num

theorem tied_dist_02 : dist (⟨0⟩ : TiedFour) ⟨2⟩ = 6 := by
  change |(0 : ℝ) - 3| + |(0 : ℝ) - 3| = 6
  norm_num

theorem tied_dist_23 : dist (⟨2⟩ : TiedFour) ⟨3⟩ = 4 := by
  change |(3 : ℝ) - 5| + |(3 : ℝ) - 5| = 4
  norm_num

/-- **Counterexample to Lemma 3.2 without coface tie-avoidance (`NoEqualDiamCofaceTie`)**:
On `TiedFour`, for the `1`-simplex `τ = {⟨0⟩, ⟨3⟩}`, `lune(τ) = {⟨2⟩}` is nonempty with unique
(hence earliest) vertex `x = ⟨2⟩`, yet `(τ, insert x τ)` is NOT an apparent pair because `{⟨0⟩,
⟨1⟩, ⟨3⟩}` is a proper coface of `τ` appearing strictly earlier in
`simplexWiseVietorisRipsFiltration`. -/
theorem tiedFour_lune_not_apparent_pair :
    ∃ (τ : Simplex TiedFour 1) (hlune : (lune ψTied τ.1).Nonempty),
      lune ψTied τ.1 = {⟨2⟩} ∧
      ¬ IsApparentPair (simplexWiseVietorisRipsFiltration TiedFour ψTied) 1
          (vrIndexOf ψTied τ.1 τ.nonempty)
          (vrIndexOf ψTied
            (insert (earliestPoint ψTied (lune ψTied τ.1) hlune) τ.1)
            (Finset.insert_nonempty _ τ.1)) := by
  let τ : Simplex TiedFour 1 := ⟨{⟨0⟩, ⟨3⟩}, by decide⟩
  have hd03 : simplexDiam τ.1 = 10 := by
    change simplexDiam ({(⟨0⟩ : TiedFour), ⟨3⟩} : Finset TiedFour) = 10
    rw [simplexDiam_pair, tied_dist_03]
  have hlune_eq : lune ψTied τ.1 = {⟨2⟩} := by
    ext z
    rw [mem_lune_iff]
    have hz_cases : z = ⟨0⟩ ∨ z = ⟨1⟩ ∨ z = ⟨2⟩ ∨ z = ⟨3⟩ := by
      obtain ⟨iz⟩ := z
      fin_cases iz
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hz_cases with rfl | rfl | rfl | rfl
    · simp only [show (⟨0⟩ : TiedFour) ∉ ({⟨2⟩} : Finset TiedFour) by decide, iff_false]
      intro hall
      have h := hall ⟨0⟩ (by decide)
      have her : insert (⟨0⟩ : TiedFour) (τ.1.erase ⟨0⟩) = τ.1 := by decide
      rw [her] at h
      exact simplexLT_irrefl ψTied ⟨⟨0⟩, by decide⟩ h
    · simp only [show (⟨1⟩ : TiedFour) ∉ ({⟨2⟩} : Finset TiedFour) by decide, iff_false]
      intro hall
      have h := hall ⟨0⟩ (by decide)
      have her : insert (⟨1⟩ : TiedFour) (τ.1.erase ⟨0⟩) = {⟨1⟩, ⟨3⟩} := by decide
      rw [her] at h
      have hd13 : simplexDiam ({(⟨1⟩ : TiedFour), ⟨3⟩} : Finset TiedFour) = 10 := by
        rw [simplexDiam_pair, tied_dist_13]
      rcases h with hdlt | ⟨_, hdim | ⟨_, hlex⟩⟩
      · rw [hd13, hd03] at hdlt
        exact lt_irrefl _ hdlt
      · have hdim13 : simplexDim ({(⟨1⟩ : TiedFour), ⟨3⟩} : Finset TiedFour) = 1 := by
          rw [simplexDim_def]
          decide
        have hdim03 : simplexDim τ.1 = 1 := by
          rw [simplexDim_def]
          decide
        rw [hdim13, hdim03] at hdim
        exact lt_irrefl _ hdim
      · have hrev :
            List.Lex (· < ·) (sortSimplex ψTied τ.1) (sortSimplex ψTied {⟨1⟩, ⟨3⟩}) :=
          (sortSimplex_insert_lex_iff ψTied (by decide) (by decide)).mpr (by decide)
        exact Std.Asymm.asymm _ _ hrev hlex
    · simp only [Finset.mem_singleton, iff_true]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy3
      · left
        have her : insert (⟨2⟩ : TiedFour) (τ.1.erase ⟨0⟩) = {⟨2⟩, ⟨3⟩} := by decide
        rw [her, simplexDiam_pair, tied_dist_23, hd03]
        norm_num
      · have hy_eq : y = ⟨3⟩ := Finset.mem_singleton.mp hy3
        subst hy_eq
        left
        have her : insert (⟨2⟩ : TiedFour) (τ.1.erase ⟨3⟩) = {⟨2⟩, ⟨0⟩} := by decide
        rw [her, simplexDiam_pair, dist_comm, tied_dist_02, hd03]
        norm_num
    · simp only [show (⟨3⟩ : TiedFour) ∉ ({⟨2⟩} : Finset TiedFour) by decide, iff_false]
      intro hall
      have h := hall ⟨3⟩ (by decide)
      have her : insert (⟨3⟩ : TiedFour) (τ.1.erase ⟨3⟩) = τ.1 := by decide
      rw [her] at h
      exact simplexLT_irrefl ψTied ⟨⟨0⟩, by decide⟩ h
  have hlune : (lune ψTied τ.1).Nonempty := by
    rw [hlune_eq]
    exact Finset.singleton_nonempty (⟨2⟩ : TiedFour)
  refine ⟨τ, hlune, hlune_eq, fun hap => ?_⟩
  have hx_eq : earliestPoint ψTied (lune ψTied τ.1) hlune = ⟨2⟩ := by
    have hmem : earliestPoint ψTied (lune ψTied τ.1) hlune ∈ ({⟨2⟩} : Finset TiedFour) :=
      hlune_eq ▸ earliestPoint_mem ψTied (lune ψTied τ.1) hlune
    exact Finset.mem_singleton.mp hmem
  let F := simplexWiseVietorisRipsFiltration TiedFour ψTied
  have hcard_i : (F.simplex (vrIndexOf ψTied τ.1 τ.nonempty)).card = 2 := by
    rw [simplex_vrIndexOf]
    exact τ.2
  have hear := ((isApparentPair_iff_latestFace_earliestCoface F hcard_i).mp hap).2
  let s013 : Finset TiedFour := {⟨0⟩, ⟨1⟩, ⟨3⟩}
  have hs013_ne : s013.Nonempty := ⟨⟨0⟩, by decide⟩
  have hssub : F.simplex (vrIndexOf ψTied τ.1 τ.nonempty) ⊂
      F.simplex (vrIndexOf ψTied s013 hs013_ne) := by
    rw [simplex_vrIndexOf, simplex_vrIndexOf]
    decide
  have hle_idx := hear.2 (vrIndexOf ψTied s013 hs013_ne) hssub
  have hlt_idx :
      vrIndexOf ψTied s013 hs013_ne <
        vrIndexOf ψTied (insert (earliestPoint ψTied (lune ψTied τ.1) hlune) τ.1)
          (Finset.insert_nonempty _ τ.1) := by
    rw [vrSortedSimplex_lt_iff ψTied]
    have hv1 : (vrSortedSimplex ψTied (vrIndexOf ψTied s013 hs013_ne)).val = s013 :=
      simplex_vrIndexOf _ _ _
    have hv2 :
        (vrSortedSimplex ψTied
          (vrIndexOf ψTied (insert (earliestPoint ψTied (lune ψTied τ.1) hlune) τ.1)
            (Finset.insert_nonempty _ τ.1))).val = {⟨2⟩, ⟨0⟩, ⟨3⟩} :=
      (simplex_vrIndexOf ψTied _ _).trans (by rw [hx_eq])
    rw [hv1, hv2]
    have hd013 : simplexDiam s013 = 10 := by
      apply le_antisymm
      · rw [simplexDiam_le_iff (by norm_num)]
        intro a ha b hb
        have hcases :
            a = ⟨0⟩ ∨ a = ⟨1⟩ ∨ a = ⟨3⟩ := by
          simpa [s013] using ha
        have hcases_b :
            b = ⟨0⟩ ∨ b = ⟨1⟩ ∨ b = ⟨3⟩ := by
          simpa [s013] using hb
        rcases hcases with rfl | rfl | rfl
        · rcases hcases_b with rfl | rfl | rfl
          · simp
          · rw [tied_dist_01]
            norm_num
          · rw [tied_dist_03]
        · rcases hcases_b with rfl | rfl | rfl
          · rw [dist_comm, tied_dist_01]
            norm_num
          · simp
          · rw [tied_dist_13]
        · rcases hcases_b with rfl | rfl | rfl
          · rw [dist_comm, tied_dist_03]
          · rw [dist_comm, tied_dist_13]
          · simp
      · rw [← tied_dist_03]
        exact dist_le_simplexDiam_of_mem (by decide) (by decide)
    have hd203 : simplexDiam ({(⟨2⟩ : TiedFour), ⟨0⟩, ⟨3⟩} : Finset TiedFour) = 10 := by
      apply le_antisymm
      · rw [simplexDiam_le_iff (by norm_num)]
        intro a ha b hb
        have hcases : a = ⟨2⟩ ∨ a = ⟨0⟩ ∨ a = ⟨3⟩ := by simpa using ha
        have hcases_b : b = ⟨2⟩ ∨ b = ⟨0⟩ ∨ b = ⟨3⟩ := by simpa using hb
        rcases hcases with rfl | rfl | rfl
        · rcases hcases_b with rfl | rfl | rfl
          · simp
          · rw [dist_comm, tied_dist_02]
            norm_num
          · rw [tied_dist_23]
            norm_num
        · rcases hcases_b with rfl | rfl | rfl
          · rw [tied_dist_02]
            norm_num
          · simp
          · rw [tied_dist_03]
        · rcases hcases_b with rfl | rfl | rfl
          · rw [dist_comm, tied_dist_23]
            norm_num
          · rw [dist_comm, tied_dist_03]
          · simp
      · rw [← tied_dist_03]
        exact dist_le_simplexDiam_of_mem (by decide) (by decide)
    right
    have hdim_eq :
        simplexDim s013 = simplexDim ({(⟨2⟩ : TiedFour), ⟨0⟩, ⟨3⟩} : Finset TiedFour) := by
      rw [simplexDim_def, simplexDim_def]
      decide
    refine ⟨by rw [hd013, hd203], Or.inr ⟨hdim_eq, ?_⟩⟩
    have hs_eq : s013 = insert ⟨1⟩ {⟨0⟩, ⟨3⟩} := by decide
    rw [hs_eq]
    exact (sortSimplex_insert_lex_iff ψTied (by decide) (by decide)).mpr (by decide)
  exact not_lt_of_ge hle_idx hlt_idx

end Papers.arxiv_2412_07805
