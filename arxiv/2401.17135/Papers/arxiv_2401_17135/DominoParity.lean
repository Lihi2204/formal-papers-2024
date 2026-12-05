module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.DominoStrip
public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2401_17135.Checkers

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Domino-Tiling Parity and Modulo-2 Invertibility of Parity Checkers

This module formalizes the Domino-Tiling Parity Remark in Section 5 of Johan Wästlund's paper
*Billiards, Checkers, and Quadratic Reciprocity* (`arXiv:2401.17135v1`), proved unconditionally
under standard Lean axioms.

On the $(m - 1) \times (n - 1)$ rectangular lattice region
`Combinatorics.Grid.rectBoard (m - 1) (n - 1) ⊆ ℤ × ℤ`, every domino tiling corresponds
bijectively to a perfect matching between the dark squares `DarkSquare m n` and the light
squares `LightSquare m n` in `Combinatorics.Grid.rectGridGraph`. Expanding the determinant of
the bipartite adjacency matrix `checkersAdjMatrix eqv` over `ZMod 2` ignores permutation signs
(since $\pm 1 = 1$ in $\mathbb{F}_2$) and counts perfect matchings modulo $2$, while nonvanishing
of that determinant is equivalent to bijectivity of the $\mathbb{F}_2$-linear puzzle map
`pebbleMap m n`. Consequently, the number of domino tilings of an $(m - 1) \times (n - 1)$
rectangle is odd if and only if `pebbleMap m n` is bijective.

## Main declarations

- `Papers.arxiv_2401_17135.rectGridToZ2Embedding_mem_rectBoard`,
  `Papers.arxiv_2401_17135.mem_rectBoard_iff_exists_rectGridToZ2Embedding`: bridge between
  `Combinatorics.Grid.rectGridToZ2Embedding` and `Combinatorics.Grid.rectBoard`.
- `Papers.arxiv_2401_17135.PerfectMatching`,
  `Papers.arxiv_2401_17135.matchingToDominoTiling`,
  `Papers.arxiv_2401_17135.dominoTilingsEquivMatching`,
  `Papers.arxiv_2401_17135.card_dominoTilings_eq_card_matching`: canonical bijection between
  domino tilings of `Combinatorics.Grid.rectBoard (m - 1) (n - 1)` and bipartite perfect
  matchings of `Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)`.
- `Papers.arxiv_2401_17135.checkersAdjMatrix`,
  `Papers.arxiv_2401_17135.det_checkersAdjMatrix_eq_card_dominoTilings`,
  `Papers.arxiv_2401_17135.det_checkersAdjMatrix_ne_zero_iff_pebbleMap_bijective`: the
  modulo-$2$ bipartite adjacency matrix, its determinant as the modulo-$2$ domino tiling count,
  and the equivalence between invertibility and bijectivity of `pebbleMap m n`.
- `Papers.arxiv_2401_17135.odd_card_dominoTilings_iff_pebbleMap_bijective`: the main
  domino-tiling parity theorem for all `m n : ℕ`.
- `Papers.arxiv_2401_17135.card_dominoTilings_rectBoard_two`,
  `Papers.arxiv_2401_17135.dominoTilings_one_by_one_card`,
  `Papers.arxiv_2401_17135.not_bijective_pebbleMap_two_two`,
  `Papers.arxiv_2401_17135.dominoTilings_two_by_two_card`,
  `Papers.arxiv_2401_17135.not_bijective_pebbleMap_three_three`,
  `Papers.arxiv_2401_17135.dominoTilings_two_by_three_card`,
  `Papers.arxiv_2401_17135.bijective_pebbleMap_three_four`: exact strip formula and concrete
  witnesses for $1 \times 1$, $2 \times 2$, and $2 \times 3$ rectangles.

## Source correspondence

- `main.tex` (`arXiv:2401.17135v1`): Section 5, unnumbered Remark on Kasteleyn determinants and
  domino-tiling parity.
-/

public section

namespace Papers.arxiv_2401_17135

section RectBoard

/-- The canonical embedding `Combinatorics.Grid.rectGridToZ2Embedding r c` maps every vertex of
`Fin r × Fin c` into `Combinatorics.Grid.rectBoard r c`. -/
theorem rectGridToZ2Embedding_mem_rectBoard {r c : ℕ} (u : Fin r × Fin c) :
    Combinatorics.Grid.rectGridToZ2Embedding r c u ∈ Combinatorics.Grid.rectBoard r c := by
  rw [Combinatorics.Grid.mem_rectBoard, Combinatorics.Grid.rectGridToZ2Embedding_apply]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr u.1.isLt,
    Int.natCast_nonneg _, Int.ofNat_lt.mpr u.2.isLt⟩

/-- A lattice point lies in `Combinatorics.Grid.rectBoard r c` if and only if it is the image of
a vertex of `Fin r × Fin c` under `Combinatorics.Grid.rectGridToZ2Embedding r c`. -/
theorem mem_rectBoard_iff_exists_rectGridToZ2Embedding {r c : ℕ} {p : ℤ × ℤ} :
    p ∈ Combinatorics.Grid.rectBoard r c ↔
      ∃ u : Fin r × Fin c, Combinatorics.Grid.rectGridToZ2Embedding r c u = p := by
  refine ⟨fun hp ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ rectGridToZ2Embedding_mem_rectBoard u⟩
  rw [Combinatorics.Grid.mem_rectBoard] at hp
  refine ⟨(⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), ?_⟩
  rw [Combinatorics.Grid.rectGridToZ2Embedding_apply]
  exact Prod.ext (Int.toNat_of_nonneg hp.1) (Int.toNat_of_nonneg hp.2.2.1)

end RectBoard

section PerfectMatchings

/-- A perfect matching of the $(m - 1) \times (n - 1)$ rectangular grid graph, encoded as a
bijection from dark squares to light squares pairing each dark square with an adjacent light
square. -/
abbrev PerfectMatching (m n : ℕ) : Type :=
  {e : DarkSquare m n ≃ LightSquare m n //
    ∀ d : DarkSquare m n, (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj d.1 (e d).1}

private lemma darkSquare_ne_lightSquare {m n : ℕ} (d : DarkSquare m n) (u : LightSquare m n) :
    d.1 ≠ u.1 := by
  intro h
  have h0 : Combinatorics.Grid.rectGridParity d.1 = 0 := d.parity
  have h1 : Combinatorics.Grid.rectGridParity u.1 = 1 := u.parity
  rw [h, h1] at h0
  exact absurd h0 (by decide)

private lemma emb_darkSquare_ne_lightSquare {m n : ℕ} (d : DarkSquare m n)
    (u : LightSquare m n) :
    Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) d.1 ≠
      Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) u.1 :=
  fun h ↦ darkSquare_ne_lightSquare d u
    ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).injective h)

private lemma rectGridParity_eq_zero_or_one {r c : ℕ} (v : Fin r × Fin c) :
    Combinatorics.Grid.rectGridParity v = 0 ∨ Combinatorics.Grid.rectGridParity v = 1 := by
  rcases Combinatorics.Grid.rectGridParity v with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two-cell domino in $\mathbb{Z}^2$ corresponding to a dark square and its matched light
square. -/
def matchingDomino {m n : ℕ} (M : PerfectMatching m n) (d : DarkSquare m n) : Finset (ℤ × ℤ) :=
  {Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) d.1,
    Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) (M.1 d).1}

/-- Definitional unfolding of `matchingDomino`. -/
theorem matchingDomino_def {m n : ℕ} (M : PerfectMatching m n) (d : DarkSquare m n) :
    matchingDomino M d =
      {Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) d.1,
        Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) (M.1 d).1} := by rfl

/-- Every cell pair produced by `matchingDomino` is a planar lattice domino. -/
theorem isDomino_matchingDomino {m n : ℕ} (M : PerfectMatching m n) (d : DarkSquare m n) :
    Combinatorics.Grid.IsDomino (matchingDomino M d) := by
  rw [matchingDomino_def, Combinatorics.Grid.isDomino_pair_iff,
    (Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).map_rel_iff]
  exact M.2 d

/-- Construct the `Finpartition` of `Combinatorics.Grid.rectBoard (m - 1) (n - 1)` associated
to a perfect matching `M : PerfectMatching m n`. -/
def matchingToDominoTiling (m n : ℕ) (M : PerfectMatching m n) :
    Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1)) where
  parts := Finset.univ.image (matchingDomino M)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro D₁ hD₁ D₂ hD₂ hne
    rcases Finset.mem_image.mp hD₁ with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hD₂ with ⟨d₂, _, rfl⟩
    change Disjoint (matchingDomino M d₁) (matchingDomino M d₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [matchingDomino_def, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    have heq : d₁ = d₂ := by
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with hp₂ | hp₂
      · exact DarkSquare.ext
          ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).injective hp₂)
      · exact (emb_darkSquare_ne_lightSquare d₁ (M.1 d₂) hp₂).elim
      · exact (emb_darkSquare_ne_lightSquare d₂ (M.1 d₁) hp₂.symm).elim
      · exact M.1.injective (LightSquare.ext
          ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).injective hp₂))
    exact hne (congrArg (matchingDomino M) heq)
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨_, ⟨d, rfl⟩, hpD⟩
      simp only [matchingDomino_def, Finset.mem_insert, Finset.mem_singleton] at hpD
      rcases hpD with rfl | rfl <;> exact rectGridToZ2Embedding_mem_rectBoard _
    · rcases mem_rectBoard_iff_exists_rectGridToZ2Embedding.mp hp with ⟨v, rfl⟩
      rcases rectGridParity_eq_zero_or_one v with hv0 | hv1
      · let d : DarkSquare m n := ⟨v, hv0⟩
        refine ⟨matchingDomino M d, ⟨d, rfl⟩, ?_⟩
        rw [matchingDomino_def]
        exact Finset.mem_insert_self _ _
      · let u : LightSquare m n := ⟨v, hv1⟩
        refine ⟨matchingDomino M (M.1.symm u), ⟨M.1.symm u, rfl⟩, ?_⟩
        rw [matchingDomino_def, Equiv.apply_symm_apply]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨d, _, hd⟩
    exact (isDomino_matchingDomino M d).nonempty.ne_empty hd

/-- Membership characterization for the blocks of `matchingToDominoTiling m n M`. -/
@[simp]
theorem mem_parts_matchingToDominoTiling {m n : ℕ} {M : PerfectMatching m n}
    {D : Finset (ℤ × ℤ)} :
    D ∈ (matchingToDominoTiling m n M).parts ↔ ∃ d : DarkSquare m n, matchingDomino M d = D := by
  change D ∈ Finset.univ.image (matchingDomino M) ↔ _
  simp

/-- Every partition produced by `matchingToDominoTiling` is a domino tiling. -/
theorem isDominoTiling_matchingToDominoTiling (m n : ℕ) (M : PerfectMatching m n) :
    (matchingToDominoTiling m n M).IsDominoTiling := by
  rw [Finpartition.isDominoTiling_iff]
  intro D hD
  rcases mem_parts_matchingToDominoTiling.mp hD with ⟨d, rfl⟩
  exact isDomino_matchingDomino M d

private abbrev pairZ2 {m n : ℕ} (d : DarkSquare m n) (u : LightSquare m n) : Finset (ℤ × ℤ) :=
  {Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) d.1,
    Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) u.1}

private lemma domino_part_eq_dark_light_pair {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))} (hP : P.IsDominoTiling)
    {D : Finset (ℤ × ℤ)} (hD : D ∈ P.parts) :
    ∃ (d : DarkSquare m n) (u : LightSquare m n),
      (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj d.1 u.1 ∧ D = pairZ2 d u := by
  rcases Combinatorics.Grid.isDomino_iff.mp (Finpartition.isDominoTiling_iff.mp hP D hD) with
    ⟨p, q, hadj, rfl⟩
  have hp := P.subset hD (Finset.mem_insert_self p {q})
  have hq := P.subset hD (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  rcases mem_rectBoard_iff_exists_rectGridToZ2Embedding.mp hp with ⟨v, rfl⟩
  rcases mem_rectBoard_iff_exists_rectGridToZ2Embedding.mp hq with ⟨w, rfl⟩
  have hvw : (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj v w :=
    ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).map_rel_iff).mp hadj
  rcases (Combinatorics.Grid.isBipartiteWith_rectGridGraph (m - 1) (n - 1)).mem_of_adj hvw with
    ⟨hv0, hw1⟩ | ⟨hv1, hw0⟩
  · exact ⟨⟨v, hv0⟩, ⟨w, hw1⟩, hvw, rfl⟩
  · exact ⟨⟨w, hw0⟩, ⟨v, hv1⟩, hvw.symm, Finset.pair_comm _ _⟩

private lemma exists_light_partner {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))} (hP : P.IsDominoTiling)
    (d : DarkSquare m n) :
    ∃ u : LightSquare m n,
      (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj d.1 u.1 ∧ pairZ2 d u ∈ P.parts := by
  rcases P.exists_mem (rectGridToZ2Embedding_mem_rectBoard d.1) with ⟨D, hD, hdD⟩
  rcases domino_part_eq_dark_light_pair hP hD with ⟨d', u, hadj, rfl⟩
  simp only [pairZ2, Finset.mem_insert, Finset.mem_singleton] at hdD
  rcases hdD with hdd' | hdu
  · have hEq : d = d' := DarkSquare.ext
      ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).injective hdd')
    exact hEq ▸ ⟨u, hadj, hD⟩
  · exact (emb_darkSquare_ne_lightSquare d u hdu).elim

private lemma exists_dark_partner {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))} (hP : P.IsDominoTiling)
    (u : LightSquare m n) :
    ∃ d : DarkSquare m n,
      (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj d.1 u.1 ∧ pairZ2 d u ∈ P.parts := by
  rcases P.exists_mem (rectGridToZ2Embedding_mem_rectBoard u.1) with ⟨D, hD, huD⟩
  rcases domino_part_eq_dark_light_pair hP hD with ⟨d, u', hadj, rfl⟩
  simp only [pairZ2, Finset.mem_insert, Finset.mem_singleton] at huD
  rcases huD with hud | huu'
  · exact (emb_darkSquare_ne_lightSquare d u hud.symm).elim
  · have hEq : u = u' := LightSquare.ext
      ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).injective huu')
    exact hEq ▸ ⟨d, hadj, hD⟩

private lemma light_partner_unique {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))} {d : DarkSquare m n}
    {u₁ u₂ : LightSquare m n} (h₁ : pairZ2 d u₁ ∈ P.parts) (h₂ : pairZ2 d u₂ ∈ P.parts) :
    u₁ = u₂ := by
  have hEq := P.eq_of_mem_parts h₁ h₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hmem : Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) u₁.1 ∈ pairZ2 d u₂ :=
    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [pairZ2, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hu1d | hu1u2
  · exact (emb_darkSquare_ne_lightSquare d u₁ hu1d.symm).elim
  · exact LightSquare.ext
      ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).injective hu1u2)

private lemma dark_partner_unique {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))} {d₁ d₂ : DarkSquare m n}
    {u : LightSquare m n} (h₁ : pairZ2 d₁ u ∈ P.parts) (h₂ : pairZ2 d₂ u ∈ P.parts) :
    d₁ = d₂ := by
  have hEq := P.eq_of_mem_parts h₁ h₂
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hmem : Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1) d₁.1 ∈ pairZ2 d₂ u :=
    hEq ▸ Finset.mem_insert_self _ _
  simp only [pairZ2, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hd1d2 | hd1u
  · exact DarkSquare.ext
      ((Combinatorics.Grid.rectGridToZ2Embedding (m - 1) (n - 1)).injective hd1d2)
  · exact (emb_darkSquare_ne_lightSquare d₁ u hd1u).elim

/-- Extract the perfect matching of `Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)` induced by
a domino tiling `P` of `Combinatorics.Grid.rectBoard (m - 1) (n - 1)`. -/
noncomputable def dominoTilingToMatching (m n : ℕ)
    (P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))) (hP : P.IsDominoTiling) :
    PerfectMatching m n :=
  ⟨{ toFun := fun d ↦ Classical.choose (exists_light_partner hP d)
     invFun := fun u ↦ Classical.choose (exists_dark_partner hP u)
     left_inv := fun d ↦ dark_partner_unique
       (Classical.choose_spec (exists_dark_partner hP
         (Classical.choose (exists_light_partner hP d)))).2
       (Classical.choose_spec (exists_light_partner hP d)).2
     right_inv := fun u ↦ light_partner_unique
       (Classical.choose_spec (exists_light_partner hP
         (Classical.choose (exists_dark_partner hP u)))).2
       (Classical.choose_spec (exists_dark_partner hP u)).2 },
   fun d ↦ (Classical.choose_spec (exists_light_partner hP d)).1⟩

/-- Every dark square and its matched light square under `dominoTilingToMatching` form a block of
the original domino tiling `P`. -/
theorem matchingDomino_dominoTilingToMatching_mem_parts {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))} (hP : P.IsDominoTiling)
    (d : DarkSquare m n) :
    matchingDomino (dominoTilingToMatching m n P hP) d ∈ P.parts :=
  (Classical.choose_spec (exists_light_partner hP d)).2

/-- Canonical bijection between domino tilings of `Combinatorics.Grid.rectBoard (m - 1) (n - 1)`
and perfect matchings of `Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)`. -/
noncomputable def dominoTilingsEquivMatching (m n : ℕ) :
    {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1)) // P.IsDominoTiling} ≃
      PerfectMatching m n where
  toFun P := dominoTilingToMatching m n P.1 P.2
  invFun M := ⟨matchingToDominoTiling m n M, isDominoTiling_matchingToDominoTiling m n M⟩
  left_inv P := by
    apply Subtype.ext
    ext D
    rw [mem_parts_matchingToDominoTiling]
    refine ⟨fun ⟨d, hd⟩ ↦ hd ▸ matchingDomino_dominoTilingToMatching_mem_parts P.2 d,
      fun hD ↦ ?_⟩
    rcases domino_part_eq_dark_light_pair P.2 hD with ⟨d, u, _, rfl⟩
    have hmem := matchingDomino_dominoTilingToMatching_mem_parts P.2 d
    have hu : (dominoTilingToMatching m n P.1 P.2).1 d = u :=
      light_partner_unique hmem hD
    exact ⟨d, by rw [matchingDomino_def, hu]⟩
  right_inv M := by
    apply Subtype.ext
    ext d : 1
    have h1 := matchingDomino_dominoTilingToMatching_mem_parts
      (isDominoTiling_matchingToDominoTiling m n M) d
    have h2 : matchingDomino M d ∈ (matchingToDominoTiling m n M).parts :=
      mem_parts_matchingToDominoTiling.mpr ⟨d, rfl⟩
    exact light_partner_unique h1 h2

/-- Evaluation of `dominoTilingsEquivMatching`. -/
@[simp]
theorem dominoTilingsEquivMatching_apply (m n : ℕ)
    (P : {P : Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1)) //
      P.IsDominoTiling}) :
    dominoTilingsEquivMatching m n P = dominoTilingToMatching m n P.1 P.2 := by rfl

/-- Evaluation of the inverse of `dominoTilingsEquivMatching`. -/
@[simp]
theorem coe_dominoTilingsEquivMatching_symm_apply (m n : ℕ) (M : PerfectMatching m n) :
    ((dominoTilingsEquivMatching m n).symm M :
        Finpartition (Combinatorics.Grid.rectBoard (m - 1) (n - 1))) =
      matchingToDominoTiling m n M := by rfl

/-- The number of domino tilings of `Combinatorics.Grid.rectBoard (m - 1) (n - 1)` equals the
number of perfect matchings between dark and light squares of
`Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)`. -/
theorem card_dominoTilings_eq_card_matching (m n : ℕ) :
    (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard (m - 1) (n - 1))).card =
      Fintype.card (PerfectMatching m n) := by
  classical
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact (Equiv.subtypeEquivRight (fun _ ↦ Finpartition.mem_dominoTilings)).trans
    (dominoTilingsEquivMatching m n)

end PerfectMatchings

section AdjacencyDeterminant

/-- The $\mathbb{F}_2$-valued bipartite adjacency matrix of the $(m - 1) \times (n - 1)$
checkerboard indexed by `DarkSquare m n` via a chosen bijection
`eqv : DarkSquare m n ≃ LightSquare m n`: entry `(i, j)` is `1` if light square `eqv i` is
adjacent to dark square `j`, and `0` otherwise. -/
def checkersAdjMatrix {m n : ℕ} (eqv : DarkSquare m n ≃ LightSquare m n) :
    Matrix (DarkSquare m n) (DarkSquare m n) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj (eqv i).1 j.1 then 1 else 0

/-- Definitional unfolding of `checkersAdjMatrix`. -/
theorem checkersAdjMatrix_def {m n : ℕ} (eqv : DarkSquare m n ≃ LightSquare m n) :
    checkersAdjMatrix eqv =
      Matrix.of fun i j ↦
        if (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj (eqv i).1 j.1 then
          1
        else 0 := by
  rfl

/-- Entry evaluation of `checkersAdjMatrix`. -/
@[simp, grind =]
theorem checkersAdjMatrix_apply {m n : ℕ} (eqv : DarkSquare m n ≃ LightSquare m n)
    (i j : DarkSquare m n) :
    checkersAdjMatrix eqv i j =
      if (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj (eqv i).1 j.1 then 1 else 0 := by
  rfl

private lemma unitsInt_smul_zmod2 (u : ℤˣ) (x : ZMod 2) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [Units.neg_smul, one_smul]
    fin_cases x <;> rfl

private lemma prod_ite_one_zero_zmod2 {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∏ i : α, if P i then (1 : ZMod 2) else 0) = if ∀ i : α, P i then 1 else 0 := by
  by_cases h : ∀ i : α, P i
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

/-- Modulo $2$, the determinant of `checkersAdjMatrix eqv` equals the number of domino tilings of
`Combinatorics.Grid.rectBoard (m - 1) (n - 1)`. -/
theorem det_checkersAdjMatrix_eq_card_dominoTilings {m n : ℕ}
    (eqv : DarkSquare m n ≃ LightSquare m n) :
    (checkersAdjMatrix eqv).det =
      ((Finpartition.dominoTilings (Combinatorics.Grid.rectBoard (m - 1) (n - 1))).card :
        ZMod 2) := by
  rw [Matrix.det_apply]
  have hsum :
      (∑ σ : Equiv.Perm (DarkSquare m n),
        Equiv.Perm.sign σ • ∏ i : DarkSquare m n, checkersAdjMatrix eqv (σ i) i) =
      ∑ σ : Equiv.Perm (DarkSquare m n),
        if ∀ i : DarkSquare m n,
            (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj (eqv (σ i)).1 i.1 then
          (1 : ZMod 2)
        else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [unitsInt_smul_zmod2]
    simp only [checkersAdjMatrix_apply]
    exact prod_ite_one_zero_zmod2 _
  rw [hsum, Finset.sum_boole, card_dominoTilings_eq_card_matching]
  congr 1
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun σ ↦ ⟨σ.1.trans eqv, fun d ↦ (σ.2 d).symm⟩
      invFun := fun M ↦ ⟨M.1.trans eqv.symm, fun i ↦ by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        exact (M.2 i).symm⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext
        apply Equiv.ext
        intro d
        simp
      right_inv := fun M ↦ by
        apply Subtype.ext
        apply Equiv.ext
        intro d
        simp }

private lemma mulVecLin_checkersAdjMatrix_eq {m n : ℕ}
    (eqv : DarkSquare m n ≃ LightSquare m n) :
    (checkersAdjMatrix eqv).mulVecLin =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eqv).toLinearMap.comp (pebbleMap m n) := by
  apply LinearMap.ext
  intro c
  funext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, checkersAdjMatrix_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, pebbleMap_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

private lemma zmod2_isUnit_iff_ne_zero (x : ZMod 2) : IsUnit x ↔ x ≠ 0 := by
  fin_cases x
  · exact ⟨fun h ↦ absurd h not_isUnit_zero, fun h ↦ absurd rfl h⟩
  · exact ⟨fun _ ↦ one_ne_zero, fun _ ↦ isUnit_one⟩

/-- The modulo-$2$ adjacency matrix `checkersAdjMatrix eqv` has nonzero determinant if and only if
`pebbleMap m n` is bijective. -/
theorem det_checkersAdjMatrix_ne_zero_iff_pebbleMap_bijective {m n : ℕ}
    (eqv : DarkSquare m n ≃ LightSquare m n) :
    (checkersAdjMatrix eqv).det ≠ 0 ↔ Function.Bijective (pebbleMap m n) := by
  let A := checkersAdjMatrix eqv
  have h1 : A.det ≠ 0 ↔ IsUnit A.det := (zmod2_isUnit_iff_ne_zero A.det).symm
  have h2 : IsUnit A.det ↔ IsUnit A := (Matrix.isUnit_iff_isUnit_det (A := A)).symm
  have h3 : IsUnit A ↔ IsUnit (Matrix.toLinAlgEquiv' A) :=
    (MulEquiv.isUnit_map
      (Matrix.toLinAlgEquiv' (R := ZMod 2) (n := DarkSquare m n)).toMulEquiv).symm
  have h4 : IsUnit (Matrix.toLinAlgEquiv' A) ↔ Function.Bijective (Matrix.toLinAlgEquiv' A) :=
    Module.End.isUnit_iff (Matrix.toLinAlgEquiv' A)
  have h5 : (Matrix.toLinAlgEquiv' A : CheckerConfig m n → CheckerConfig m n) =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eqv) ∘ (pebbleMap m n) := by
    ext c i
    rw [Matrix.toLinAlgEquiv'_apply]
    have hmul := congrFun (congrArg DFunLike.coe (mulVecLin_checkersAdjMatrix_eq eqv)) c
    simpa only [Matrix.mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Function.comp_apply] using congrFun hmul i
  have h6 :
      Function.Bijective (Matrix.toLinAlgEquiv' A) ↔ Function.Bijective (pebbleMap m n) := by
    rw [h5]
    exact (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eqv).bijective.of_comp_iff' (pebbleMap m n)
  exact h1.trans (h2.trans (h3.trans (h4.trans h6)))

end AdjacencyDeterminant

section MainParityTheorem

private lemma odd_iff_natCast_zmod2_ne_zero (k : ℕ) : Odd k ↔ ((k : ZMod 2) ≠ 0) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]

/-- **Domino-Tiling Parity Theorem**: the number of domino tilings of an $(m - 1) \times (n - 1)$
rectangle is odd if and only if the $\mathbb{F}_2$-linear Parity Checkers map `pebbleMap m n` is
bijective (equivalently, every pebble puzzle on the $(m - 1) \times (n - 1)$ checkerboard has a
unique solution). -/
theorem odd_card_dominoTilings_iff_pebbleMap_bijective (m n : ℕ) :
    Odd (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard (m - 1) (n - 1))).card ↔
      Function.Bijective (pebbleMap m n) := by
  by_cases hpar : Even (m - 1) ∨ Even (n - 1)
  · obtain ⟨eqv⟩ := Fintype.card_eq.mp (card_darkSquare_eq_card_lightSquare hpar)
    rw [odd_iff_natCast_zmod2_ne_zero, ← det_checkersAdjMatrix_eq_card_dominoTilings eqv,
      det_checkersAdjMatrix_ne_zero_iff_pebbleMap_bijective eqv]
  · push Not at hpar
    have hodd : Odd ((m - 1) * (n - 1)) :=
      hpar.1.mul hpar.2
    have hcard_odd : Odd (Combinatorics.Grid.rectBoard (m - 1) (n - 1)).card := by
      simpa only [Combinatorics.Grid.card_rectBoard] using hodd
    have hempty :
        Finpartition.dominoTilings (Combinatorics.Grid.rectBoard (m - 1) (n - 1)) = ∅ :=
      Finpartition.dominoTilings_eq_empty_of_odd hcard_odd
    constructor
    · intro h
      rw [hempty, Finset.card_empty] at h
      exact absurd h (by decide)
    · intro hbij
      exfalso
      have hcard_fun : Fintype.card (CheckerConfig m n) = Fintype.card (PebblePuzzle m n) :=
        Fintype.card_of_bijective hbij
      simp only [Fintype.card_fun, ZMod.card] at hcard_fun
      have hsq : Fintype.card (DarkSquare m n) = Fintype.card (LightSquare m n) :=
        Nat.pow_right_injective (by omega : 1 < 2) hcard_fun
      have hsum := card_darkSquare_add_card_lightSquare m n
      rw [hsq] at hsum
      rcases hodd with ⟨k, hk⟩
      omega

end MainParityTheorem

section StripAndWitnesses

private def shiftCell (t : ℤ × ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + t.1, p.2 + t.2)

private lemma shiftCell_injective (t : ℤ × ℤ) : Function.Injective (shiftCell t) := by
  intro p q h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  exact Prod.ext (by omega) (by omega)

private lemma shiftCell_neg_cancel (t p : ℤ × ℤ) : shiftCell (-t) (shiftCell t p) = p := by
  exact Prod.ext (by simp [shiftCell]) (by simp [shiftCell])

private lemma shiftCell_cancel_neg (t p : ℤ × ℤ) : shiftCell t (shiftCell (-t) p) = p := by
  exact Prod.ext (by simp [shiftCell]) (by simp [shiftCell])

private lemma image_shiftCell_cancel (t : ℤ × ℤ) (D : Finset (ℤ × ℤ)) :
    (D.image (shiftCell t)).image (shiftCell (-t)) = D := by
  ext p
  simp only [Finset.mem_image]
  refine ⟨fun ⟨_, ⟨q, hq, rfl⟩, hqp⟩ ↦ ?_,
    fun hp ↦ ⟨shiftCell t p, ⟨p, hp, rfl⟩, shiftCell_neg_cancel t p⟩⟩
  rw [shiftCell_neg_cancel] at hqp
  exact hqp ▸ hq

private lemma image_shiftCell_neg_cancel (t : ℤ × ℤ) (D : Finset (ℤ × ℤ)) :
    (D.image (shiftCell (-t))).image (shiftCell t) = D := by
  simpa only [neg_neg] using image_shiftCell_cancel (-t) D

private lemma isDomino_image_shiftCell (t : ℤ × ℤ) {D : Finset (ℤ × ℤ)} :
    Combinatorics.Grid.IsDomino (D.image (shiftCell t)) ↔ Combinatorics.Grid.IsDomino D := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Combinatorics.Grid.isDomino_iff.mp h with ⟨a, b, hadj, hEq⟩
    have hD : D = {shiftCell (-t) a, shiftCell (-t) b} := by
      rw [← image_shiftCell_cancel t D, hEq]
      simp [Finset.image_insert, Finset.image_singleton]
    rw [hD, Combinatorics.Grid.isDomino_pair_iff, Combinatorics.Grid.gridGraphZ2_adj]
    rw [Combinatorics.Grid.gridGraphZ2_adj] at hadj
    simp only [shiftCell, Prod.fst_neg, Prod.snd_neg]
    omega
  · rcases Combinatorics.Grid.isDomino_iff.mp h with ⟨u, v, hadj, rfl⟩
    rw [Finset.image_insert, Finset.image_singleton, Combinatorics.Grid.isDomino_pair_iff,
      Combinatorics.Grid.gridGraphZ2_adj]
    rw [Combinatorics.Grid.gridGraphZ2_adj] at hadj
    simp only [shiftCell]
    omega

private def translatePartition (t : ℤ × ℤ) {R S : Finset (ℤ × ℤ)}
    (hRS : R.image (shiftCell t) = S) (P : Finpartition R) : Finpartition S where
  parts := P.parts.image (Finset.image (shiftCell t))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨D₁, hD₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨D₂, hD₂, rfl⟩
    change Disjoint (D₁.image (shiftCell t)) (D₂.image (shiftCell t))
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, hpEq⟩
    have hp : p₁ = p₂ := (shiftCell_injective t hpEq).symm
    have hD : D₁ = D₂ := P.eq_of_mem_parts hD₁ hD₂ hp₁ (hp ▸ hp₂)
    exact hne (by rw [hD])
  sup_parts := by
    rw [← hRS, Finset.sup_eq_biUnion]
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    refine ⟨?_, fun ⟨p, hpR, hpq⟩ ↦ ?_⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, hqD⟩
      rcases Finset.mem_image.mp hqD with ⟨p, hpD, rfl⟩
      exact ⟨p, P.subset hD hpD, rfl⟩
    · rcases P.exists_mem hpR with ⟨D, hD, hpD⟩
      exact ⟨D.image (shiftCell t), ⟨D, hD, rfl⟩,
        Finset.mem_image.mpr ⟨p, hpD, hpq⟩⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨D, hD, hDeq⟩
    exact ((P.nonempty_of_mem_parts hD).image (shiftCell t)).ne_empty hDeq

private lemma card_dominoTilings_image_shiftCell (t : ℤ × ℤ) (R : Finset (ℤ × ℤ)) :
    (Finpartition.dominoTilings (R.image (shiftCell t))).card =
      (Finpartition.dominoTilings R).card := by
  symm
  refine Finset.card_bij (fun P _ ↦ translatePartition t rfl P) ?_ ?_ ?_
  · intro P hP
    rw [Finpartition.mem_dominoTilings, Finpartition.isDominoTiling_iff] at hP ⊢
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨D', hD', rfl⟩
    exact (isDomino_image_shiftCell t).mpr (hP D' hD')
  · intro P₁ _ P₂ _ hEq
    ext D
    have hparts := congrArg Finpartition.parts hEq
    have hmem_iff : ∀ P : Finpartition R,
        D.image (shiftCell t) ∈ (translatePartition t rfl P).parts ↔ D ∈ P.parts := fun P ↦ by
      change D.image (shiftCell t) ∈ P.parts.image (Finset.image (shiftCell t)) ↔ D ∈ P.parts
      simp only [Finset.mem_image]
      exact ⟨fun ⟨D', hD', hEq'⟩ ↦ (Finset.image_injective (shiftCell_injective t) hEq') ▸ hD',
        fun hD ↦ ⟨D, hD, rfl⟩⟩
    rw [← hmem_iff P₁, ← hmem_iff P₂, hparts]
  · intro Q hQ
    refine ⟨translatePartition (-t) (image_shiftCell_cancel t R) Q, ?_, ?_⟩
    · rw [Finpartition.mem_dominoTilings, Finpartition.isDominoTiling_iff] at hQ ⊢
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨D', hD', rfl⟩
      exact (isDomino_image_shiftCell (-t)).mpr (hQ D' hD')
    · ext E
      change E ∈ (Q.parts.image (Finset.image (shiftCell (-t)))).image
          (Finset.image (shiftCell t)) ↔ E ∈ Q.parts
      simp only [Finset.mem_image]
      refine ⟨?_, fun hE ↦ ⟨E.image (shiftCell (-t)), ⟨E, hE, rfl⟩,
        image_shiftCell_neg_cancel t E⟩⟩
      rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
      rwa [image_shiftCell_neg_cancel]

private lemma image_shiftCell_rectBoard_two (n : ℕ) :
    (Combinatorics.Grid.rectBoard 2 n).image (shiftCell (1, 1)) =
      Combinatorics.Grid.stripBoard n := by
  ext q
  simp only [Finset.mem_image, Combinatorics.Grid.mem_rectBoard,
    Combinatorics.Grid.mem_stripBoard, shiftCell]
  refine ⟨?_, fun ⟨hq1, hq2a, hq2b⟩ ↦ ?_⟩
  · rintro ⟨p, ⟨hp1a, hp1b, hp2a, hp2b⟩, rfl⟩
    exact ⟨by omega, by omega, by omega⟩
  · refine ⟨(q.1 - 1, q.2 - 1), ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    exact Prod.ext (by omega) (by omega)

/-- The $2 \times n$ rectangular lattice region `Combinatorics.Grid.rectBoard 2 n` admits
exactly `Nat.fib (n + 1)` domino tilings, obtained by shifting to
`Combinatorics.Grid.stripBoard n`. -/
theorem card_dominoTilings_rectBoard_two (n : ℕ) :
    (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard 2 n)).card =
      Nat.fib (n + 1) := by
  rw [← card_dominoTilings_image_shiftCell (1, 1) (Combinatorics.Grid.rectBoard 2 n),
    image_shiftCell_rectBoard_two n, Finpartition.card_dominoTilings_stripBoard_eq_fib]

/-- Concrete witness ($m = 2, n = 2$): the $1 \times 1$ rectangle has `0` domino tilings. -/
theorem dominoTilings_one_by_one_card :
    (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard 1 1)).card = 0 := by
  rw [Finpartition.dominoTilings_eq_empty_of_odd
    ⟨0, by simp [Combinatorics.Grid.card_rectBoard]⟩]
  rfl

/-- Concrete witness ($m = 2, n = 2$): `pebbleMap 2 2` is not bijective. -/
theorem not_bijective_pebbleMap_two_two : ¬ Function.Bijective (pebbleMap 2 2) := by
  rw [← odd_card_dominoTilings_iff_pebbleMap_bijective]
  change ¬ Odd (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard 1 1)).card
  rw [dominoTilings_one_by_one_card]
  decide

/-- Concrete witness ($m = 3, n = 3$): the $2 \times 2$ rectangle has `2` domino tilings. -/
theorem dominoTilings_two_by_two_card :
    (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard 2 2)).card = 2 := by
  rw [card_dominoTilings_rectBoard_two]
  decide

/-- Concrete witness ($m = 3, n = 3$): `pebbleMap 3 3` is not bijective. -/
theorem not_bijective_pebbleMap_three_three : ¬ Function.Bijective (pebbleMap 3 3) := by
  rw [← odd_card_dominoTilings_iff_pebbleMap_bijective]
  change ¬ Odd (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard 2 2)).card
  rw [dominoTilings_two_by_two_card]
  decide

/-- Concrete witness ($m = 3, n = 4$): the $2 \times 3$ rectangle has `3` domino tilings. -/
theorem dominoTilings_two_by_three_card :
    (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard 2 3)).card = 3 := by
  rw [card_dominoTilings_rectBoard_two]
  decide

/-- Concrete witness ($m = 3, n = 4$): `pebbleMap 3 4` is bijective. -/
theorem bijective_pebbleMap_three_four : Function.Bijective (pebbleMap 3 4) := by
  rw [← odd_card_dominoTilings_iff_pebbleMap_bijective]
  change Odd (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard 2 3)).card
  rw [dominoTilings_two_by_three_card]
  exact ⟨1, rfl⟩

end StripAndWitnesses

end Papers.arxiv_2401_17135
