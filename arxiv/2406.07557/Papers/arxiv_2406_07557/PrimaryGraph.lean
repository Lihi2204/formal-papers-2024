module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.07557/README.md.
-/

public import Papers.arxiv_2406_07557.Degenerations
public import Papers.arxiv_2406_07557.Variety

/-!
# Primary Degeneration Digraph on Canonical Five-Dimensional Models

This module defines the Figure 1 primary degeneration digraph `PrimaryDegEdge` and its reflexive
transitive closure `GraphReachable` on canonical representatives `Option Heisenberg5Model` of the
five-dimensional complex noncommutative Heisenberg variety `noncommHeisenbergVariety ℂ 5`,
verifies soundness (`degeneratesTo_of_graphReachable`) from the primary degeneration table, and
establishes reachability to the zero algebra `none` ($\mathbb{C}^5$) and key intermediate hubs from
Ivan Kaygorodov and Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*,
Communications in Algebra (2023) (`arXiv:2406.07557v1`). Every theorem is proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.07557».modelStruct`, `Papers.«arxiv-2406.07557».modelIsCanonical`,
  `Papers.«arxiv-2406.07557».modelStruct_mem_noncommHeisenbergVariety`: structure tensors and
  canonical representatives indexed by `Option Heisenberg5Model`.
* `Papers.«arxiv-2406.07557».PrimaryDegEdge`, `Papers.«arxiv-2406.07557».GraphReachable`,
  `Papers.«arxiv-2406.07557».PrimaryDegEdge.isCanonical_endpoints`: Figure 1 primary degeneration
  digraph on canonical models.
* `Papers.«arxiv-2406.07557».degeneratesTo_of_primaryDegEdge`,
  `Papers.«arxiv-2406.07557».degeneratesTo_of_graphReachable`: soundness of Figure 1 graph
  reachability with respect to `AlgebraVariety.DegeneratesTo`.
* `Papers.«arxiv-2406.07557».graphReachable_none_of_isCanonical`: universal reachability to the
  zero algebra `none` ($\mathbb{C}^5$), together with canonical hub reachability lemmas.

## Source correspondence

* `main.tex`, lines 557–631 (Figure 1 primary degeneration digraph)
  and lines 645–893 (primary degeneration table).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Degeneration Graph on Canonical Five-Dimensional Models (Figure 1) -/

section DegenerationGraphDef

/-- Five-dimensional complex structure tensor attached to `u : Option Heisenberg5Model`, mapping
`none` to the abelian algebra `0` ($\mathbb{C}^5$) and `some m` to `heisenbergStructOfMatrix
m.toMatrix`. -/
def modelStruct : Option Heisenberg5Model → AlgStruct ℂ 5
  | none => 0
  | some m => heisenbergStructOfMatrix m.toMatrix

@[simp, grind =] lemma modelStruct_none : modelStruct none = 0 := rfl
@[simp, grind =] lemma modelStruct_some (m : Heisenberg5Model) :
    modelStruct (some m) = heisenbergStructOfMatrix m.toMatrix := rfl

/-- Canonical representative predicate on `Option Heisenberg5Model` (`none` is always canonical). -/
def modelIsCanonical : Option Heisenberg5Model → Prop
  | none => True
  | some m => m.IsCanonical

@[simp, grind =] lemma modelIsCanonical_none : modelIsCanonical none ↔ True := Iff.rfl
@[simp, grind =] lemma modelIsCanonical_some (m : Heisenberg5Model) :
    modelIsCanonical (some m) ↔ m.IsCanonical := Iff.rfl

/-- Every `modelStruct u` belongs to `noncommHeisenbergVariety ℂ 5`. -/
theorem modelStruct_mem_noncommHeisenbergVariety (u : Option Heisenberg5Model) :
    modelStruct u ∈ noncommHeisenbergVariety ℂ 5 := by
  cases u with
  | none => exact zero_mem_noncommHeisenbergVariety ℂ 5
  | some m => exact heisenbergStructOfMatrix_mem_noncommHeisenbergVariety m.toMatrix

private lemma inRightHalfPlane_sub_neg_one {lam : ℂ} (hlam : inClosedUnitHalfDisk lam)
    (hne : lam ≠ -1) : inRightHalfPlane (lam - (-1)) := by
  have hnorm : ‖lam‖ ≤ 1 := norm_le_one_of_inClosedUnitHalfDisk hlam
  have hre_ge : -1 ≤ lam.re := (abs_le.mp ((Complex.abs_re_le_norm lam).trans hnorm)).1
  have hlt : 0 < (lam - (-1)).re := by
    by_contra hle
    have hre : lam.re = -1 := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at hle; linarith
    have him : lam.im = 0 := by
      have hsq := Complex.sq_norm_sub_sq_re lam
      have hnorm_sq : ‖lam‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg lam]
      rw [hre] at hsq; nlinarith [sq_nonneg lam.im]
    exact hne (Complex.ext (by simpa using hre) (by simpa using him))
  exact Or.inl hlt

private lemma inRightHalfPlane_sub_self (z : ℂ) : inRightHalfPlane (z - z) := by
  rw [sub_self]; exact inRightHalfPlane_zero

private lemma one_ne_neg_one_c : (1 : ℂ) ≠ -1 := by norm_num

/-- Directed edges of the Figure 1 primary degeneration digraph (`main.tex:557-631`) on canonical
models `Option Heisenberg5Model`. -/
inductive PrimaryDegEdge : Option Heisenberg5Model → Option Heisenberg5Model → Prop
  | h01_zero : PrimaryDegEdge (.some .h01) none
  | h02_h01 : PrimaryDegEdge (.some .h02) (.some .h01)
  | h02_h03_neg_one : PrimaryDegEdge (.some .h02) (.some (.h03 (-1)))
  | h03_h01 {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ -1 → PrimaryDegEdge (.some (.h03 lam)) (.some .h01)
  | h03_neg_one_zero : PrimaryDegEdge (.some (.h03 (-1))) none
  | h04_h05_neg_one : PrimaryDegEdge (.some .h04) (.some (.h05 (-1)))
  | h04_h06 : PrimaryDegEdge (.some .h04) (.some .h06)
  | h05_h06 {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ 1 → lam ≠ -1 →
        PrimaryDegEdge (.some (.h05 lam)) (.some .h06)
  | h05_one_h03_one : PrimaryDegEdge (.some (.h05 1)) (.some (.h03 1))
  | h05_neg_one_h02 : PrimaryDegEdge (.some (.h05 (-1))) (.some .h02)
  | h06_h02 : PrimaryDegEdge (.some .h06) (.some .h02)
  | h06_h03 {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ -1 → PrimaryDegEdge (.some .h06) (.some (.h03 lam))
  | h07_h06 : PrimaryDegEdge (.some .h07) (.some .h06)
  | h07_h05_one : PrimaryDegEdge (.some .h07) (.some (.h05 1))
  | h08_h12 : PrimaryDegEdge (.some .h08) (.some .h12)
  | h08_h10 : PrimaryDegEdge (.some .h08) (.some .h10)
  | h09_one_h07 : PrimaryDegEdge (.some (.h09 1)) (.some .h07)
  | h09_one_h13_one_one : PrimaryDegEdge (.some (.h09 1)) (.some (.h13 1 1))
  | h09_h10 {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ -1 → lam ≠ 0 → lam ≠ 1 →
        PrimaryDegEdge (.some (.h09 lam)) (.some .h10)
  | h09_h13_diag {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ -1 → lam ≠ 0 → lam ≠ 1 →
        PrimaryDegEdge (.some (.h09 lam)) (.some (.h13 lam lam))
  | h10_h04 : PrimaryDegEdge (.some .h10) (.some .h04)
  | h10_h05 {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ 1 → lam ≠ -1 →
        PrimaryDegEdge (.some .h10) (.some (.h05 lam))
  | h10_h07 : PrimaryDegEdge (.some .h10) (.some .h07)
  | h11_h10 : PrimaryDegEdge (.some .h11) (.some .h10)
  | h11_h09_one : PrimaryDegEdge (.some .h11) (.some (.h09 1))
  | h12_h04 : PrimaryDegEdge (.some .h12) (.some .h04)
  | h12_h14_neg_one : PrimaryDegEdge (.some .h12) (.some (.h14 (-1)))
  | h13_one_one_h05_one : PrimaryDegEdge (.some (.h13 1 1)) (.some (.h05 1))
  | h13_neg_one_right_h04 {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ -1 →
        PrimaryDegEdge (.some (.h13 lam (-1))) (.some .h04)
  | h13_generic_h10 {lam mu : ℂ} :
      inClosedUnitHalfDisk lam → inClosedUnitHalfDisk mu → inRightHalfPlane (lam - mu) →
        lam ≠ -1 → mu ≠ -1 → mu ≠ lam →
        PrimaryDegEdge (.some (.h13 lam mu)) (.some .h10)
  | h13_diag_h05 {tau : ℂ} :
      inClosedUnitHalfDisk tau → tau ≠ -1 → tau ≠ 1 →
        PrimaryDegEdge (.some (.h13 tau tau)) (.some (.h05 tau))
  | h13_neg_one_neg_one_h03_neg_one :
      PrimaryDegEdge (.some (.h13 (-1) (-1))) (.some (.h03 (-1)))
  | h14_h10 {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ -1 → PrimaryDegEdge (.some (.h14 lam)) (.some .h10)
  | h14_h13_neg_one_right {lam : ℂ} :
      inClosedUnitHalfDisk lam → lam ≠ -1 →
        PrimaryDegEdge (.some (.h14 lam)) (.some (.h13 lam (-1)))
  | h14_neg_one_h05_neg_one : PrimaryDegEdge (.some (.h14 (-1))) (.some (.h05 (-1)))
  | h14_neg_one_h13_neg_one_neg_one :
      PrimaryDegEdge (.some (.h14 (-1))) (.some (.h13 (-1) (-1)))
  | h15_h10 : PrimaryDegEdge (.some .h15) (.some .h10)
  | h15_h13_zero_zero : PrimaryDegEdge (.some .h15) (.some (.h13 0 0))

/-- Every edge of `PrimaryDegEdge` connects two canonical models. -/
theorem PrimaryDegEdge.isCanonical_endpoints {u v : Option Heisenberg5Model}
    (h : PrimaryDegEdge u v) : modelIsCanonical u ∧ modelIsCanonical v := by
  cases h with
  | h01_zero | h02_h01 | h04_h06 | h06_h02 | h07_h06 | h08_h12 | h08_h10 | h10_h04 | h10_h07
    | h11_h10 | h12_h04 | h15_h10 => exact ⟨trivial, trivial⟩
  | h03_neg_one_zero | h05_neg_one_h02 => exact ⟨inClosedUnitHalfDisk_neg_one, trivial⟩
  | h02_h03_neg_one | h04_h05_neg_one | h12_h14_neg_one =>
    exact ⟨trivial, inClosedUnitHalfDisk_neg_one⟩
  | h14_neg_one_h05_neg_one => exact ⟨inClosedUnitHalfDisk_neg_one, inClosedUnitHalfDisk_neg_one⟩
  | h05_one_h03_one => exact ⟨inClosedUnitHalfDisk_one, inClosedUnitHalfDisk_one⟩
  | h07_h05_one => exact ⟨trivial, inClosedUnitHalfDisk_one⟩
  | h13_one_one_h05_one =>
    exact ⟨⟨inClosedUnitHalfDisk_one, inClosedUnitHalfDisk_one, inRightHalfPlane_sub_self 1⟩,
      inClosedUnitHalfDisk_one⟩
  | h09_one_h07 => exact ⟨⟨inClosedUnitHalfDisk_one, one_ne_neg_one_c, one_ne_zero⟩, trivial⟩
  | h11_h09_one => exact ⟨trivial, ⟨inClosedUnitHalfDisk_one, one_ne_neg_one_c, one_ne_zero⟩⟩
  | h09_one_h13_one_one =>
    exact ⟨⟨inClosedUnitHalfDisk_one, one_ne_neg_one_c, one_ne_zero⟩,
      ⟨inClosedUnitHalfDisk_one, inClosedUnitHalfDisk_one, inRightHalfPlane_sub_self 1⟩⟩
  | h13_neg_one_neg_one_h03_neg_one =>
    exact ⟨⟨inClosedUnitHalfDisk_neg_one, inClosedUnitHalfDisk_neg_one,
      inRightHalfPlane_sub_self (-1)⟩, inClosedUnitHalfDisk_neg_one⟩
  | h14_neg_one_h13_neg_one_neg_one =>
    exact ⟨inClosedUnitHalfDisk_neg_one,
      ⟨inClosedUnitHalfDisk_neg_one, inClosedUnitHalfDisk_neg_one,
        inRightHalfPlane_sub_self (-1)⟩⟩
  | h15_h13_zero_zero =>
    exact ⟨trivial,
      ⟨inClosedUnitHalfDisk_zero, inClosedUnitHalfDisk_zero, inRightHalfPlane_sub_self 0⟩⟩
  | h03_h01 h1 _ | h05_h06 h1 _ _ | h14_h10 h1 _ => exact ⟨h1, trivial⟩
  | h06_h03 h1 _ | h10_h05 h1 _ _ => exact ⟨trivial, h1⟩
  | h09_h10 h1 h2 h3 _ => exact ⟨⟨h1, h2, h3⟩, trivial⟩
  | h09_h13_diag h1 h2 h3 _ =>
    exact ⟨⟨h1, h2, h3⟩, ⟨h1, h1, inRightHalfPlane_sub_self _⟩⟩
  | h13_neg_one_right_h04 h1 h2 =>
    exact ⟨⟨h1, inClosedUnitHalfDisk_neg_one, inRightHalfPlane_sub_neg_one h1 h2⟩, trivial⟩
  | h14_h13_neg_one_right h1 h2 =>
    exact ⟨h1, ⟨h1, inClosedUnitHalfDisk_neg_one, inRightHalfPlane_sub_neg_one h1 h2⟩⟩
  | h13_generic_h10 h1 h2 h3 _ _ _ => exact ⟨⟨h1, h2, h3⟩, trivial⟩
  | h13_diag_h05 h1 _ _ => exact ⟨⟨h1, h1, inRightHalfPlane_sub_self _⟩, h1⟩

/-- Reachability in the Figure 1 primary degeneration digraph. -/
abbrev GraphReachable (u v : Option Heisenberg5Model) : Prop :=
  Relation.ReflTransGen PrimaryDegEdge u v

/-- Soundness of every primary edge with respect to `AlgebraVariety.DegeneratesTo`. -/
theorem degeneratesTo_of_primaryDegEdge {u v : Option Heisenberg5Model} (h : PrimaryDegEdge u v) :
    DegeneratesTo (modelStruct u) (modelStruct v) := by
  cases h with
  | h01_zero => exact degeneratesTo_zero_model .h01
  | h02_h01 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h02_h01
  | h02_h03_neg_one => exact degeneratesTo_heisenberg_of_congDeg congDeg_h02_h03_neg_one
  | h03_h01 _ h1 => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h03_h01 h1)
  | h03_neg_one_zero => exact degeneratesTo_zero_model (.h03 (-1))
  | h04_h05_neg_one => exact degeneratesTo_heisenberg_of_congDeg congDeg_h04_h05_neg_one
  | h04_h06 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h04_h06
  | h05_h06 _ h1 h2 => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h05_h06 h1 h2)
  | h05_one_h03_one => exact degeneratesTo_heisenberg_of_congDeg congDeg_h05_one_h03_one
  | h05_neg_one_h02 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h05_neg_one_h02
  | h06_h02 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h06_h02
  | h06_h03 _ _ => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h06_h03 _)
  | h07_h06 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h07_h06
  | h07_h05_one => exact degeneratesTo_heisenberg_of_congDeg congDeg_h07_h05_one
  | h08_h12 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h08_h12
  | h08_h10 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h08_h10
  | h09_one_h07 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h09_one_h07
  | h09_one_h13_one_one => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h09_h13_diag 1)
  | h09_h10 _ hm1 _ h1 => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h09_h10 h1 hm1)
  | h09_h13_diag _ _ _ _ => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h09_h13_diag _)
  | h10_h04 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h10_h04
  | h10_h05 _ _ _ => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h10_h05 _)
  | h10_h07 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h10_h07
  | h11_h10 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h11_h10
  | h11_h09_one => exact degeneratesTo_heisenberg_of_congDeg congDeg_h11_h09_one
  | h12_h04 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h12_h04
  | h12_h14_neg_one => exact degeneratesTo_heisenberg_of_congDeg congDeg_h12_h14_neg_one
  | h13_one_one_h05_one =>
    exact degeneratesTo_heisenberg_of_congDeg (congDeg_h13_diag_h05 one_ne_neg_one_c)
  | h13_neg_one_right_h04 _ h1 =>
    exact degeneratesTo_heisenberg_of_congDeg (congDeg_h13_neg_one_right_h04 h1)
  | h13_generic_h10 h1 h2 h3 hl hm hne =>
    exact degeneratesTo_heisenberg_of_congDeg
      (congDeg_h13_h10_of_canonical ((Heisenberg5Model.isCanonical_h13 _ _).mpr ⟨h1, h2, h3⟩)
        hl hm hne)
  | h13_diag_h05 _ h1 _ => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h13_diag_h05 h1)
  | h13_neg_one_neg_one_h03_neg_one =>
    exact degeneratesTo_heisenberg_of_congDeg congDeg_h13_neg_one_neg_one_h03_neg_one
  | h14_h10 _ h1 => exact degeneratesTo_heisenberg_of_congDeg (congDeg_h14_h10 h1)
  | h14_h13_neg_one_right _ _ =>
    exact degeneratesTo_heisenberg_of_congDeg (congDeg_h14_h13_neg_one_right _)
  | h14_neg_one_h05_neg_one =>
    exact degeneratesTo_heisenberg_of_congDeg congDeg_h14_neg_one_h05_neg_one
  | h14_neg_one_h13_neg_one_neg_one =>
    exact degeneratesTo_heisenberg_of_congDeg (congDeg_h14_h13_neg_one_right (-1))
  | h15_h10 => exact degeneratesTo_heisenberg_of_congDeg congDeg_h15_h10
  | h15_h13_zero_zero => exact degeneratesTo_heisenberg_of_congDeg congDeg_h15_h13_zero_zero

/-- Soundness of graph reachability: `GraphReachable u v` implies `DegeneratesTo (modelStruct u)
(modelStruct v)`. -/
theorem degeneratesTo_of_graphReachable {u v : Option Heisenberg5Model} (h : GraphReachable u v) :
    DegeneratesTo (modelStruct u) (modelStruct v) := by
  induction h with
  | refl => exact DegeneratesTo.refl _
  | tail _ e ih => exact ih.trans (degeneratesTo_of_primaryDegEdge e)

end DegenerationGraphDef

/-! ### Reachability Hubs and Universal Zero Reachability -/

section ReachabilityHubs

private abbrev r1 {u v : Option Heisenberg5Model} (e : PrimaryDegEdge u v) : GraphReachable u v :=
  Relation.ReflTransGen.single e

/-- Hub reachability $\mathfrak{H}_{02} \to \mathfrak{H}_{01}$. -/
theorem graphReachable_h02_h01 : GraphReachable (.some .h02) (.some .h01) := r1 .h02_h01

/-- Hub reachability $\mathfrak{H}_{06} \to \mathfrak{H}_{01}$. -/
theorem graphReachable_h06_h01 : GraphReachable (.some .h06) (.some .h01) :=
  (r1 .h06_h02).trans graphReachable_h02_h01

/-- Hub reachability $\mathfrak{H}_{06} \to \mathfrak{H}_{03}^\lambda$ for all
$\lambda \in \mathbb{C}_{|\cdot|\le 1}$. -/
theorem graphReachable_h06_h03 {lam : ℂ} (hlam : inClosedUnitHalfDisk lam) :
    GraphReachable (.some .h06) (.some (.h03 lam)) := by
  by_cases h : lam = -1
  · subst h; exact (r1 .h06_h02).trans (r1 .h02_h03_neg_one)
  · exact r1 (.h06_h03 hlam h)

/-- Hub reachability $\mathfrak{H}_{04} \to \mathfrak{H}_{01}$. -/
theorem graphReachable_h04_h01 : GraphReachable (.some .h04) (.some .h01) :=
  (r1 .h04_h06).trans graphReachable_h06_h01

/-- Hub reachability $\mathfrak{H}_{07} \to \mathfrak{H}_{01}$. -/
theorem graphReachable_h07_h01 : GraphReachable (.some .h07) (.some .h01) :=
  (r1 .h07_h06).trans graphReachable_h06_h01

/-- Hub reachability $\mathfrak{H}_{05}^\lambda \to \mathfrak{H}_{01}$ for all
$\lambda \in \mathbb{C}_{|\cdot|\le 1}$. -/
theorem graphReachable_h05_h01 {lam : ℂ} (hlam : inClosedUnitHalfDisk lam) :
    GraphReachable (.some (.h05 lam)) (.some .h01) := by
  by_cases h1 : lam = 1
  · subst h1; exact (r1 .h05_one_h03_one).trans (r1 (.h03_h01 hlam one_ne_neg_one_c))
  · by_cases hm1 : lam = -1
    · subst hm1; exact (r1 .h05_neg_one_h02).trans graphReachable_h02_h01
    · exact (r1 (.h05_h06 hlam h1 hm1)).trans graphReachable_h06_h01

/-- Hub reachability $\mathfrak{H}_{10} \to \mathfrak{H}_{06}$. -/
theorem graphReachable_h10_h06 : GraphReachable (.some .h10) (.some .h06) :=
  (r1 .h10_h04).trans (r1 .h04_h06)

/-- Hub reachability $\mathfrak{H}_{10} \to \mathfrak{H}_{01}$. -/
theorem graphReachable_h10_h01 : GraphReachable (.some .h10) (.some .h01) :=
  graphReachable_h10_h06.trans graphReachable_h06_h01

/-- Hub reachability $\mathfrak{H}_{10} \to \mathfrak{H}_{05}^\lambda$ for all
$\lambda \in \mathbb{C}_{|\cdot|\le 1}$. -/
theorem graphReachable_h10_h05 {lam : ℂ} (hlam : inClosedUnitHalfDisk lam) :
    GraphReachable (.some .h10) (.some (.h05 lam)) := by
  by_cases h1 : lam = 1
  · subst h1; exact (r1 .h10_h07).trans (r1 .h07_h05_one)
  · by_cases hm1 : lam = -1
    · subst hm1; exact (r1 .h10_h04).trans (r1 .h04_h05_neg_one)
    · exact r1 (.h10_h05 hlam h1 hm1)

/-- Hub reachability $\mathfrak{H}_{13}^{1;1} \to \mathfrak{H}_{01}$. -/
theorem graphReachable_h13_one_one_h01 : GraphReachable (.some (.h13 1 1)) (.some .h01) :=
  (r1 .h13_one_one_h05_one).trans
    ((r1 .h05_one_h03_one).trans (r1 (.h03_h01 inClosedUnitHalfDisk_one one_ne_neg_one_c)))

/-- Hub reachability $\mathfrak{H}_{14}^{-1} \to \mathfrak{H}_{02}$. -/
theorem graphReachable_h14_neg_one_h02 : GraphReachable (.some (.h14 (-1))) (.some .h02) :=
  (r1 .h14_neg_one_h05_neg_one).trans (r1 .h05_neg_one_h02)

/-- Hub reachability $\mathfrak{H}_{14}^{-1} \to \mathfrak{H}_{03}^{-1}$. -/
theorem graphReachable_h14_neg_one_h03_neg_one :
    GraphReachable (.some (.h14 (-1))) (.some (.h03 (-1))) :=
  (r1 .h14_neg_one_h13_neg_one_neg_one).trans (r1 .h13_neg_one_neg_one_h03_neg_one)

/-- Every canonical model in `Heisenberg5Model` reaches `none` ($\mathbb{C}^5$) in the Figure 1
degeneration digraph. -/
theorem graphReachable_none_of_isCanonical {m : Heisenberg5Model} (hm : m.IsCanonical) :
    GraphReachable (.some m) none := by
  cases m with
  | h01 => exact r1 .h01_zero
  | h02 => exact graphReachable_h02_h01.trans (r1 .h01_zero)
  | h03 lam =>
    by_cases hm1 : lam = -1
    · subst hm1; exact r1 .h03_neg_one_zero
    · exact (r1 (.h03_h01 hm hm1)).trans (r1 .h01_zero)
  | h04 => exact graphReachable_h04_h01.trans (r1 .h01_zero)
  | h05 lam => exact (graphReachable_h05_h01 hm).trans (r1 .h01_zero)
  | h06 => exact graphReachable_h06_h01.trans (r1 .h01_zero)
  | h07 => exact graphReachable_h07_h01.trans (r1 .h01_zero)
  | h08 => exact (r1 .h08_h10).trans (graphReachable_h10_h01.trans (r1 .h01_zero))
  | h09 lam =>
    rw [Heisenberg5Model.isCanonical_h09] at hm
    by_cases h1 : lam = 1
    · subst h1; exact (r1 .h09_one_h07).trans (graphReachable_h07_h01.trans (r1 .h01_zero))
    · exact (r1 (.h09_h10 hm.1 hm.2.1 hm.2.2 h1)).trans
        (graphReachable_h10_h01.trans (r1 .h01_zero))
  | h10 => exact graphReachable_h10_h01.trans (r1 .h01_zero)
  | h11 => exact (r1 .h11_h10).trans (graphReachable_h10_h01.trans (r1 .h01_zero))
  | h12 => exact (r1 .h12_h04).trans (graphReachable_h04_h01.trans (r1 .h01_zero))
  | h13 lam mu =>
    rw [Heisenberg5Model.isCanonical_h13] at hm
    by_cases hl : lam = -1
    · subst hl
      have hmu : mu = -1 := eq_neg_one_of_neg_one_sub_inRightHalfPlane hm.2.1 hm.2.2
      subst hmu; exact (r1 .h13_neg_one_neg_one_h03_neg_one).trans (r1 .h03_neg_one_zero)
    · by_cases hmu : mu = -1
      · subst hmu
        exact (r1 (.h13_neg_one_right_h04 hm.1 hl)).trans
          (graphReachable_h04_h01.trans (r1 .h01_zero))
      · by_cases heq : mu = lam
        · subst heq
          by_cases h1 : mu = 1
          · subst h1; exact graphReachable_h13_one_one_h01.trans (r1 .h01_zero)
          · exact (r1 (.h13_diag_h05 hm.1 hl h1)).trans
              ((graphReachable_h05_h01 hm.1).trans (r1 .h01_zero))
        · exact (r1 (.h13_generic_h10 hm.1 hm.2.1 hm.2.2 hl hmu heq)).trans
            (graphReachable_h10_h01.trans (r1 .h01_zero))
  | h14 lam =>
    by_cases hm1 : lam = -1
    · subst hm1
      exact (r1 .h14_neg_one_h05_neg_one).trans ((graphReachable_h05_h01 hm).trans (r1 .h01_zero))
    · exact (r1 (.h14_h10 hm hm1)).trans (graphReachable_h10_h01.trans (r1 .h01_zero))
  | h15 => exact (r1 .h15_h10).trans (graphReachable_h10_h01.trans (r1 .h01_zero))

end ReachabilityHubs

end Papers.arxiv_2406_07557
