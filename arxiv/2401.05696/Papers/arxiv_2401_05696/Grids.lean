module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Nat.Dist

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.Ring

/-!
# General Position Sets and Polynomials of Grid Graphs

Formalization of the Cartesian product of two paths (Section 3, `sec:operations`,
`main.tex` lines 306–366) of `arXiv:2401.05696` (*General Position Polynomials* by Vesna Iršič,
Sandi Klavžar, Gregor Rus, and James Tuite) under standard Lean axioms:

1. **Metric & coordinate characterization**: shortest-path distance on
   `pathGraph r □ pathGraph s` (`dist_pathGraph_boxProd`) and equivalence of
   `IsGeneralPositionSet` with avoiding closed coordinate bounding boxes
   (`isGeneralPositionSet_pathGraph_boxProd_iff`).
2. **General position number (Eq. (2))**: `gp(P_2 □ P_2) = 2`, `gp(P_2 □ P_s) = 3` (`s ≥ 3`), and
   `gp(P_r □ P_s) = 4` (`r, s ≥ 3`), with `r ↔ s` symmetry via `SimpleGraph.boxProdComm`.
3. **Thin grids (Corollary 3.4)**: `generalPositionPoly_pathGraph_boxProd_two_two` and
   `generalPositionPoly_pathGraph_boxProd_two_ge_three`.
4. **Cubic and quartic coefficients, Eq. (3) disproof, and Theorem 3.5**: exact binomial formulas
   for `coeff 3` and `coeff 4`, closed-form rational expressions via division by `18` and `144`,
   explicit disproofs of the paper's Eq. (3) and Theorem 3.5 leading coefficient at `(4, 3)`
   (`4 ≠ 6`) and `(4, 4)` (`28 ≠ 36`), and the repaired Theorem 3.5 for `r, s ≥ 3`.

## Main declarations

- Metric & symmetry: `dist_pathGraph_boxProd`, `dist_add_dist_eq_dist_pathGraph_boxProd_iff`,
  `isGeneralPositionSet_pathGraph_boxProd_iff`, `isGeneralPositionSet_pathGraph_boxProd_triple`,
  `generalPositionNum_pathGraph_boxProd_comm`, `generalPositionPoly_pathGraph_boxProd_comm`
- Eq. (2) (`gp`): `generalPositionNum_pathGraph_boxProd_two_two`,
  `generalPositionNum_pathGraph_boxProd_two_ge_three`,
  `generalPositionNum_pathGraph_boxProd_ge_three_two`,
  `generalPositionNum_pathGraph_boxProd_ge_three`
- Coefficients & Cor. 3.4: `generalPositionPoly_pathGraph_boxProd_coeff_three`,
  `generalPositionPoly_pathGraph_boxProd_coeff_four`, `two_mul_choose_three_eq_div`,
  `generalPositionPoly_pathGraph_boxProd_two_two`,
  `generalPositionPoly_pathGraph_boxProd_two_ge_three`,
  `generalPositionPoly_pathGraph_boxProd_ge_three_two`
- Closed forms & Eq. (3)/Thm. 3.5 erratum:
  `eighteen_mul_generalPositionPoly_pathGraph_boxProd_coeff_three`,
  `generalPositionPoly_pathGraph_boxProd_coeff_three_eq_div`, `mul_144_repaired_coeff_four_nat`,
  `generalPositionPoly_pathGraph_boxProd_coeff_four_eq_div`,
  `generalPositionPoly_pathGraph_boxProd_four_three_coeff_four`,
  `grid_paper_leading_coeff_four_three_ne`,
  `generalPositionPoly_pathGraph_boxProd_four_four_coeff_four`,
  `grid_paper_leading_coeff_four_four_ne`, `not_thm_grids_large_four_three`,
  `not_thm_grids_large_four_four`
- Repaired Thm. 3.5: `generalPositionPoly_pathGraph_boxProd_ge_three_choose`,
  `generalPositionPoly_pathGraph_boxProd_ge_three`

## Source correspondence

- `main.tex` (Section 3, lines 306–366):
  - Eq. (2) (`eq:grids`, lines 310–316): `generalPositionNum_pathGraph_boxProd_two_two`,
    `generalPositionNum_pathGraph_boxProd_two_ge_three`,
    `generalPositionNum_pathGraph_boxProd_ge_three`.
  - Eq. (3) (`eq:grids-number-of`, lines 318–329): disproved at `(4, 3)` and `(4, 4)`
    (`grid_paper_leading_coeff_four_three_ne`, `grid_paper_leading_coeff_four_four_ne`), and
    repaired via `generalPositionPoly_pathGraph_boxProd_coeff_four` and
    `mul_144_repaired_coeff_four_nat`.
  - Corollary 3.4 (`thm:grids-small`, lines 332–338):
    `generalPositionPoly_pathGraph_boxProd_two_two`,
    `generalPositionPoly_pathGraph_boxProd_two_ge_three`.
  - Theorem 3.5 (`thm:grids-large`, lines 342–365): disproved at `(4, 3)` and `(4, 4)`
    (`not_thm_grids_large_four_three`, `not_thm_grids_large_four_four`), and repaired via
    `generalPositionPoly_pathGraph_boxProd_ge_three`.

## Formalization Notes

- In Eq. (3) (`eq:grids-number-of`, line 326) and Theorem 3.5 (`thm:grids-large`, line 346), the
  final linear factor `(r * (s - 3) - s + 7)` in the leading `x^4` coefficient is false; the
  true factor is `(r - 1) * (s - 1)`. At `(r, s) = (4, 3)` the paper gives `4` instead of `6`, and
  at `(r, s) = (4, 4)` it gives `28` instead of `36`.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

section GridMetric

/-- Shortest-path distance on the grid graph `pathGraph r □ pathGraph s` equals the Manhattan
(`ℓ₁`) distance on coordinates. -/
theorem dist_pathGraph_boxProd {r s : ℕ} (u v : Fin r × Fin s) :
    (pathGraph r □ pathGraph s).dist u v = Nat.dist u.1.1 v.1.1 + Nat.dist u.2.1 v.2.1 := by
  have hr : (pathGraph r).Reachable u.1 v.1 := preconnected_pathGraph r u.1 v.1
  have hs : (pathGraph s).Reachable u.2 v.2 := preconnected_pathGraph s u.2 v.2
  have huv : (pathGraph r □ pathGraph s).Reachable u v := reachable_boxProd.mpr ⟨hr, hs⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [huv.coe_dist_eq_edist, edist_boxProd, ← hr.coe_dist_eq_edist, ← hs.coe_dist_eq_edist,
    dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist, Nat.cast_add]

private lemma natDist_add_natDist_ge (a b c : ℕ) :
    Nat.dist a b ≤ Nat.dist a c + Nat.dist c b := by
  simp only [Nat.dist]
  omega

private lemma natDist_add_natDist_eq_iff (a b c : ℕ) :
    Nat.dist a c + Nat.dist c b = Nat.dist a b ↔ min a b ≤ c ∧ c ≤ max a b := by
  simp only [Nat.dist, Nat.min_def, Nat.max_def]
  split_ifs <;> omega

/-- Three vertices `u, v, w` in `pathGraph r □ pathGraph s` satisfy
`dist u w + dist w v = dist u v` if and only if `w` lies in the closed coordinate bounding box
determined by `u` and `v`. -/
theorem dist_add_dist_eq_dist_pathGraph_boxProd_iff {r s : ℕ} (u v w : Fin r × Fin s) :
    (pathGraph r □ pathGraph s).dist u w + (pathGraph r □ pathGraph s).dist w v =
        (pathGraph r □ pathGraph s).dist u v ↔
      min u.1.1 v.1.1 ≤ w.1.1 ∧ w.1.1 ≤ max u.1.1 v.1.1 ∧
        min u.2.1 v.2.1 ≤ w.2.1 ∧ w.2.1 ≤ max u.2.1 v.2.1 := by
  rw [dist_pathGraph_boxProd, dist_pathGraph_boxProd, dist_pathGraph_boxProd]
  have h1 := natDist_add_natDist_eq_iff u.1.1 v.1.1 w.1.1
  have h2 := natDist_add_natDist_eq_iff u.2.1 v.2.1 w.2.1
  have hge1 := natDist_add_natDist_ge u.1.1 v.1.1 w.1.1
  have hge2 := natDist_add_natDist_ge u.2.1 v.2.1 w.2.1
  refine ⟨fun hd ↦ ⟨(h1.mp (by omega)).1, (h1.mp (by omega)).2,
    (h2.mp (by omega)).1, (h2.mp (by omega)).2⟩, fun ⟨hx1, hx2, hy1, hy2⟩ ↦ ?_⟩
  have hx := h1.mpr ⟨hx1, hx2⟩; have hy := h2.mpr ⟨hy1, hy2⟩; omega

/-- Coordinate bounding-box characterization of general position sets in
`pathGraph r □ pathGraph s`. -/
theorem isGeneralPositionSet_pathGraph_boxProd_iff {r s : ℕ} {S : Set (Fin r × Fin s)} :
    IsGeneralPositionSet (pathGraph r □ pathGraph s) S ↔
      ∀ ⦃u v w : Fin r × Fin s⦄, u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w →
        ¬ (min u.1.1 v.1.1 ≤ w.1.1 ∧ w.1.1 ≤ max u.1.1 v.1.1 ∧
          min u.2.1 v.2.1 ≤ w.2.1 ∧ w.2.1 ≤ max u.2.1 v.2.1) := by
  rw [isGeneralPositionSet_iff_dist]
  constructor
  · intro h u v w hu hv hw huv huw hvw hbox
    have hreach : (pathGraph r □ pathGraph s).Reachable u v :=
      (preconnected_pathGraph r).boxProd (preconnected_pathGraph s) u v
    exact h hu hv hw huv huw hvw
      ⟨hreach, (dist_add_dist_eq_dist_pathGraph_boxProd_iff u v w).mpr hbox⟩
  · intro h u v w hu hv hw huv huw hvw ⟨_, hd⟩
    exact h hu hv hw huv huw hvw ((dist_add_dist_eq_dist_pathGraph_boxProd_iff u v w).mp hd)

private lemma not_inBox_symm {r s : ℕ} {u v w : Fin r × Fin s}
    (h : ¬ (min u.1.1 v.1.1 ≤ w.1.1 ∧ w.1.1 ≤ max u.1.1 v.1.1 ∧
      min u.2.1 v.2.1 ≤ w.2.1 ∧ w.2.1 ≤ max u.2.1 v.2.1)) :
    ¬ (min v.1.1 u.1.1 ≤ w.1.1 ∧ w.1.1 ≤ max v.1.1 u.1.1 ∧
      min v.2.1 u.2.1 ≤ w.2.1 ∧ w.2.1 ≤ max v.2.1 u.2.1) := by
  simpa only [min_comm, max_comm] using h

/-- Three pairwise distinct vertices `{u, v, w}` in `pathGraph r □ pathGraph s` form a general
position set if and only if none of them lies in the closed coordinate bounding box of the other
two. -/
theorem isGeneralPositionSet_pathGraph_boxProd_triple {r s : ℕ} {u v w : Fin r × Fin s}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    IsGeneralPositionSet (pathGraph r □ pathGraph s) ({u, v, w} : Set (Fin r × Fin s)) ↔
      ¬ (min u.1.1 v.1.1 ≤ w.1.1 ∧ w.1.1 ≤ max u.1.1 v.1.1 ∧
          min u.2.1 v.2.1 ≤ w.2.1 ∧ w.2.1 ≤ max u.2.1 v.2.1) ∧
        ¬ (min u.1.1 w.1.1 ≤ v.1.1 ∧ v.1.1 ≤ max u.1.1 w.1.1 ∧
          min u.2.1 w.2.1 ≤ v.2.1 ∧ v.2.1 ≤ max u.2.1 w.2.1) ∧
        ¬ (min v.1.1 w.1.1 ≤ u.1.1 ∧ u.1.1 ≤ max v.1.1 w.1.1 ∧
          min v.2.1 w.2.1 ≤ u.2.1 ∧ u.2.1 ≤ max v.2.1 w.2.1) := by
  rw [isGeneralPositionSet_pathGraph_boxProd_iff]
  constructor
  · intro h
    refine ⟨@h u v w (by simp) (by simp) (by simp) huv huw hvw,
      @h u w v (by simp) (by simp) (by simp) huw huv hvw.symm,
      @h v w u (by simp) (by simp) (by simp) hvw huv.symm huw.symm⟩
  · rintro ⟨hw, hv, hu⟩ a b c ha hb hc hab hac hbc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first
      | exact (hab rfl).elim
      | exact (hac rfl).elim
      | exact (hbc rfl).elim
      | exact hw
      | exact not_inBox_symm hw
      | exact hv
      | exact not_inBox_symm hv
      | exact hu
      | exact not_inBox_symm hu

/-- Symmetry of the general position number of grid graphs under swapping dimensions. -/
theorem generalPositionNum_pathGraph_boxProd_comm (r s : ℕ) :
    generalPositionNum (pathGraph r □ pathGraph s) =
      generalPositionNum (pathGraph s □ pathGraph r) :=
  Iso.generalPositionNum_eq (SimpleGraph.boxProdComm (pathGraph r) (pathGraph s))

/-- Symmetry of the general position polynomial of grid graphs under swapping dimensions. -/
theorem generalPositionPoly_pathGraph_boxProd_comm (r s : ℕ) :
    generalPositionPoly (pathGraph r □ pathGraph s) =
      generalPositionPoly (pathGraph s □ pathGraph r) :=
  Iso.generalPositionPoly_eq (SimpleGraph.boxProdComm (pathGraph r) (pathGraph s))

end GridMetric

section GridGeneralPositionNum

private lemma exists_min_erase {α : Type*} [LinearOrder α] {S : Finset α} {k : ℕ}
    (hS : k + 1 ≤ S.card) :
    ∃ a ∈ S, ∃ S' : Finset α, k ≤ S'.card ∧ (∀ b ∈ S', b ∈ S ∧ a < b) := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h1
  refine ⟨a, Finset.min'_mem S h1, S.erase a,
    by rw [Finset.card_erase_of_mem (Finset.min'_mem S h1)]; omega, fun b hb ↦
    ⟨Finset.mem_of_mem_erase hb,
      lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb).symm⟩⟩

private lemma exists_lt_lt_of_three_le_card {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : 3 ≤ S.card) : ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c := by
  obtain ⟨a, ha, S₁, hS₁, h1⟩ := exists_min_erase hS
  obtain ⟨b, hb₁, S₂, hS₂, h2⟩ := exists_min_erase hS₁
  obtain ⟨c, hc₂⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  exact ⟨a, b, c, ha, (h1 b hb₁).1, (h1 c (h2 c hc₂).1).1, (h1 b hb₁).2, (h2 c hc₂).2⟩

private lemma exists_lt_lt_lt_of_four_le_card {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : 4 ≤ S.card) :
    ∃ a b c d, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a < b ∧ b < c ∧ c < d := by
  obtain ⟨a, ha, S₁, hS₁, h1⟩ := exists_min_erase hS
  obtain ⟨b, c, d, hb, hc, hd, hbc, hcd⟩ := exists_lt_lt_of_three_le_card hS₁
  exact ⟨a, b, c, d, ha, (h1 b hb).1, (h1 c hc).1, (h1 d hd).1, (h1 b hb).2, hbc, hcd⟩

private lemma exists_five_lt_of_five_le_card {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : 5 ≤ S.card) :
    ∃ a b c d e, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ e ∈ S ∧ a < b ∧ b < c ∧ c < d ∧ d < e := by
  obtain ⟨a, ha, S₁, hS₁, h1⟩ := exists_min_erase hS
  obtain ⟨b, c, d, e, hb, hc, hd, he, hbc, hcd, hde⟩ := exists_lt_lt_lt_of_four_le_card hS₁
  exact ⟨a, b, c, d, e, ha, (h1 b hb).1, (h1 c hc).1, (h1 d hd).1, (h1 e he).1,
    (h1 b hb).2, hbc, hcd, hde⟩

private lemma exists_mem_of_fst_mem {r s : ℕ} {S : Finset (Fin r × Fin s)} {T : Finset (Fin r)}
    (hX : S.image Prod.fst = T) {x : Fin r} (hx : x ∈ T) : ∃ v ∈ S, v.1 = x :=
  Finset.mem_image.mp (hX ▸ hx)

private lemma not_three_fst_eq {r s : ℕ} {S : Set (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) S)
    {u v w : Fin r × Fin s} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : u.1 = v.1) (h2 : v.1 = w.1) : False := by
  rw [isGeneralPositionSet_pathGraph_boxProd_iff] at hS
  have h1' : u.1.1 = v.1.1 := congrArg Fin.val h1
  have h2' : v.1.1 = w.1.1 := congrArg Fin.val h2
  have hy12 : u.2.1 ≠ v.2.1 := fun h ↦ huv (Prod.ext h1 (Fin.ext h))
  have hy13 : u.2.1 ≠ w.2.1 := fun h ↦ huw (Prod.ext (h1.trans h2) (Fin.ext h))
  have hy23 : v.2.1 ≠ w.2.1 := fun h ↦ hvw (Prod.ext h2 (Fin.ext h))
  rcases lt_or_gt_of_ne hy12 with h12 | h12 <;> rcases lt_or_gt_of_ne hy13 with h13 | h13 <;>
    rcases lt_or_gt_of_ne hy23 with h23 | h23 <;> first
  | exact hS hu hw hv huw huv hvw.symm (by omega)
  | exact hS hu hv hw huv huw hvw (by omega)
  | exact hS hw hv hu hvw.symm huw.symm huv.symm (by omega)

private lemma snd_lt_of_fst_eq {r s : ℕ} {S : Set (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) S)
    {u v w : Fin r × Fin s} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (huv : u.2.1 < v.2.1) (h1 : u.1 = v.1) (huw : u ≠ w) (hvw : v ≠ w) :
    w.1 ≠ u.1 ∧ u.2.1 < w.2.1 ∧ w.2.1 < v.2.1 := by
  have huv_ne : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ huv
  have hw1 : w.1 ≠ u.1 := fun h ↦
    not_three_fst_eq hS hu hv hw huv_ne huw hvw h1 (h1.symm.trans h.symm)
  rw [isGeneralPositionSet_pathGraph_boxProd_iff] at hS
  have h1' : u.1.1 = v.1.1 := congrArg Fin.val h1
  refine ⟨hw1, ?_, ?_⟩
  · by_contra hle; exact hS hv hw hu hvw huv_ne.symm huw.symm (by omega)
  · by_contra hle; exact hS hu hw hv huw huv_ne hvw.symm (by omega)

private lemma not_two_pairs_fst_eq_ordered {r s : ℕ} {S : Set (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) S)
    {u₁ u₂ v₁ v₂ : Fin r × Fin s} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hu_lt : u₁.2.1 < u₂.2.1) (hv_lt : v₁.2.1 < v₂.2.1) (hux : u₁.1 = u₂.1)
    (hvx : v₁.1 = v₂.1) (huvx : u₁.1 ≠ v₁.1) : False := by
  have huv1 : u₁ ≠ v₁ := fun h ↦ huvx (congrArg Prod.fst h)
  have huv2 : u₂ ≠ v₁ := fun h ↦ huvx (hux.trans (congrArg Prod.fst h))
  have hvu2 : v₂ ≠ u₁ := fun h ↦ huvx (hvx.trans (congrArg Prod.fst h)).symm
  have a := (snd_lt_of_fst_eq hS hu₁ hu₂ hv₁ hu_lt hux huv1 huv2).2
  have b := (snd_lt_of_fst_eq hS hv₁ hv₂ hu₁ hv_lt hvx huv1.symm hvu2).2
  omega

private lemma not_two_pairs_fst_eq {r s : ℕ} {S : Set (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) S)
    {u₁ u₂ v₁ v₂ : Fin r × Fin s} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) (hux : u₁.1 = u₂.1) (hvx : v₁.1 = v₂.1)
    (huvx : u₁.1 ≠ v₁.1) : False := by
  have h1 : u₁.2.1 ≠ u₂.2.1 := fun h ↦ hu (Prod.ext hux (Fin.ext h))
  have h2 : v₁.2.1 ≠ v₂.2.1 := fun h ↦ hv (Prod.ext hvx (Fin.ext h))
  rcases lt_or_gt_of_ne h1 with hlt | hgt <;> rcases lt_or_gt_of_ne h2 with hlt' | hgt'
  · exact not_two_pairs_fst_eq_ordered hS hu₁ hu₂ hv₁ hv₂ hlt hlt' hux hvx huvx
  · exact not_two_pairs_fst_eq_ordered hS hu₁ hu₂ hv₂ hv₁ hlt hgt' hux hvx.symm (hvx ▸ huvx)
  · exact not_two_pairs_fst_eq_ordered hS hu₂ hu₁ hv₁ hv₂ hgt hlt' hux.symm hvx (hux ▸ huvx)
  · exact not_two_pairs_fst_eq_ordered hS hu₂ hu₁ hv₂ hv₁ hgt hgt' hux.symm hvx.symm
      (by rwa [← hux, ← hvx])

private lemma card_filter_fst_le_two {r s : ℕ} {S : Finset (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s)))
    (x : Fin r) : (S.filter (·.1 = x)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (·.1 = x)).card)
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem hu]; omega : 1 < ((S.filter (·.1 = x)).erase u).card)
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)
  have hw' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)
  exact not_three_fst_eq hS hu'.1 hv'.1 hw'.1
    (Finset.ne_of_mem_erase hv).symm (Finset.ne_of_mem_erase hw).symm hvw
    (hu'.2.trans hv'.2.symm) (hv'.2.trans hw'.2.symm)

private lemma exists_pair_of_card_filter_fst_eq_two {r s : ℕ} {S : Finset (Fin r × Fin s)}
    {x : Fin r} (hx : (S.filter (·.1 = x)).card = 2) :
    ∃ u₁ u₂, u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ ≠ u₂ ∧ u₁.1 = x ∧ u₂.1 = x ∧ u₁.2.1 < u₂.2.1 := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (S.filter (·.1 = x)).card)
  have h1 := Finset.mem_filter.mp hu₁
  have h2 := Finset.mem_filter.mp hu₂
  have hne : u₁.2.1 ≠ u₂.2.1 := fun h ↦ hu12 (Prod.ext (h1.2.trans h2.2.symm) (Fin.ext h))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨u₁, u₂, h1.1, h2.1, hu12, h1.2, h2.2, h⟩
  · exact ⟨u₂, u₁, h2.1, h1.1, hu12.symm, h2.2, h1.2, h⟩

private lemma gp_four_distinct_fst_pattern {r s : ℕ} {S : Set (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) S)
    {v₀ v₁ v₂ v₃ : Fin r × Fin s} (h0 : v₀ ∈ S) (h1 : v₁ ∈ S) (h2 : v₂ ∈ S) (h3 : v₃ ∈ S)
    (hx01 : v₀.1.1 < v₁.1.1) (hx12 : v₁.1.1 < v₂.1.1) (hx23 : v₂.1.1 < v₃.1.1) :
    (v₁.2.1 < v₀.2.1 ∧ v₁.2.1 < v₃.2.1 ∧ v₀.2.1 < v₂.2.1 ∧ v₃.2.1 < v₂.2.1) ∨
      (v₂.2.1 < v₀.2.1 ∧ v₂.2.1 < v₃.2.1 ∧ v₀.2.1 < v₁.2.1 ∧ v₃.2.1 < v₁.2.1) := by
  rw [isGeneralPositionSet_pathGraph_boxProd_iff] at hS
  have ne : ∀ {a b : Fin r × Fin s}, a.1.1 < b.1.1 → a ≠ b := fun h he ↦ h.ne (by rw [he])
  have p012 := hS h0 h2 h1 (ne (hx01.trans hx12)) (ne hx01) (ne hx12).symm
  have p123 := hS h1 h3 h2 (ne (hx12.trans hx23)) (ne hx12) (ne hx23).symm
  have p013 := hS h0 h3 h1 (ne (hx01.trans (hx12.trans hx23))) (ne hx01)
    (ne (hx12.trans hx23)).symm
  have p023 := hS h0 h3 h2 (ne (hx01.trans (hx12.trans hx23))) (ne (hx01.trans hx12))
    (ne hx23).symm
  omega

private lemma gp_two_same_fst_sandwich {r s : ℕ} {S : Set (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) S)
    {u₁ u₂ w₁ w₂ : Fin r × Fin s} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S)
    (hux : u₁.1 = u₂.1) (huy : u₁.2.1 < u₂.2.1)
    (horder : (w₁.1.1 < w₂.1.1 ∧ w₂.1.1 < u₁.1.1) ∨
      (u₁.1.1 < w₁.1.1 ∧ w₁.1.1 < w₂.1.1)) : False := by
  have ne_u1_w1 : u₁ ≠ w₁ := fun h ↦ by rw [← h] at horder; omega
  have ne_u2_w1 : u₂ ≠ w₁ := fun h ↦ by rw [← h, ← hux] at horder; omega
  have ne_u1_w2 : u₁ ≠ w₂ := fun h ↦ by rw [← h] at horder; omega
  have ne_u2_w2 : u₂ ≠ w₂ := fun h ↦ by rw [← h, ← hux] at horder; omega
  have hw1_y := (snd_lt_of_fst_eq hS hu₁ hu₂ hw₁ huy hux ne_u1_w1 ne_u2_w1).2
  have hw2_y := (snd_lt_of_fst_eq hS hu₁ hu₂ hw₂ huy hux ne_u1_w2 ne_u2_w2).2
  have ne_w1_w2 : w₁ ≠ w₂ := fun h ↦ by rw [h] at horder; omega
  rw [isGeneralPositionSet_pathGraph_boxProd_iff] at hS
  rcases horder with ⟨h12, h2u⟩ | ⟨hu1, h12⟩
  · have := hS hw₁ hu₁ hw₂ ne_u1_w1.symm ne_w1_w2 ne_u1_w2
    have := hS hw₁ hu₂ hw₂ ne_u2_w1.symm ne_w1_w2 ne_u2_w2; omega
  · have := hS hu₁ hw₂ hw₁ ne_u1_w2 ne_u1_w1 ne_w1_w2.symm
    have := hS hu₂ hw₂ hw₁ ne_u2_w2 ne_u2_w1 ne_w1_w2.symm; omega

private lemma gp_two_same_fst_side_le_one {r s : ℕ} {S : Finset (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s)))
    {x₀ : Fin r} (hx₀ : (S.filter (·.1 = x₀)).card = 2)
    {P : Fin r → Prop} [DecidablePred P] (hP_ne : ∀ x, P x → x ≠ x₀)
    (hP_ord : ∀ a b : Fin r, P a → P b → a.1 < b.1 →
      (a.1 < b.1 ∧ b.1 < x₀.1) ∨ (x₀.1 < a.1 ∧ a.1 < b.1)) :
    (S.filter (fun u ↦ P u.1)).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hux1, hux2, huy⟩ := exists_pair_of_card_filter_fst_eq_two hx₀
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp hgt
  have hw₁' := Finset.mem_filter.mp hw₁
  have hw₂' := Finset.mem_filter.mp hw₂
  have hw12x : w₁.1 ≠ w₂.1 := fun heq ↦
    not_two_pairs_fst_eq hS hu₁ hu₂ hw₁'.1 hw₂'.1 hu12 hw12 (hux1.trans hux2.symm) heq
      (by rw [hux1]; exact (hP_ne _ hw₁'.2).symm)
  have hne_val : w₁.1.1 ≠ w₂.1.1 := fun h ↦ hw12x (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with h12 | h21
  · exact gp_two_same_fst_sandwich hS hu₁ hu₂ hw₁'.1 hw₂'.1 (hux1.trans hux2.symm) huy
      (by rw [hux1]; exact hP_ord _ _ hw₁'.2 hw₂'.2 h12)
  · exact gp_two_same_fst_sandwich hS hu₁ hu₂ hw₂'.1 hw₁'.1 (hux1.trans hux2.symm) huy
      (by rw [hux1]; exact hP_ord _ _ hw₂'.2 hw₁'.2 h21)

private lemma card_filter_fst_lt_le_one {r s : ℕ} {S : Finset (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s)))
    {x₀ : Fin r} (hx₀ : (S.filter (·.1 = x₀)).card = 2) :
    (S.filter (fun u ↦ u.1.1 < x₀.1)).card ≤ 1 :=
  gp_two_same_fst_side_le_one hS hx₀ (fun _ h heq ↦ by rw [heq] at h; omega)
    (fun _ _ _ hb hab ↦ Or.inl ⟨hab, hb⟩)

private lemma card_filter_fst_gt_le_one {r s : ℕ} {S : Finset (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s)))
    {x₀ : Fin r} (hx₀ : (S.filter (·.1 = x₀)).card = 2) :
    (S.filter (fun u ↦ x₀.1 < u.1.1)).card ≤ 1 :=
  gp_two_same_fst_side_le_one hS hx₀ (fun _ h heq ↦ by rw [heq] at h; omega)
    (fun _ _ ha _ hab ↦ Or.inr ⟨ha, hab⟩)

private lemma card_le_four_of_isGeneralPositionSet_pathGraph_boxProd {r s : ℕ}
    {S : Finset (Fin r × Fin s)}
    (hS : IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s))) :
    S.card ≤ 4 := by
  by_cases hpair : ∃ x₀ : Fin r, (S.filter (·.1 = x₀)).card = 2
  · obtain ⟨x₀, hx₀⟩ := hpair
    have hlt_card := card_filter_fst_lt_le_one hS hx₀
    have hgt_card := card_filter_fst_gt_le_one hS hx₀
    have hpart : S ⊆ S.filter (·.1 = x₀) ∪
        (S.filter (fun u ↦ u.1.1 < x₀.1) ∪ S.filter (fun u ↦ x₀.1 < u.1.1)) := by
      intro u hu; simp only [Finset.mem_union, Finset.mem_filter]
      rcases lt_trichotomy u.1.1 x₀.1 with h1 | h2 | h3
      · exact Or.inr (Or.inl ⟨hu, h1⟩)
      · exact Or.inl ⟨hu, Fin.ext h2⟩
      · exact Or.inr (Or.inr ⟨hu, h3⟩)
    have hle := (Finset.card_le_card hpart).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  · push Not at hpair
    have hinj : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v := fun u hu v hv heq ↦ by
      by_contra hne
      have h2 : 1 < (S.filter (·.1 = u.1)).card := Finset.one_lt_card.mpr
        ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩, v, Finset.mem_filter.mpr ⟨hv, heq.symm⟩, hne⟩
      have := card_filter_fst_le_two hS u.1; have := hpair u.1; omega
    by_contra hgt; push Not at hgt
    have himg : 5 ≤ (S.image Prod.fst).card := by rw [Finset.card_image_of_injOn hinj]; omega
    obtain ⟨x₀, x₁, x₂, x₃, x₄, hx₀, hx₁, hx₂, hx₃, hx₄, h01, h12, h23, h34⟩ :=
      exists_five_lt_of_five_le_card himg
    obtain ⟨v₀, hv₀, hv₀x⟩ := exists_mem_of_fst_mem rfl hx₀
    obtain ⟨v₁, hv₁, hv₁x⟩ := exists_mem_of_fst_mem rfl hx₁
    obtain ⟨v₂, hv₂, hv₂x⟩ := exists_mem_of_fst_mem rfl hx₂
    obtain ⟨v₃, hv₃, hv₃x⟩ := exists_mem_of_fst_mem rfl hx₃
    obtain ⟨v₄, hv₄, hv₄x⟩ := exists_mem_of_fst_mem rfl hx₄
    rw [← hv₀x, ← hv₁x] at h01; rw [← hv₁x, ← hv₂x] at h12
    rw [← hv₂x, ← hv₃x] at h23; rw [← hv₃x, ← hv₄x] at h34
    have hp1 := gp_four_distinct_fst_pattern hS hv₀ hv₁ hv₂ hv₃ h01 h12 h23
    have hp2 := gp_four_distinct_fst_pattern hS hv₁ hv₂ hv₃ hv₄ h12 h23 h34
    omega

private lemma exists_three_mem_of_two_lt_card {α : Type*} {S : Finset α}
    (h : 2 < S.card) : ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem hu]; omega : 1 < (S.erase u).card)
  exact ⟨u, hu, v, Finset.mem_of_mem_erase hv, w, Finset.mem_of_mem_erase hw,
    (Finset.ne_of_mem_erase hv).symm, (Finset.ne_of_mem_erase hw).symm, hvw⟩

/-- The general position number of `pathGraph 2 □ pathGraph 2` equals `2`. -/
theorem generalPositionNum_pathGraph_boxProd_two_two :
    generalPositionNum (pathGraph 2 □ pathGraph 2) = 2 := by
  refine le_antisymm ?_ (two_le_generalPositionNum _ (by simp))
  obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_generalPositionNum (pathGraph 2 □ pathGraph 2)
  rw [← hcard]
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := exists_three_mem_of_two_lt_card hgt
  rw [isGeneralPositionSet_pathGraph_boxProd_iff] at hS
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
    fin_cases w1 <;> fin_cases w2 <;>
    first
    | exact huv rfl
    | exact huw rfl
    | exact hvw rfl
    | exact hS hu hv hw huv huw hvw (by decide)
    | exact hS hu hw hv huw huv hvw.symm (by decide)
    | exact hS hv hw hu hvw huv.symm huw.symm (by decide)

private lemma fin_two_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp

/-- The general position number of `pathGraph 2 □ pathGraph s` equals `3` for `s ≥ 3`. -/
theorem generalPositionNum_pathGraph_boxProd_two_ge_three {s : ℕ} (hs : 3 ≤ s) :
    generalPositionNum (pathGraph 2 □ pathGraph s) = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_generalPositionNum (pathGraph 2 □ pathGraph s)
    rw [← hcard]; by_contra hgt; push Not at hgt
    have hle0 := card_filter_fst_le_two hS 0
    have hle1 := card_filter_fst_le_two hS 1
    have hpart : S ⊆ S.filter (·.1 = 0) ∪ S.filter (·.1 = 1) := fun u hu ↦ by
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases fin_two_eq u.1 with h | h <;> simp [hu, h]
    have hcard_le := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (S.filter (·.1 = 0)).card)
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (S.filter (·.1 = 1)).card)
    have hu₁' := Finset.mem_filter.mp hu₁; have hu₂' := Finset.mem_filter.mp hu₂
    have hv₁' := Finset.mem_filter.mp hv₁; have hv₂' := Finset.mem_filter.mp hv₂
    exact not_two_pairs_fst_eq hS hu₁'.1 hu₂'.1 hv₁'.1 hv₂'.1 hu12 hv12
      (hu₁'.2.trans hu₂'.2.symm) (hv₁'.2.trans hv₂'.2.symm) (by rw [hu₁'.2, hv₁'.2]; decide)
  · let p₀ : Fin 2 × Fin s := (0, ⟨0, by omega⟩)
    let p₁ : Fin 2 × Fin s := (1, ⟨1, by omega⟩)
    let p₂ : Fin 2 × Fin s := (0, ⟨2, by omega⟩)
    have h01 : p₀ ≠ p₁ := fun h ↦ by have := congrArg (fun p ↦ p.1.1) h; simp [p₀, p₁] at this
    have h02 : p₀ ≠ p₂ := fun h ↦ by have := congrArg (fun p ↦ p.2.1) h; simp [p₀, p₂] at this
    have h12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg (fun p ↦ p.1.1) h; simp [p₁, p₂] at this
    have hgp : IsGeneralPositionSet (pathGraph 2 □ pathGraph s)
        (({p₀, p₁, p₂} : Finset (Fin 2 × Fin s)) : Set (Fin 2 × Fin s)) := by
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        isGeneralPositionSet_pathGraph_boxProd_triple h01 h02 h12]
      refine ⟨by dsimp [p₀, p₁, p₂]; omega, by dsimp [p₀, p₁, p₂]; omega,
        by dsimp [p₀, p₁, p₂]; omega⟩
    have hcard : ({p₀, p₁, p₂} : Finset (Fin 2 × Fin s)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    simpa [hcard] using card_le_generalPositionNum hgp

/-- The general position number of `pathGraph r □ pathGraph 2` equals `3` for `r ≥ 3`. -/
theorem generalPositionNum_pathGraph_boxProd_ge_three_two {r : ℕ} (hr : 3 ≤ r) :
    generalPositionNum (pathGraph r □ pathGraph 2) = 3 := by
  rw [generalPositionNum_pathGraph_boxProd_comm,
    generalPositionNum_pathGraph_boxProd_two_ge_three hr]

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]

private lemma card_quad_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem, card_triple_of_ne hbc hbd hcd]; simp [hab, hac, had]

private lemma isGeneralPositionSet_quad_of_extremes {r s : ℕ} {pL pB pT pR : Fin r × Fin s}
    (hxLB : pL.1.1 < pB.1.1) (hxLT : pL.1.1 < pT.1.1)
    (hxBR : pB.1.1 < pR.1.1) (hxTR : pT.1.1 < pR.1.1)
    (hyBL : pB.2.1 < pL.2.1) (hyBR : pB.2.1 < pR.2.1)
    (hyLT : pL.2.1 < pT.2.1) (hyRT : pR.2.1 < pT.2.1) :
    IsGeneralPositionSet (pathGraph r □ pathGraph s)
      (({pL, pB, pT, pR} : Finset (Fin r × Fin s)) : Set (Fin r × Fin s)) ∧
      ({pL, pB, pT, pR} : Finset (Fin r × Fin s)).card = 4 := by
  have ne1 : ∀ {a b : Fin r × Fin s}, a.1.1 < b.1.1 → a ≠ b := fun h he ↦ h.ne (by rw [he])
  have ne2 : ∀ {a b : Fin r × Fin s}, a.2.1 < b.2.1 → a ≠ b := fun h he ↦ h.ne (by rw [he])
  refine ⟨?_, card_quad_of_ne (ne1 hxLB) (ne1 hxLT) (ne1 (hxLB.trans hxBR))
    (ne2 (hyBL.trans hyLT)) (ne1 hxBR) (ne1 hxTR)⟩
  rw [isGeneralPositionSet_pathGraph_boxProd_iff]
  intro u v w hu hv hw huv huw hvw
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv hw
  rcases hw with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl huw | exact absurd rfl hvw | omega

/-- The general position number of `pathGraph r □ pathGraph s` equals `4` for `r, s ≥ 3`. -/
theorem generalPositionNum_pathGraph_boxProd_ge_three {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    generalPositionNum (pathGraph r □ pathGraph s) = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_generalPositionNum (pathGraph r □ pathGraph s)
    exact hcard ▸ card_le_four_of_isGeneralPositionSet_pathGraph_boxProd hS
  · obtain ⟨hgp, hcard⟩ := isGeneralPositionSet_quad_of_extremes
      (pL := ((⟨0, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s)))
      (pB := ((⟨1, by omega⟩ : Fin r), (⟨0, by omega⟩ : Fin s)))
      (pT := ((⟨1, by omega⟩ : Fin r), (⟨2, by omega⟩ : Fin s)))
      (pR := ((⟨2, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s)))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    simpa [hcard] using card_le_generalPositionNum hgp

end GridGeneralPositionNum

section GridCoordTuples

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases n <;> simp; ring

private lemma unique_min_eq {α : Type*} (k : α → ℕ) {S S' : Finset α} (h : S = S')
    (a a' : α) (ha : a ∈ S) (ha' : a' ∈ S')
    (hmin : ∀ x ∈ S, x ≠ a → k a < k x) (hmin' : ∀ x ∈ S', x ≠ a' → k a' < k x) : a = a' := by
  by_contra hne
  have := hmin a' (h ▸ ha') (Ne.symm hne); have := hmin' a (h.symm ▸ ha) hne; omega

private lemma unique_max_eq {α : Type*} (k : α → ℕ) {S S' : Finset α} (h : S = S')
    (a a' : α) (ha : a ∈ S) (ha' : a' ∈ S')
    (hmax : ∀ x ∈ S, x ≠ a → k x < k a) (hmax' : ∀ x ∈ S', x ≠ a' → k x < k a') : a = a' := by
  by_contra hne
  have := hmax a' (h ▸ ha') (Ne.symm hne); have := hmax' a (h.symm ▸ ha) hne; omega

private lemma forall_mem_quad {α : Type*} [DecidableEq α] {a b c d : α} {P : α → Prop}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ x ∈ ({a, b, c, d} : Finset α), P x := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

private lemma card_filter_fst_pos_of_mem_image {r s : ℕ} {S : Finset (Fin r × Fin s)}
    {x : Fin r} (hx : x ∈ S.image Prod.fst) : 0 < (S.filter (·.1 = x)).card := by
  obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hux⟩⟩

private lemma eq_triple_of_card_three {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.card = 3) : ∃ a b c, a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_lt_lt_of_three_le_card hS.ge
  refine ⟨a, b, c, hab, hbc, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hS, card_triple_of_ne hab.ne (hab.trans hbc).ne hbc.ne]

private lemma eq_quad_of_card_four {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.card = 4) : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ := exists_lt_lt_lt_of_four_le_card hS.ge
  refine ⟨a, b, c, d, hab, hbc, hcd, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [hS, card_quad_of_ne hab.ne (hab.trans hbc).ne (hab.trans (hbc.trans hcd)).ne
      hbc.ne (hbc.trans hcd).ne hcd.ne]

private lemma card_subtype_card_eq_choose (n k : ℕ) :
    Fintype.card {X : Finset (Fin n) // X.card = k} = n.choose k := by
  classical
  rw [Fintype.card_subtype]
  have heq : Finset.univ.filter (fun X : Finset (Fin n) ↦ X.card = k) =
      Finset.univ.powersetCard k := by ext X; simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private abbrev GPSetCard (r s k : ℕ) :=
  {S : Finset (Fin r × Fin s) //
    IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s)) ∧ S.card = k}

private noncomputable def swapGP {r s k : ℕ} (S : GPSetCard r s k) : GPSetCard s r k :=
  ⟨S.1.image Prod.swap,
    by rw [Finset.coe_image]
       exact (Iso.isGeneralPositionSet_image_iff
         (SimpleGraph.boxProdComm (pathGraph r) (pathGraph s)) (S.1 : Set _)).mpr S.2.1,
    by rw [Finset.card_image_of_injective _ Prod.swap_injective, S.2.2]⟩

private lemma swapGP_fst {r s k : ℕ} (S : GPSetCard r s k) :
    (swapGP S).1.image Prod.fst = S.1.image Prod.snd := by
  simp [swapGP, Finset.image_image, Function.comp_def]

private lemma swapGP_snd {r s k : ℕ} (S : GPSetCard r s k) :
    (swapGP S).1.image Prod.snd = S.1.image Prod.fst := by
  simp [swapGP, Finset.image_image, Function.comp_def]

private abbrev DistinctPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

private lemma card_distinctPair (n : ℕ) : Fintype.card (DistinctPair n) = 2 * n.choose 2 := by
  classical
  let e : DistinctPair n ⊕ Fin n ≃ Fin n × Fin n :=
    { toFun := Sum.elim Subtype.val (fun x ↦ (x, x))
      invFun := fun p ↦ if h : p.1 ≠ p.2 then .inl ⟨p, h⟩ else .inr p.1
      left_inv := by rintro (⟨p, hp⟩ | x) <;> [simp [hp]; simp]
      right_inv := fun p ↦ by
        by_cases h : p.1 ≠ p.2
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Prod.ext rfl (not_ne_iff.mp h) }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have h2 := two_mul_choose_two_nat n
  have hmul : n * (n - 1) + n = n * n := by cases n <;> simp; ring
  omega

private abbrev IncrTriple (n : ℕ) :=
  {q : Fin n × Fin n × Fin n // q.1.1 < q.2.1.1 ∧ q.2.1.1 < q.2.2.1}

private lemma triple_ext_by_key {α : Type*} [DecidableEq α] (k : α → ℕ) {a b c a' b' c' : α}
    (h : ({a, b, c} : Finset α) = {a', b', c'})
    (hab : k a < k b) (hbc : k b < k c) (hab' : k a' < k b') (hbc' : k b' < k c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have mem_lt : ∀ {u v w x : α}, k u < k v → k v < k w → x ∈ ({u, v, w} : Finset α) →
      x ≠ u → k u < k x := fun huv hvw hx hne ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact absurd rfl hne; exact huv; exact huv.trans hvw]
  have mem_gt : ∀ {u v w x : α}, k u < k v → k v < k w → x ∈ ({u, v, w} : Finset α) →
      x ≠ w → k x < k w := fun huv hvw hx hne ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact huv.trans hvw; exact hvw; exact absurd rfl hne]
  have ha : a = a' := unique_min_eq k h a a' (by simp) (by simp)
    (fun x hx ↦ mem_lt hab hbc hx) (fun x hx ↦ mem_lt hab' hbc' hx)
  have hc : c = c' := unique_max_eq k h c c' (by simp) (by simp)
    (fun x hx ↦ mem_gt hab hbc hx) (fun x hx ↦ mem_gt hab' hbc' hx)
  refine ⟨ha, ?_, hc⟩
  have hm : b ∈ ({a', b', c'} : Finset α) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exfalso; rw [ha] at hab; omega
  · rfl
  · exfalso; rw [hc] at hbc; omega

private lemma card_triple_of_lt {α : Type*} [DecidableEq α] (k : α → ℕ) {a b c : α}
    (hab : k a < k b) (hbc : k b < k c) : ({a, b, c} : Finset α).card = 3 :=
  card_triple_of_ne (fun h ↦ by rw [h] at hab; omega)
    (fun h ↦ by rw [h] at hab; omega) (fun h ↦ by rw [h] at hbc; omega)

private lemma card_quad_of_lt {α : Type*} [DecidableEq α] (k : α → ℕ) {a b c d : α}
    (hab : k a < k b) (hbc : k b < k c) (hcd : k c < k d) : ({a, b, c, d} : Finset α).card = 4 :=
  card_quad_of_ne (fun h ↦ by rw [h] at hab; omega) (fun h ↦ by rw [h] at hab; omega)
    (fun h ↦ by rw [h] at hab; omega) (fun h ↦ by rw [h] at hbc; omega)
    (fun h ↦ by rw [h] at hbc; omega) (fun h ↦ by rw [h] at hcd; omega)

private lemma card_incrTriple (n : ℕ) : Fintype.card (IncrTriple n) = n.choose 3 := by
  classical
  let f : IncrTriple n → {X : Finset (Fin n) // X.card = 3} := fun q ↦
    ⟨{q.1.1, q.1.2.1, q.1.2.2}, card_triple_of_lt Fin.val q.2.1 q.2.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨X, hX⟩ ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := triple_ext_by_key Fin.val (congrArg Subtype.val h)
        q₁.2.1 q₁.2.2 q₂.2.1 q₂.2.2
      exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
    · obtain ⟨a, b, c, hab, hbc, rfl⟩ := eq_triple_of_card_three hX
      exact ⟨⟨(a, b, c), hab, hbc⟩, rfl⟩
  rw [Fintype.card_of_bijective hbij, card_subtype_card_eq_choose]

private abbrev IncrQuad (n : ℕ) :=
  {q : Fin n × Fin n × Fin n × Fin n //
    q.1.1 < q.2.1.1 ∧ q.2.1.1 < q.2.2.1.1 ∧ q.2.2.1.1 < q.2.2.2.1}

private lemma card_incrQuad (n : ℕ) : Fintype.card (IncrQuad n) = n.choose 4 := by
  classical
  let f : IncrQuad n → {X : Finset (Fin n) // X.card = 4} := fun q ↦
    ⟨{q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2}, card_quad_of_lt Fin.val q.2.1 q.2.2.1 q.2.2.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩ ⟨⟨a', b', c', d'⟩, hab', hbc', hcd'⟩ h ↦ ?_,
      fun ⟨X, hX⟩ ↦ ?_⟩
    · dsimp only at hab hbc hcd hab' hbc' hcd'
      have heq : ({a, b, c, d} : Finset (Fin n)) = {a', b', c', d'} := congrArg Subtype.val h
      have ha : a = a' := unique_min_eq Fin.val heq a a' (by simp) (by simp)
        (forall_mem_quad (fun h ↦ absurd rfl h) (fun _ ↦ hab) (fun _ ↦ hab.trans hbc)
          (fun _ ↦ hab.trans (hbc.trans hcd)))
        (forall_mem_quad (fun h ↦ absurd rfl h) (fun _ ↦ hab') (fun _ ↦ hab'.trans hbc')
          (fun _ ↦ hab'.trans (hbc'.trans hcd')))
      have hne_a : a ∉ ({b, c, d} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl) <;> omega
      have hne_a' : a' ∉ ({b', c', d'} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl) <;> omega
      have h3 : ({b, c, d} : Finset (Fin n)) = {b', c', d'} := by
        have := congrArg (·.erase a) heq
        rwa [Finset.erase_insert hne_a, ha, Finset.erase_insert hne_a'] at this
      obtain ⟨hb, hc, hd⟩ := triple_ext_by_key Fin.val h3 hbc hcd hbc' hcd'
      exact Subtype.ext (Prod.ext ha (Prod.ext hb (Prod.ext hc hd)))
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := eq_quad_of_card_four hX
      exact ⟨⟨(a, b, c, d), hab, hbc, hcd⟩, rfl⟩
  rw [Fintype.card_of_bijective hbij, card_subtype_card_eq_choose]

end GridCoordTuples

section GridCoeffThree

private abbrev GP3_23 (r s : ℕ) :=
  {S : GPSetCard r s 3 // (S.1.image Prod.fst).card = 2}

private abbrev GP3_32 (r s : ℕ) :=
  {S : GPSetCard r s 3 // (S.1.image Prod.snd).card = 2}

private abbrev GP3_33 (r s : ℕ) :=
  {S : GPSetCard r s 3 // (S.1.image Prod.fst).card = 3 ∧ (S.1.image Prod.snd).card = 3}

private lemma gp3_fst_card_ge_two {r s : ℕ} (S : GPSetCard r s 3) :
    2 ≤ (S.1.image Prod.fst).card := by
  by_contra hlt; push Not at hlt
  have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
  have himg1 : (S.1.image Prod.fst).card = 1 := by
    have := Finset.card_pos.mpr (hne.image Prod.fst); omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp himg1
  have hsub : S.1 ⊆ S.1.filter (·.1 = x) := fun u hu ↦ Finset.mem_filter.mpr
    ⟨hu, by have hu' := Finset.mem_image_of_mem Prod.fst hu; rwa [hx, Finset.mem_singleton] at hu'⟩
  have := (Finset.card_le_card hsub).trans (card_filter_fst_le_two S.2.1 x)
  omega

private lemma gp3_snd_card_ge_two {r s : ℕ} (S : GPSetCard r s 3) :
    2 ≤ (S.1.image Prod.snd).card := by
  rw [← swapGP_fst]; exact gp3_fst_card_ge_two (swapGP S)

private lemma gp3_23_structure {r s : ℕ} (S : GP3_23 r s) :
    ∃ xd xs : Fin r, ∃ y₀ y₁ y₂ : Fin s, xd ≠ xs ∧ y₀.1 < y₁.1 ∧ y₁.1 < y₂.1 ∧
      S.1.1 = {(xd, y₀), (xs, y₁), (xd, y₂)} := by
  obtain ⟨x₀, x₁, hxne, hx⟩ := Finset.card_eq_two.mp S.2
  have hc0 := card_filter_fst_le_two S.1.2.1 x₀
  have hc1 := card_filter_fst_le_two S.1.2.1 x₁
  have hp0 := card_filter_fst_pos_of_mem_image (show x₀ ∈ S.1.1.image Prod.fst by rw [hx]; simp)
  have hp1 := card_filter_fst_pos_of_mem_image (show x₁ ∈ S.1.1.image Prod.fst by rw [hx]; simp)
  have hsum := Finset.card_eq_sum_card_image Prod.fst S.1.1
  rw [hx, Finset.sum_pair hxne, S.1.2.2] at hsum
  obtain ⟨xd, xs, hne_x, hfd, hfs⟩ : ∃ xd xs : Fin r, xd ≠ xs ∧
      (S.1.1.filter (·.1 = xd)).card = 2 ∧ (S.1.1.filter (·.1 = xs)).card = 1 := by
    rcases show (S.1.1.filter (·.1 = x₀)).card = 2 ∨
        (S.1.1.filter (·.1 = x₁)).card = 2 by omega with h | h
    · exact ⟨x₀, x₁, hxne, h, by omega⟩
    · exact ⟨x₁, x₀, hxne.symm, h, by omega⟩
  obtain ⟨u₀, u₂, hu₀S, hu₂S, hu02, hu0x, hu2x, hy02⟩ :=
    exists_pair_of_card_filter_fst_eq_two hfd
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hfs
  obtain ⟨hwS, hwx⟩ := Finset.mem_filter.mp (hw ▸ Finset.mem_singleton_self w)
  have hu₀w : u₀ ≠ w := fun h ↦ hne_x (by rw [← hu0x, ← hwx, h])
  have hu₂w : u₂ ≠ w := fun h ↦ hne_x (by rw [← hu2x, ← hwx, h])
  have hwy := (snd_lt_of_fst_eq S.1.2.1 hu₀S hu₂S hwS hy02 (hu0x.trans hu2x.symm) hu₀w hu₂w).2
  have hp0' : (xd, u₀.2) = u₀ := Prod.ext hu0x.symm rfl
  have hp2' : (xd, u₂.2) = u₂ := Prod.ext hu2x.symm rfl
  have hpw' : (xs, w.2) = w := Prod.ext hwx.symm rfl
  refine ⟨xd, xs, u₀.2, w.2, u₂.2, hne_x, hwy.1, hwy.2,
    (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · rw [hp0', hpw', hp2']
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hu₀S, hwS, hu₂S⟩
  · rw [hp0', hpw', hp2', card_triple_of_ne hu₀w hu02 hu₂w.symm, S.1.2.2]

private lemma gp3_23_snd_card {r s : ℕ} (S : GP3_23 r s) : (S.1.1.image Prod.snd).card = 3 := by
  obtain ⟨_, _, y₀, y₁, y₂, _, h01, h12, hS⟩ := gp3_23_structure S
  rw [show S.1.1.image Prod.snd = {y₀, y₁, y₂} by rw [hS]; simp [Finset.image_insert]]
  exact card_triple_of_lt Fin.val h01 h12

private noncomputable def gp3_partition_equiv (r s : ℕ) :
    GPSetCard r s 3 ≃ GP3_23 r s ⊕ GP3_32 r s ⊕ GP3_33 r s where
  toFun S :=
    if h1 : (S.1.image Prod.fst).card = 2 then .inl ⟨S, h1⟩
    else if h2 : (S.1.image Prod.snd).card = 2 then .inr (.inl ⟨S, h2⟩)
    else .inr (.inr ⟨S,
      ⟨by have := gp3_fst_card_ge_two S; have := Finset.card_image_le (f := Prod.fst) (s := S.1)
          omega,
       by have := gp3_snd_card_ge_two S; have := Finset.card_image_le (f := Prod.snd) (s := S.1)
          omega⟩⟩)
  invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  left_inv S := by dsimp; split_ifs <;> rfl
  right_inv x := by
    rcases x with ⟨S, h⟩ | ⟨S, h⟩ | ⟨S, h1, h2⟩
    · simp [h]
    · have hne : (S.1.image Prod.fst).card ≠ 2 := fun hfst ↦ by
        have h3 := gp3_23_snd_card ⟨S, hfst⟩; dsimp only at h3; omega
      simp [hne, h]
    · simp [h1, h2]

private lemma card_gp3_23 (r s : ℕ) [Fintype (GP3_23 r s)] :
    Fintype.card (GP3_23 r s) = 2 * r.choose 2 * s.choose 3 := by
  let f : DistinctPair r × IncrTriple s → GP3_23 r s :=
    fun ⟨⟨⟨xd, xs⟩, hne⟩, ⟨⟨y₀, y₁, y₂⟩, hy01, hy12⟩⟩ ↦
    let S : Finset (Fin r × Fin s) := {(xd, y₀), (xs, y₁), (xd, y₂)}
    have h01 : (xd, y₀) ≠ (xs, y₁) := fun h ↦ hne (congrArg Prod.fst h)
    have h02 : (xd, y₀) ≠ (xd, y₂) := fun h ↦
      (hy01.trans hy12).ne (congrArg (fun p : Fin r × Fin s ↦ p.2.1) h)
    have h12 : (xs, y₁) ≠ (xd, y₂) := fun h ↦ hne (congrArg Prod.fst h).symm
    have hgp : IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s)) := by
      dsimp only at hy01 hy12
      rw [show S = {(xd, y₀), (xs, y₁), (xd, y₂)} from rfl, Finset.coe_insert,
        Finset.coe_insert, Finset.coe_singleton,
        isGeneralPositionSet_pathGraph_boxProd_triple h01 h02 h12]
      have hne' : xd.1 ≠ xs.1 := fun h ↦ hne (Fin.ext h)
      dsimp only; refine ⟨by omega, by omega, by omega⟩
    have hcard : S.card = 3 := card_triple_of_ne h01 h02 h12
    have hX : (S.image Prod.fst).card = 2 := by
      have himg : S.image Prod.fst = {xd, xs} := by
        simp only [S, Finset.image_insert, Finset.image_singleton]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [himg, Finset.card_pair hne]
    ⟨⟨S, hgp, hcard⟩, hX⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨⟨⟨xd, xs⟩, hne⟩, ⟨⟨y₀, y₁, y₂⟩, hy01, hy12⟩⟩
        ⟨⟨⟨xd', xs'⟩, hne'⟩, ⟨⟨z₀, z₁, z₂⟩, hz01, hz12⟩⟩ h ↦ ?_, fun S ↦ ?_⟩
    · dsimp only at hy01 hy12 hz01 hz12
      have heq : ({(xd, y₀), (xs, y₁), (xd, y₂)} : Finset (Fin r × Fin s)) =
          {(xd', z₀), (xs', z₁), (xd', z₂)} := congrArg (fun t ↦ t.1.1) h
      obtain ⟨hmin, hmid, hmax⟩ := triple_ext_by_key (fun p : Fin r × Fin s ↦ p.2.1) heq
        hy01 hy12 hz01 hz12
      rcases Prod.mk.inj hmin with ⟨rfl, rfl⟩; rcases Prod.mk.inj hmid with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hmax with ⟨_, rfl⟩; rfl
    · obtain ⟨xd, xs, y₀, y₁, y₂, hne, h01, h12, hS⟩ := gp3_23_structure S
      exact ⟨(⟨(xd, xs), hne⟩, ⟨(y₀, y₁, y₂), h01, h12⟩), Subtype.ext (Subtype.ext hS.symm)⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, card_distinctPair, card_incrTriple]

private noncomputable def gp3_32_equiv (r s : ℕ) : GP3_32 r s ≃ GP3_23 s r where
  toFun S := ⟨swapGP S.1, by rw [swapGP_fst]; exact S.2⟩
  invFun T := ⟨swapGP T.1, by rw [swapGP_snd]; exact T.2⟩
  left_inv S := by apply Subtype.ext; apply Subtype.ext; simp [swapGP, Finset.image_image]
  right_inv T := by apply Subtype.ext; apply Subtype.ext; simp [swapGP, Finset.image_image]

private def mkGP3_33 {r s : ℕ} (k : Fin 4) (qx : IncrTriple r) (qy : IncrTriple s) :
    Finset (Fin r × Fin s) :=
  let (x₀, x₁, x₂) := qx.1; let (y₀, y₁, y₂) := qy.1
  match k with
  | 0 => {(x₀, y₁), (x₁, y₀), (x₂, y₂)} | 1 => {(x₀, y₂), (x₁, y₀), (x₂, y₁)}
  | 2 => {(x₀, y₀), (x₁, y₂), (x₂, y₁)} | 3 => {(x₀, y₁), (x₁, y₂), (x₂, y₀)}

private lemma mkGP3_33_image_fst {r s : ℕ} (k : Fin 4) (qx : IncrTriple r) (qy : IncrTriple s) :
    (mkGP3_33 k qx qy).image Prod.fst = {qx.1.1, qx.1.2.1, qx.1.2.2} := by
  fin_cases k <;> simp [mkGP3_33, Finset.image_insert]

private lemma mkGP3_33_image_snd {r s : ℕ} (k : Fin 4) (qx : IncrTriple r) (qy : IncrTriple s) :
    (mkGP3_33 k qx qy).image Prod.snd = {qy.1.1, qy.1.2.1, qy.1.2.2} := by
  fin_cases k <;> (dsimp [mkGP3_33]; ext y; simp; tauto)

private lemma ne_of_triple_card_eq_three {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun hab ↦ ?_, fun hac ↦ ?_, fun hbc ↦ ?_⟩
  · subst hab; rw [show ({a, a, c} : Finset α) = {a, c} by ext x; simp] at h
    have := Finset.card_insert_le a {c}; simp at this; omega
  · subst hac; rw [show ({a, b, a} : Finset α) = {a, b} by ext x; simp; tauto] at h
    have := Finset.card_insert_le a {b}; simp at this; omega
  · subst hbc; rw [show ({a, b, b} : Finset α) = {a, b} by ext x; simp] at h
    have := Finset.card_insert_le a {b}; simp at this; omega

private lemma card_gp3_33 (r s : ℕ) [Fintype (GP3_33 r s)] :
    Fintype.card (GP3_33 r s) = 4 * r.choose 3 * s.choose 3 := by
  let f : Fin 4 × IncrTriple r × IncrTriple s → GP3_33 r s :=
    fun ⟨k, ⟨⟨x₀, x₁, x₂⟩, hx01, hx12⟩, ⟨⟨y₀, y₁, y₂⟩, hy01, hy12⟩⟩ ↦
    let qx : IncrTriple r := ⟨(x₀, x₁, x₂), hx01, hx12⟩
    let qy : IncrTriple s := ⟨(y₀, y₁, y₂), hy01, hy12⟩
    let S := mkGP3_33 k qx qy
    have hx01' : x₀.1 < x₁.1 := hx01; have hx12' : x₁.1 < x₂.1 := hx12
    have hy01' : y₀.1 < y₁.1 := hy01; have hy12' : y₁.1 < y₂.1 := hy12
    have hcard : S.card = 3 := by
      fin_cases k <;> exact card_triple_of_lt (fun p : Fin r × Fin s ↦ p.1.1) hx01' hx12'
    have hgp : IsGeneralPositionSet (pathGraph r □ pathGraph s) (S : Set (Fin r × Fin s)) := by
      fin_cases k <;> dsimp [S, mkGP3_33, qx, qy] <;>
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          isGeneralPositionSet_pathGraph_boxProd_triple
            (fun h ↦ hx01'.ne (congrArg (fun p : Fin r × Fin s ↦ p.1.1) h))
            (fun h ↦ (hx01'.trans hx12').ne (congrArg (fun p : Fin r × Fin s ↦ p.1.1) h))
            (fun h ↦ hx12'.ne (congrArg (fun p : Fin r × Fin s ↦ p.1.1) h))] <;>
        (dsimp only; refine ⟨by omega, by omega, by omega⟩)
    have hX : (S.image Prod.fst).card = 3 := by
      rw [mkGP3_33_image_fst]; exact card_triple_of_lt Fin.val hx01' hx12'
    have hY : (S.image Prod.snd).card = 3 := by
      rw [mkGP3_33_image_snd]; exact card_triple_of_lt Fin.val hy01' hy12'
    ⟨⟨S, hgp, hcard⟩, hX, hY⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨k, qx, qy⟩ ⟨k', qx', qy'⟩ h ↦ ?_, fun S ↦ ?_⟩
    · have heq : mkGP3_33 k qx qy = mkGP3_33 k' qx' qy' := congrArg (fun t ↦ t.1.1) h
      have hfst := congrArg (Finset.image Prod.fst) heq
      rw [mkGP3_33_image_fst, mkGP3_33_image_fst] at hfst
      have hsnd := congrArg (Finset.image Prod.snd) heq
      rw [mkGP3_33_image_snd, mkGP3_33_image_snd] at hsnd
      obtain ⟨hx0, hx1, hx2⟩ := triple_ext_by_key Fin.val hfst qx.2.1 qx.2.2 qx'.2.1 qx'.2.2
      obtain ⟨hy0, hy1, hy2⟩ := triple_ext_by_key Fin.val hsnd qy.2.1 qy.2.2 qy'.2.1 qy'.2.2
      have hqx : qx = qx' := Subtype.ext (Prod.ext hx0 (Prod.ext hx1 hx2))
      have hqy : qy = qy' := Subtype.ext (Prod.ext hy0 (Prod.ext hy1 hy2))
      subst hqx hqy
      rcases qx with ⟨⟨x₀, x₁, x₂⟩, hx01, hx12⟩; dsimp only at hx01 hx12
      rcases qy with ⟨⟨y₀, y₁, y₂⟩, hy01, hy12⟩; dsimp only at hy01 hy12
      have x01 : x₀ ≠ x₁ := Fin.ne_of_lt hx01
      have x02 : x₀ ≠ x₂ := Fin.ne_of_lt (hx01.trans hx12)
      have x12 : x₁ ≠ x₂ := Fin.ne_of_lt hx12
      have y01 : y₀ ≠ y₁ := Fin.ne_of_lt hy01
      have y02 : y₀ ≠ y₂ := Fin.ne_of_lt (hy01.trans hy12)
      have y12 : y₁ ≠ y₂ := Fin.ne_of_lt hy12
      have hmem := Finset.ext_iff.mp heq
      have h0 := hmem (x₀, y₀); have h1 := hmem (x₀, y₁)
      have h2 := hmem (x₀, y₂); have h3 := hmem (x₁, y₀)
      have hk : k = k' := by
        fin_cases k <;> fin_cases k' <;> first | rfl | {
          dsimp only [mkGP3_33] at h0 h1 h2 h3
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            x01, x01.symm, x02, x12, y01, y01.symm, y02, y02.symm, y12, y12.symm,
            and_true, and_false, or_false, or_true] at h0 h1 h2 h3
          tauto }
      subst hk; rfl
    · obtain ⟨x₀, x₁, x₂, hx01, hx12, hX⟩ := eq_triple_of_card_three S.2.1
      obtain ⟨u₀, hu₀, hux₀⟩ := exists_mem_of_fst_mem hX (by simp : x₀ ∈ {x₀, x₁, x₂})
      obtain ⟨u₁, hu₁, hux₁⟩ := exists_mem_of_fst_mem hX (by simp : x₁ ∈ {x₀, x₁, x₂})
      obtain ⟨u₂, hu₂, hux₂⟩ := exists_mem_of_fst_mem hX (by simp : x₂ ∈ {x₀, x₁, x₂})
      have hx01' : u₀.1.1 < u₁.1.1 := by rw [hux₀, hux₁]; exact hx01
      have hx12' : u₁.1.1 < u₂.1.1 := by rw [hux₁, hux₂]; exact hx12
      have h01 : u₀ ≠ u₁ := fun h ↦ by rw [h] at hx01'; exact lt_irrefl _ hx01'
      have h02 : u₀ ≠ u₂ := fun h ↦ by rw [h] at hx01'; exact lt_irrefl _ (hx01'.trans hx12')
      have h12 : u₁ ≠ u₂ := fun h ↦ by rw [h] at hx12'; exact lt_irrefl _ hx12'
      have hS_eq : S.1.1 = {u₀, u₁, u₂} := by
        refine (Finset.eq_of_subset_of_card_le ?_
          (by rw [card_triple_of_ne h01 h02 h12, S.1.2.2])).symm
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hu₀, hu₁, hu₂⟩
      have hY_card : ({u₀.2, u₁.2, u₂.2} : Finset (Fin s)).card = 3 := by
        rw [← S.2.2, hS_eq]; simp only [Finset.image_insert, Finset.image_singleton]
      obtain ⟨hy01, hy02, hy12⟩ := ne_of_triple_card_eq_three hY_card
      have hnot := (isGeneralPositionSet_pathGraph_boxProd_iff.mp S.1.2.1)
        hu₀ hu₂ hu₁ h02 h01 h12.symm
      have hnot_y : ¬ (u₀.2.1 ≤ u₁.2.1 ∧ u₁.2.1 ≤ u₂.2.1) ∧
          ¬ (u₂.2.1 ≤ u₁.2.1 ∧ u₁.2.1 ≤ u₀.2.1) :=
        ⟨fun h ↦ hnot ⟨by omega, by omega, by omega, by omega⟩,
         fun h ↦ hnot ⟨by omega, by omega, by omega, by omega⟩⟩
      let qx : IncrTriple r := ⟨(u₀.1, u₁.1, u₂.1), hx01', hx12'⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hy01) with h01y | h01y <;>
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hy02) with h02y | h02y <;>
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hy12) with h12y | h12y
      · exfalso; omega
      · exact ⟨(2, qx, ⟨(u₀.2, u₂.2, u₁.2), h02y, h12y⟩),
          Subtype.ext (Subtype.ext (by simp [f, mkGP3_33, qx, hS_eq]))⟩
      · exfalso; omega
      · exact ⟨(3, qx, ⟨(u₂.2, u₀.2, u₁.2), h02y, h01y⟩),
          Subtype.ext (Subtype.ext (by simp [f, mkGP3_33, qx, hS_eq]))⟩
      · exact ⟨(0, qx, ⟨(u₁.2, u₀.2, u₂.2), h01y, h02y⟩),
          Subtype.ext (Subtype.ext (by simp [f, mkGP3_33, qx, hS_eq]))⟩
      · exfalso; omega
      · exact ⟨(1, qx, ⟨(u₁.2, u₂.2, u₀.2), h12y, h02y⟩),
          Subtype.ext (Subtype.ext (by simp [f, mkGP3_33, qx, hS_eq]))⟩
      · exfalso; omega
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, card_incrTriple, card_incrTriple]
  ring

/-- Exact binomial formula for the cubic coefficient of `generalPositionPoly` on
`pathGraph r □ pathGraph s`. -/
theorem generalPositionPoly_pathGraph_boxProd_coeff_three (r s : ℕ) :
    (generalPositionPoly (pathGraph r □ pathGraph s)).coeff 3 =
      ((2 * r.choose 2 * s.choose 3 + 2 * s.choose 2 * r.choose 3 +
        4 * r.choose 3 * s.choose 3 : ℕ) : ℤ) := by
  classical
  rw [generalPositionPoly_coeff, Nat.card_eq_fintype_card]
  have hpart := Fintype.card_congr (gp3_partition_equiv r s)
  have h32 := Fintype.card_congr (gp3_32_equiv r s)
  simp only [Fintype.card_sum] at hpart
  rw [hpart, h32, card_gp3_23, card_gp3_23, card_gp3_33]
  norm_cast
  ring

end GridCoeffThree

section GridCoeffFour

private abbrev GridSeq (n : ℕ) :=
  {q : Fin n × Fin n × Fin n × Fin n //
    q.1.1 < q.2.1.1 ∧ q.1.1 < q.2.2.1.1 ∧ q.2.1.1 < q.2.2.2.1 ∧ q.2.2.1.1 < q.2.2.2.1}

private noncomputable def gridSeqEquiv (n : ℕ) :
    GridSeq n ≃ IncrTriple n ⊕ (IncrQuad n × Fin 2) where
  toFun q :=
    if h1 : q.1.2.1.1 < q.1.2.2.1.1 then
      .inr (⟨(q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2), q.2.1, h1, q.2.2.2.2⟩, 0)
    else if h2 : q.1.2.2.1.1 < q.1.2.1.1 then
      .inr (⟨(q.1.1, q.1.2.2.1, q.1.2.1, q.1.2.2.2), q.2.2.1, h2, q.2.2.2.1⟩, 1)
    else
      .inl ⟨(q.1.1, q.1.2.1, q.1.2.2.2), q.2.1, q.2.2.2.1⟩
  invFun
    | .inl t => ⟨(t.1.1, t.1.2.1, t.1.2.1, t.1.2.2), t.2.1, t.2.1, t.2.2, t.2.2⟩
    | .inr (q, j) =>
      if j.1 = 0 then
        ⟨q.1, q.2.1, q.2.1.trans q.2.2.1, q.2.2.1.trans q.2.2.2, q.2.2.2⟩
      else
        ⟨(q.1.1, q.1.2.2.1, q.1.2.1, q.1.2.2.2),
          q.2.1.trans q.2.2.1, q.2.1, q.2.2.2, q.2.2.1.trans q.2.2.2⟩
  left_inv q := by
    rcases q with ⟨⟨aL, aB, aT, aR⟩, h⟩
    dsimp only at h; dsimp only
    by_cases h1 : aB.1 < aT.1
    · simp [h1]
    · by_cases h2 : aT.1 < aB.1
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceDIte]
        exact Subtype.ext (congrArg (fun x ↦ (aL, aB, x, aR)) (Fin.ext (by omega)))
  right_inv x := by
    rcases x with ⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩, j⟩
    · dsimp only at hab hbc; dsimp only; simp
    · fin_cases j <;> (dsimp only at hab hbc hcd; dsimp only; simp [hbc, lt_asymm hbc])

private lemma card_gridSeq (n : ℕ) : Fintype.card (GridSeq n) = 2 * n.choose 4 + n.choose 3 := by
  have hc := Fintype.card_congr (gridSeqEquiv n)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_incrTriple, card_incrQuad] at hc
  rw [hc]; ring

private lemma gp4_fst_card_mem {r s : ℕ} (S : GPSetCard r s 4) :
    (S.1.image Prod.fst).card = 3 ∨ (S.1.image Prod.fst).card = 4 := by
  have hle : (S.1.image Prod.fst).card ≤ 4 := Finset.card_image_le.trans S.2.2.le
  have hpos : 0 < (S.1.image Prod.fst).card :=
    Finset.card_pos.mpr ((Finset.card_pos.mp (by omega : 0 < S.1.card)).image Prod.fst)
  by_contra hnot; push Not at hnot
  rcases (by omega : (S.1.image Prod.fst).card = 1 ∨ (S.1.image Prod.fst).card = 2) with h1 | h2
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hsub : S.1 ⊆ S.1.filter (·.1 = x) := fun u hu ↦ Finset.mem_filter.mpr
      ⟨hu, Finset.mem_singleton.mp (hx ▸ Finset.mem_image_of_mem Prod.fst hu)⟩
    have := (Finset.card_le_card hsub).trans (card_filter_fst_le_two S.2.1 x); omega
  · obtain ⟨x₀, x₁, hxne, hx⟩ := Finset.card_eq_two.mp h2
    have hsum := Finset.card_eq_sum_card_image Prod.fst S.1
    rw [hx, Finset.sum_pair hxne, S.2.2] at hsum
    have hc0 := card_filter_fst_le_two S.2.1 x₀; have hc1 := card_filter_fst_le_two S.2.1 x₁
    obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hu1x, hu2x, _⟩ :=
      exists_pair_of_card_filter_fst_eq_two (by omega : (S.1.filter (·.1 = x₀)).card = 2)
    obtain ⟨v₁, v₂, hv₁, hv₂, hv12, hv1x, hv2x, _⟩ :=
      exists_pair_of_card_filter_fst_eq_two (by omega : (S.1.filter (·.1 = x₁)).card = 2)
    exact not_two_pairs_fst_eq S.2.1 hu₁ hu₂ hv₁ hv₂ hu12 hv12
      (hu1x.trans hu2x.symm) (hv1x.trans hv2x.symm) (by rw [hu1x, hv1x]; exact hxne)

private lemma gp4_quad_structure {r s : ℕ} (S : GPSetCard r s 4) :
    ∃ pL pB pT pR : Fin r × Fin s,
      S.1 = {pL, pB, pT, pR} ∧
      pL.1.1 < pB.1.1 ∧ pL.1.1 < pT.1.1 ∧ pB.1.1 < pR.1.1 ∧ pT.1.1 < pR.1.1 ∧
      pB.2.1 < pL.2.1 ∧ pB.2.1 < pR.2.1 ∧ pL.2.1 < pT.2.1 ∧ pR.2.1 < pT.2.1 := by
  rcases gp4_fst_card_mem S with hX3 | hX4
  · obtain ⟨x₀, x₁, x₂, hx01, hx12, hX⟩ := eq_triple_of_card_three hX3
    have hp0 := card_filter_fst_pos_of_mem_image (show x₀ ∈ S.1.image Prod.fst by rw [hX]; simp)
    have hp1 := card_filter_fst_pos_of_mem_image (show x₁ ∈ S.1.image Prod.fst by rw [hX]; simp)
    have hp2 := card_filter_fst_pos_of_mem_image (show x₂ ∈ S.1.image Prod.fst by rw [hX]; simp)
    have hle := card_filter_fst_le_two S.2.1
    have hsum := Finset.card_eq_sum_card_image Prod.fst S.1
    rw [hX, Finset.sum_insert (by simp [hx01.ne, (hx01.trans hx12).ne]),
      Finset.sum_pair hx12.ne, S.2.2] at hsum
    have hc0_ne : (S.1.filter (·.1 = x₀)).card ≠ 2 := fun h2 ↦ by
      obtain ⟨a, ha, hax⟩ := exists_mem_of_fst_mem hX (by simp : x₁ ∈ {x₀, x₁, x₂})
      obtain ⟨b, hb, hbx⟩ := exists_mem_of_fst_mem hX (by simp : x₂ ∈ {x₀, x₁, x₂})
      have hsub : ({a, b} : Finset _) ⊆ S.1.filter (fun u ↦ x₀.1 < u.1.1) := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
        exact ⟨⟨ha, hax ▸ hx01⟩, ⟨hb, hbx ▸ hx01.trans hx12⟩⟩
      have := card_filter_fst_gt_le_one S.2.1 h2
      have := (Finset.card_pair (fun h ↦ hx12.ne (by rw [← hax, ← hbx, h]))).symm.trans_le
        (Finset.card_le_card hsub); omega
    have hc2_ne : (S.1.filter (·.1 = x₂)).card ≠ 2 := fun h2 ↦ by
      obtain ⟨a, ha, hax⟩ := exists_mem_of_fst_mem hX (by simp : x₀ ∈ {x₀, x₁, x₂})
      obtain ⟨b, hb, hbx⟩ := exists_mem_of_fst_mem hX (by simp : x₁ ∈ {x₀, x₁, x₂})
      have hsub : ({a, b} : Finset _) ⊆ S.1.filter (fun u ↦ u.1.1 < x₂.1) := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
        exact ⟨⟨ha, hax ▸ hx01.trans hx12⟩, ⟨hb, hbx ▸ hx12⟩⟩
      have := card_filter_fst_lt_le_one S.2.1 h2
      have := (Finset.card_pair (fun h ↦ hx01.ne (by rw [← hax, ← hbx, h]))).symm.trans_le
        (Finset.card_le_card hsub); omega
    have hc0 : (S.1.filter (·.1 = x₀)).card = 1 := by have := hle x₀; omega
    have hc2 : (S.1.filter (·.1 = x₂)).card = 1 := by have := hle x₂; omega
    obtain ⟨pL, hpL⟩ := Finset.card_eq_one.mp hc0
    obtain ⟨pR, hpR⟩ := Finset.card_eq_one.mp hc2
    obtain ⟨hpLS, hpLx⟩ := Finset.mem_filter.mp (hpL ▸ Finset.mem_singleton_self pL)
    obtain ⟨hpRS, hpRx⟩ := Finset.mem_filter.mp (hpR ▸ Finset.mem_singleton_self pR)
    obtain ⟨pB, pT, hpB, hpT, hpBT, hpBx, hpTx, hpBTy⟩ :=
      exists_pair_of_card_filter_fst_eq_two (by omega : (S.1.filter (·.1 = x₁)).card = 2)
    have hLB : pL.1.1 < pB.1.1 := hpLx ▸ hpBx ▸ hx01
    have hLT : pL.1.1 < pT.1.1 := hpLx ▸ hpTx ▸ hx01
    have hBR : pB.1.1 < pR.1.1 := hpBx ▸ hpRx ▸ hx12
    have hTR : pT.1.1 < pR.1.1 := hpTx ▸ hpRx ▸ hx12
    have hneBL : pB ≠ pL := fun h ↦ hLB.ne (by rw [h])
    have hneTL : pT ≠ pL := fun h ↦ hLT.ne (by rw [h])
    have hneBR : pB ≠ pR := fun h ↦ hBR.ne (by rw [h])
    have hneTR : pT ≠ pR := fun h ↦ hTR.ne (by rw [h])
    have hL_y := (snd_lt_of_fst_eq S.2.1 hpB hpT hpLS hpBTy
      (hpBx.trans hpTx.symm) hneBL hneTL).2
    have hR_y := (snd_lt_of_fst_eq S.2.1 hpB hpT hpRS hpBTy
      (hpBx.trans hpTx.symm) hneBR hneTR).2
    have hcard4 : ({pL, pB, pT, pR} : Finset (Fin r × Fin s)).card = 4 :=
      card_quad_of_ne hneBL.symm hneTL.symm
        (fun h ↦ (hLB.trans hBR).ne (by rw [h])) hpBT hneBR hneTR
    have hsub4 : ({pL, pB, pT, pR} : Finset (Fin r × Fin s)) ⊆ S.1 :=
      forall_mem_quad hpLS hpB hpT hpRS
    exact ⟨pL, pB, pT, pR,
      (Finset.eq_of_subset_of_card_le hsub4 (by rw [hcard4, S.2.2])).symm,
      hLB, hLT, hBR, hTR, hL_y.1, hR_y.1, hL_y.2, hR_y.2⟩
  · obtain ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hX⟩ := eq_quad_of_card_four hX4
    obtain ⟨v₀, hv₀, hv₀x⟩ := exists_mem_of_fst_mem hX (by simp : x₀ ∈ {x₀, x₁, x₂, x₃})
    obtain ⟨v₁, hv₁, hv₁x⟩ := exists_mem_of_fst_mem hX (by simp : x₁ ∈ {x₀, x₁, x₂, x₃})
    obtain ⟨v₂, hv₂, hv₂x⟩ := exists_mem_of_fst_mem hX (by simp : x₂ ∈ {x₀, x₁, x₂, x₃})
    obtain ⟨v₃, hv₃, hv₃x⟩ := exists_mem_of_fst_mem hX (by simp : x₃ ∈ {x₀, x₁, x₂, x₃})
    have h01' : v₀.1.1 < v₁.1.1 := by rw [hv₀x, hv₁x]; exact h01
    have h12' : v₁.1.1 < v₂.1.1 := by rw [hv₁x, hv₂x]; exact h12
    have h23' : v₂.1.1 < v₃.1.1 := by rw [hv₂x, hv₃x]; exact h23
    have hcard4 : ({v₀, v₁, v₂, v₃} : Finset (Fin r × Fin s)).card = 4 :=
      card_quad_of_lt (fun p : Fin r × Fin s ↦ p.1.1) h01' h12' h23'
    have hsub4 : ({v₀, v₁, v₂, v₃} : Finset (Fin r × Fin s)) ⊆ S.1 :=
      forall_mem_quad hv₀ hv₁ hv₂ hv₃
    have heq4 : S.1 = {v₀, v₁, v₂, v₃} :=
      (Finset.eq_of_subset_of_card_le hsub4 (by rw [hcard4, S.2.2])).symm
    rcases gp_four_distinct_fst_pattern S.2.1 hv₀ hv₁ hv₂ hv₃ h01' h12' h23' with hpat | hpat
    · exact ⟨v₀, v₁, v₂, v₃, heq4, h01', h01'.trans h12', h12'.trans h23', h23',
        hpat.1, hpat.2.1, hpat.2.2.1, hpat.2.2.2⟩
    · refine ⟨v₀, v₂, v₁, v₃, ?_, h01'.trans h12', h01', h23', h12'.trans h23',
        hpat.1, hpat.2.1, hpat.2.2.1, hpat.2.2.2⟩
      rw [heq4, Finset.insert_comm v₁ v₂ {v₃}]

/-- Exact binomial formula for the quartic coefficient of `generalPositionPoly` on
`pathGraph r □ pathGraph s`. -/
theorem generalPositionPoly_pathGraph_boxProd_coeff_four (r s : ℕ) :
    (generalPositionPoly (pathGraph r □ pathGraph s)).coeff 4 =
      (((2 * r.choose 4 + r.choose 3) * (2 * s.choose 4 + s.choose 3) : ℕ) : ℤ) := by
  classical
  let f : GridSeq r × GridSeq s → GPSetCard r s 4 := fun ⟨dx, dy⟩ ↦
    let pL : Fin r × Fin s := (dx.1.1, dy.1.2.1)
    let pB : Fin r × Fin s := (dx.1.2.1, dy.1.1)
    let pT : Fin r × Fin s := (dx.1.2.2.1, dy.1.2.2.2)
    let pR : Fin r × Fin s := (dx.1.2.2.2, dy.1.2.2.1)
    have h := isGeneralPositionSet_quad_of_extremes (pL := pL) (pB := pB) (pT := pT) (pR := pR)
      dx.2.1 dx.2.2.1 dx.2.2.2.1 dx.2.2.2.2 dy.2.1 dy.2.2.1 dy.2.2.2.1 dy.2.2.2.2
    ⟨{pL, pB, pT, pR}, h.1, h.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨⟨⟨xL, xB, xT, xR⟩, hxLB, hxLT, hxBR, hxTR⟩,
        ⟨⟨yB, yL, yR, yT⟩, hyBL, hyBR, hyLT, hyRT⟩⟩
        ⟨⟨⟨xL', xB', xT', xR'⟩, hxLB', hxLT', hxBR', hxTR'⟩,
        ⟨⟨yB', yL', yR', yT'⟩, hyBL', hyBR', hyLT', hyRT'⟩⟩ h ↦ ?_, fun S ↦ ?_⟩
    · dsimp only at hxLB hxLT hxBR hxTR hyBL hyBR hyLT hyRT
      dsimp only at hxLB' hxLT' hxBR' hxTR' hyBL' hyBR' hyLT' hyRT'
      have heq : ({(xL, yL), (xB, yB), (xT, yT), (xR, yR)} : Finset (Fin r × Fin s)) =
          {(xL', yL'), (xB', yB'), (xT', yT'), (xR', yR')} := congrArg Subtype.val h
      have hpL : (xL, yL) = (xL', yL') := unique_min_eq (fun p : Fin r × Fin s ↦ p.1.1) heq
        (xL, yL) (xL', yL') (by simp) (by simp)
        (forall_mem_quad (fun h ↦ absurd rfl h) (fun _ ↦ hxLB) (fun _ ↦ hxLT)
          (fun _ ↦ hxLB.trans hxBR))
        (forall_mem_quad (fun h ↦ absurd rfl h) (fun _ ↦ hxLB') (fun _ ↦ hxLT')
          (fun _ ↦ hxLB'.trans hxBR'))
      have hpR : (xR, yR) = (xR', yR') := unique_max_eq (fun p : Fin r × Fin s ↦ p.1.1) heq
        (xR, yR) (xR', yR') (by simp) (by simp)
        (forall_mem_quad (fun _ ↦ hxLB.trans hxBR) (fun _ ↦ hxBR) (fun _ ↦ hxTR)
          (fun h ↦ absurd rfl h))
        (forall_mem_quad (fun _ ↦ hxLB'.trans hxBR') (fun _ ↦ hxBR') (fun _ ↦ hxTR')
          (fun h ↦ absurd rfl h))
      have hpB : (xB, yB) = (xB', yB') := unique_min_eq (fun p : Fin r × Fin s ↦ p.2.1) heq
        (xB, yB) (xB', yB') (by simp) (by simp)
        (forall_mem_quad (fun _ ↦ hyBL) (fun h ↦ absurd rfl h) (fun _ ↦ hyBL.trans hyLT)
          (fun _ ↦ hyBR))
        (forall_mem_quad (fun _ ↦ hyBL') (fun h ↦ absurd rfl h) (fun _ ↦ hyBL'.trans hyLT')
          (fun _ ↦ hyBR'))
      have hpT : (xT, yT) = (xT', yT') := unique_max_eq (fun p : Fin r × Fin s ↦ p.2.1) heq
        (xT, yT) (xT', yT') (by simp) (by simp)
        (forall_mem_quad (fun _ ↦ hyLT) (fun _ ↦ hyBL.trans hyLT) (fun h ↦ absurd rfl h)
          (fun _ ↦ hyRT))
        (forall_mem_quad (fun _ ↦ hyLT') (fun _ ↦ hyBL'.trans hyLT') (fun h ↦ absurd rfl h)
          (fun _ ↦ hyRT'))
      rcases Prod.mk.inj hpL with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hpR with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hpB with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hpT with ⟨rfl, rfl⟩
      rfl
    · obtain ⟨pL, pB, pT, pR, hS, hxLB, hxLT, hxBR, hxTR, hyBL, hyBR, hyLT, hyRT⟩ :=
        gp4_quad_structure S
      refine ⟨(⟨(pL.1, pB.1, pT.1, pR.1), hxLB, hxLT, hxBR, hxTR⟩,
        ⟨(pB.2, pL.2, pR.2, pT.2), hyBL, hyBR, hyLT, hyRT⟩), Subtype.ext hS.symm⟩
  rw [generalPositionPoly_coeff, Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij,
    Fintype.card_prod, card_gridSeq, card_gridSeq]

end GridCoeffFour

section GridErrataAndMain

private lemma six_mul_choose_three_nat (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih,
      show 6 * n.choose 2 = 3 * (2 * n.choose 2) by ring, two_mul_choose_two_nat]
    rcases n with _ | _ | n <;> simp; ring

private lemma twentyfour_mul_choose_four_nat (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih,
      show 24 * n.choose 3 = 4 * (6 * n.choose 3) by ring, six_mul_choose_three_nat]
    rcases n with _ | _ | _ | n <;> simp; ring

/-- Identity equating `2 * C(s, 3)` with `s * (s - 1) * (s - 2) / 3`. -/
theorem two_mul_choose_three_eq_div (s : ℕ) :
    2 * s.choose 3 = s * (s - 1) * (s - 2) / 3 := by
  rw [← six_mul_choose_three_nat s, show 6 * s.choose 3 = 3 * (2 * s.choose 3) by ring,
    Nat.mul_div_right _ (by decide)]

/-- Exact general position polynomial of `pathGraph 2 □ pathGraph 2`: `1 + 4 X + 6 X^2`. -/
theorem generalPositionPoly_pathGraph_boxProd_two_two :
    generalPositionPoly (pathGraph 2 □ pathGraph 2) =
      1 + 4 • Polynomial.X + 6 • Polynomial.X ^ 2 := by
  rw [generalPositionPoly_eq_one_add_linear_add_quad_add,
    generalPositionNum_pathGraph_boxProd_two_two]
  have hIcc : Finset.Icc 3 2 = ∅ := by decide
  rw [hIcc, Finset.sum_empty, add_zero]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  norm_num [Nat.choose]

/-- Exact general position polynomial of `pathGraph 2 □ pathGraph s` for `3 ≤ s`. -/
theorem generalPositionPoly_pathGraph_boxProd_two_ge_three {s : ℕ} (hs : 3 ≤ s) :
    generalPositionPoly (pathGraph 2 □ pathGraph s) =
      1 + ((2 * s : ℕ) : ℤ) • Polynomial.X + (((2 * s).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((2 * s.choose 3 : ℕ) : ℤ) • Polynomial.X ^ 3 := by
  rw [generalPositionPoly_eq_one_add_linear_add_quad_add,
    generalPositionNum_pathGraph_boxProd_two_ge_three hs]
  have hIcc : Finset.Icc 3 3 = {3} := by decide
  rw [hIcc, Finset.sum_singleton, generalPositionPoly_pathGraph_boxProd_coeff_three 2 s]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    show (2 : ℕ).choose 2 = 1 by decide, show (2 : ℕ).choose 3 = 0 by decide,
    mul_one, mul_zero, zero_mul, add_zero]

/-- Exact general position polynomial of `pathGraph r □ pathGraph 2` for `3 ≤ r`. -/
theorem generalPositionPoly_pathGraph_boxProd_ge_three_two {r : ℕ} (hr : 3 ≤ r) :
    generalPositionPoly (pathGraph r □ pathGraph 2) =
      1 + ((2 * r : ℕ) : ℤ) • Polynomial.X + (((2 * r).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((2 * r.choose 3 : ℕ) : ℤ) • Polynomial.X ^ 3 := by
  rw [generalPositionPoly_pathGraph_boxProd_comm,
    generalPositionPoly_pathGraph_boxProd_two_ge_three hr]

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two_nat n)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h; exact h

private lemma six_mul_choose_three_int (n : ℕ) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  by_cases hn : n < 2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
  · have h := congrArg (Nat.cast (R := ℤ)) (six_mul_choose_three_nat n)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at h; exact h

private lemma twelve_mul_grid_factor_nat (n : ℕ) :
    12 * (2 * n.choose 4 + n.choose 3) = n * (n - 1) * (n - 2) * (n - 1) := by
  rw [show 12 * (2 * n.choose 4 + n.choose 3) = 24 * n.choose 4 + 2 * (6 * n.choose 3) by ring,
    twentyfour_mul_choose_four_nat, six_mul_choose_three_nat]
  rcases n with _ | _ | _ | n <;> simp; ring

private lemma twelve_mul_grid_factor_int (n : ℕ) :
    12 * ((2 * n.choose 4 + n.choose 3 : ℕ) : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 1) := by
  by_cases hn : n < 2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
  · have h := congrArg (Nat.cast (R := ℤ)) (twelve_mul_grid_factor_nat n)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at h ⊢; exact h

/-- Closed-form polynomial identity (times `18`) for the cubic coefficient of `P_r □ P_s`. -/
theorem eighteen_mul_generalPositionPoly_pathGraph_boxProd_coeff_three (r s : ℕ) :
    18 * (generalPositionPoly (pathGraph r □ pathGraph s)).coeff 3 =
      ((r : ℤ) - 1) * (r : ℤ) * ((s : ℤ) - 1) * (s : ℤ) *
        ((r : ℤ) * (2 * (s : ℤ) - 1) - (s : ℤ) - 4) := by
  rw [generalPositionPoly_pathGraph_boxProd_coeff_three]
  push_cast
  have hsplit : 18 * (2 * (r.choose 2 : ℤ) * (s.choose 3 : ℤ) +
      2 * (s.choose 2 : ℤ) * (r.choose 3 : ℤ) + 4 * (r.choose 3 : ℤ) * (s.choose 3 : ℤ)) =
      3 * (2 * (r.choose 2 : ℤ)) * (6 * (s.choose 3 : ℤ)) +
      3 * (2 * (s.choose 2 : ℤ)) * (6 * (r.choose 3 : ℤ)) +
      2 * (6 * (r.choose 3 : ℤ)) * (6 * (s.choose 3 : ℤ)) := by ring
  rw [hsplit, two_mul_choose_two_int, two_mul_choose_two_int,
    six_mul_choose_three_int, six_mul_choose_three_int]
  ring

/-- Exact closed-form expression for the cubic coefficient of `P_r □ P_s`. -/
theorem generalPositionPoly_pathGraph_boxProd_coeff_three_eq_div (r s : ℕ) :
    (generalPositionPoly (pathGraph r □ pathGraph s)).coeff 3 =
      (((r : ℤ) - 1) * (r : ℤ) * ((s : ℤ) - 1) * (s : ℤ) *
        ((r : ℤ) * (2 * (s : ℤ) - 1) - (s : ℤ) - 4)) / 18 := by
  rw [← eighteen_mul_generalPositionPoly_pathGraph_boxProd_coeff_three,
    Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Natural-number factorization identity equating `144` times the quartic binomial product
`(2 * r.choose 4 + r.choose 3) * (2 * s.choose 4 + s.choose 3)` with
`r * s * (r - 1) * (r - 2) * (s - 1) * (s - 2) * (r - 1) * (s - 1)`. -/
theorem mul_144_repaired_coeff_four_nat (r s : ℕ) :
    144 * ((2 * r.choose 4 + r.choose 3) * (2 * s.choose 4 + s.choose 3)) =
      r * s * (r - 1) * (r - 2) * (s - 1) * (s - 2) * (r - 1) * (s - 1) := by
  rw [show 144 * ((2 * r.choose 4 + r.choose 3) * (2 * s.choose 4 + s.choose 3)) =
      (12 * (2 * r.choose 4 + r.choose 3)) * (12 * (2 * s.choose 4 + s.choose 3)) by ring,
    twelve_mul_grid_factor_nat, twelve_mul_grid_factor_nat]
  ring

/-- Closed-form integer-division formula for the quartic coefficient of
`generalPositionPoly (pathGraph r □ pathGraph s)`. -/
theorem generalPositionPoly_pathGraph_boxProd_coeff_four_eq_div (r s : ℕ) :
    (generalPositionPoly (pathGraph r □ pathGraph s)).coeff 4 =
      ((r : ℤ) * (s : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) *
        ((s : ℤ) - 1) * ((s : ℤ) - 2) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) / 144 := by
  have h144 : 144 * (generalPositionPoly (pathGraph r □ pathGraph s)).coeff 4 =
      (r : ℤ) * (s : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) *
        ((s : ℤ) - 1) * ((s : ℤ) - 2) * ((r : ℤ) - 1) * ((s : ℤ) - 1) := by
    rw [generalPositionPoly_pathGraph_boxProd_coeff_four,
      show (144 : ℤ) * ((2 * r.choose 4 + r.choose 3) * (2 * s.choose 4 + s.choose 3) : ℕ) =
        (12 * ((2 * r.choose 4 + r.choose 3 : ℕ) : ℤ)) *
        (12 * ((2 * s.choose 4 + s.choose 3 : ℕ) : ℤ)) by push_cast; ring,
      twelve_mul_grid_factor_int, twelve_mul_grid_factor_int]
    ring
  rw [← h144, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Exact count of `4`-element general position sets in `pathGraph 4 □ pathGraph 3`, equal to
`6`. -/
theorem generalPositionPoly_pathGraph_boxProd_four_three_coeff_four :
    (generalPositionPoly (pathGraph 4 □ pathGraph 3)).coeff 4 = 6 := by
  rw [generalPositionPoly_pathGraph_boxProd_coeff_four]; norm_num [Nat.choose]

/-- At `(r, s) = (4, 3)`, the degree-`4` quotient with last factor `r * (s - 3) - s + 7` equals
`4`, whereas the quartic coefficient of `generalPositionPoly (pathGraph 4 □ pathGraph 3)` is
`6`. -/
theorem grid_paper_leading_coeff_four_three_ne :
    (4 * 3 * (4 - 1) * (4 - 2) * (3 - 1) * (3 - 2) * (4 * (3 - 3) - 3 + 7 : ℤ)) / 144 ≠
      (generalPositionPoly (pathGraph 4 □ pathGraph 3)).coeff 4 := by
  rw [generalPositionPoly_pathGraph_boxProd_four_three_coeff_four]; norm_num

/-- Exact count of `4`-element general position sets in `pathGraph 4 □ pathGraph 4`, equal to
`36`. -/
theorem generalPositionPoly_pathGraph_boxProd_four_four_coeff_four :
    (generalPositionPoly (pathGraph 4 □ pathGraph 4)).coeff 4 = 36 := by
  rw [generalPositionPoly_pathGraph_boxProd_coeff_four]; norm_num [Nat.choose]

/-- At `(r, s) = (4, 4)`, the degree-`4` quotient with last factor `r * (s - 3) - s + 7` equals
`28`, whereas the quartic coefficient of `generalPositionPoly (pathGraph 4 □ pathGraph 4)` is
`36`. -/
theorem grid_paper_leading_coeff_four_four_ne :
    (4 * 4 * (4 - 1) * (4 - 2) * (4 - 1) * (4 - 2) * (4 * (4 - 3) - 4 + 7 : ℤ)) / 144 ≠
      (generalPositionPoly (pathGraph 4 □ pathGraph 4)).coeff 4 := by
  rw [generalPositionPoly_pathGraph_boxProd_four_four_coeff_four]; norm_num

/-- Inequality showing that `generalPositionPoly (pathGraph 4 □ pathGraph 3)` differs from the
degree-`4` polynomial with quartic factor `4 * (3 - 3) - 3 + 7`. -/
theorem not_thm_grids_large_four_three :
    generalPositionPoly (pathGraph 4 □ pathGraph 3) ≠
      ((4 * 3 * (4 - 1) * (4 - 2) * (3 - 1) * (3 - 2) *
          (4 * (3 - 3) - 3 + 7 : ℤ)) / 144) • Polynomial.X ^ 4 +
        ((((4 : ℤ) - 1) * 4 * (3 - 1) * 3 * (4 * (2 * 3 - 1) - 3 - 4)) / 18) •
          Polynomial.X ^ 3 +
        (((4 * 3).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((4 * 3 : ℕ) : ℤ) • Polynomial.X + 1 := by
  intro h; have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 4) h
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one, smul_eq_mul,
    generalPositionPoly_pathGraph_boxProd_four_three_coeff_four] at hc
  norm_num at hc

/-- Inequality showing that `generalPositionPoly (pathGraph 4 □ pathGraph 4)` differs from the
degree-`4` polynomial with quartic factor `4 * (4 - 3) - 4 + 7`. -/
theorem not_thm_grids_large_four_four :
    generalPositionPoly (pathGraph 4 □ pathGraph 4) ≠
      ((4 * 4 * (4 - 1) * (4 - 2) * (4 - 1) * (4 - 2) *
          (4 * (4 - 3) - 4 + 7 : ℤ)) / 144) • Polynomial.X ^ 4 +
        ((((4 : ℤ) - 1) * 4 * (4 - 1) * 4 * (4 * (2 * 4 - 1) - 4 - 4)) / 18) •
          Polynomial.X ^ 3 +
        (((4 * 4).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((4 * 4 : ℕ) : ℤ) • Polynomial.X + 1 := by
  intro h; have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 4) h
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one, smul_eq_mul,
    generalPositionPoly_pathGraph_boxProd_four_four_coeff_four] at hc
  norm_num at hc

/-- Binomial expansion of `generalPositionPoly (pathGraph r □ pathGraph s)` for `3 ≤ r` and
`3 ≤ s`. -/
theorem generalPositionPoly_pathGraph_boxProd_ge_three_choose {r s : ℕ}
    (hr : 3 ≤ r) (hs : 3 ≤ s) :
    generalPositionPoly (pathGraph r □ pathGraph s) =
      1 + ((r * s : ℕ) : ℤ) • Polynomial.X +
        (((r * s).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((2 * r.choose 2 * s.choose 3 + 2 * s.choose 2 * r.choose 3 +
          4 * r.choose 3 * s.choose 3 : ℕ) : ℤ) • Polynomial.X ^ 3 +
        (((2 * r.choose 4 + r.choose 3) * (2 * s.choose 4 + s.choose 3) : ℕ) : ℤ) •
          Polynomial.X ^ 4 := by
  rw [generalPositionPoly_eq_one_add_linear_add_quad_add,
    generalPositionNum_pathGraph_boxProd_ge_three hr hs]
  have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide),
    generalPositionPoly_pathGraph_boxProd_coeff_three,
    generalPositionPoly_pathGraph_boxProd_coeff_four]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring

/-- Closed-form general position polynomial of `pathGraph r □ pathGraph s` for `3 ≤ r` and
`3 ≤ s`, with quartic factor `(r - 1) * (s - 1)`. -/
theorem generalPositionPoly_pathGraph_boxProd_ge_three {r s : ℕ}
    (hr : 3 ≤ r) (hs : 3 ≤ s) :
    generalPositionPoly (pathGraph r □ pathGraph s) =
      1 + ((r * s : ℕ) : ℤ) • Polynomial.X +
        (((r * s).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((((r : ℤ) - 1) * (r : ℤ) * ((s : ℤ) - 1) * (s : ℤ) *
          ((r : ℤ) * (2 * (s : ℤ) - 1) - (s : ℤ) - 4)) / 18) • Polynomial.X ^ 3 +
        (((r : ℤ) * (s : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) *
          ((s : ℤ) - 1) * ((s : ℤ) - 2) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) / 144) •
          Polynomial.X ^ 4 := by
  rw [generalPositionPoly_eq_one_add_linear_add_quad_add,
    generalPositionNum_pathGraph_boxProd_ge_three hr hs]
  have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide),
    generalPositionPoly_pathGraph_boxProd_coeff_three_eq_div,
    generalPositionPoly_pathGraph_boxProd_coeff_four_eq_div]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring

end GridErrataAndMain

end Papers.arxiv_2401_05696
