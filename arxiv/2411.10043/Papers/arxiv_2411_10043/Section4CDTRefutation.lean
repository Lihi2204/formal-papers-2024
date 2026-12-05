module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10043.PolygonRegions

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4 Counterexample 4C: CDT Non-Uniqueness (`arXiv:2411.10043`)

This module formalizes an unconditional counterexample refuting the constrained Delaunay
triangulation uniqueness claim of Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`, lines 457 and 472–475) under the paper's stated
general-position hypothesis (`GeneralPosition`: distinct `x`-coordinates, distinct `y`-coordinates,
and no three collinear vertices, with no cocircularity restriction).

## Main definitions

- `sec4SquareCoords`, `sec4Square`: tilted cocircular square with vertices
  `(3, 4), (-4, 3), (-3, -4), (4, -3)` on the circle `|z| = 5`.

## Main results

- `refute_sec4_cdt_uniqueness_under_general_position`: `sec4Square` satisfies `GeneralPosition`
  yet admits two crossing valid `IsCDTTriangle` triangulations.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-- `ℕ`-indexed vertices of the tilted cocircular square `sec4Square` (`D = 1`). -/
@[expose]
def sec4SquareCoords : ℕ → ℤ × ℤ
  | 0 => (3, 4) | 1 => (-4, 3) | 2 => (-3, -4) | _ => (4, -3)

/-- Tilted square with vertices `(3, 4), (-4, 3), (-3, -4), (4, -3)` on the circle `|z| = 5`. -/
noncomputable def sec4Square : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec4SquareCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private theorem sec4Square_v (i : Fin sec4Square.numVertices) :
    sec4Square.toPolygon i = intPt 1 (sec4SquareCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec4SquareCoords k.val) i

private theorem sec4Square_rot (i : Fin sec4Square.numVertices) :
    sec4Square.toPolygon (finRotate sec4Square.numVertices i) =
      intPt 1 (sec4SquareCoords ((i.val + 1) % 4)) := by
  rw [sec4Square_v, finRotate_val_of_eq (n := sec4Square.numVertices) (m := 4) rfl]

private theorem sec4Square_chars :
    polygonRelInterior sec4Square = {z : ℂ | ∀ i : Fin sec4Square.numVertices,
      0 < cross2D (sec4Square.toPolygon i)
        (sec4Square.toPolygon (finRotate sec4Square.numVertices i)) z} ∧
    polygonRegion sec4Square = {z : ℂ | ∀ i : Fin sec4Square.numVertices,
      0 ≤ cross2D (sec4Square.toPolygon i)
        (sec4Square.toPolygon (finRotate sec4Square.numVertices i)) z} ∧
    polygonRegion sec4Square = convexHull ℝ (polygonVertices sec4Square.toPolygon) :=
  convexPolygon_relInterior_and_region sec4Square (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec4SquareCoords k.val)
      (by norm_num) (by decide))

/-- **Refutation 4C (`main.tex:457, 472-475`):** the tilted square `sec4Square` satisfies the
paper's stated Section 4 general-position hypothesis (`GeneralPosition`, `main.tex:457` — distinct
`x`-coordinates, distinct `y`-coordinates, no three collinear), yet **both** diagonal triangulations
`{(v₀, v₁, v₂), (v₀, v₂, v₃)}` and `{(v₁, v₂, v₃), (v₁, v₃, v₀)}` satisfy `IsCDTTriangle` while
their diagonals strictly cross at `0`. Thus `main.tex:475` (*"`CDT(P)` is unique"*) fails without
an explicit no-four-cocircular assumption. -/
theorem refute_sec4_cdt_uniqueness_under_general_position :
    GeneralPosition (polygonVertices sec4Square.toPolygon) ∧
    IsCDTTriangle sec4Square (intPt 1 (3, 4)) (intPt 1 (-4, 3)) (intPt 1 (-3, -4)) ∧
    IsCDTTriangle sec4Square (intPt 1 (3, 4)) (intPt 1 (-3, -4)) (intPt 1 (4, -3)) ∧
    IsCDTTriangle sec4Square (intPt 1 (-4, 3)) (intPt 1 (-3, -4)) (intPt 1 (4, -3)) ∧
    IsCDTTriangle sec4Square (intPt 1 (-4, 3)) (intPt 1 (4, -3)) (intPt 1 (3, 4)) ∧
    (0 : ℂ) ∈ openSegment ℝ (intPt 1 (3, 4)) (intPt 1 (-3, -4)) ∧
    (0 : ℂ) ∈ openSegment ℝ (intPt 1 (-4, 3)) (intPt 1 (4, -3)) ∧
    ¬ (∀ a b c : ℂ, IsCDTTriangle sec4Square a b c →
      Disjoint (openSegment ℝ a c)
        (openSegment ℝ (intPt 1 (-4, 3)) (intPt 1 (4, -3)))) := by
  have hgp : GeneralPosition (polygonVertices sec4Square.toPolygon) := by
    have h := generalPosition_of_intGeneralPositionB (D := 1)
      (v := fun k : Fin 4 ↦ sec4SquareCoords k.val) (by norm_num) (by decide)
    refine h.mono ?_
    rintro x hx; obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hiv' : iv < 4 := hiv
    rw [sec4Square_v]; exact ⟨⟨iv, hiv'⟩, rfl⟩
  have hv_mem : ∀ k : Fin 4, intPt 1 (sec4SquareCoords k.val) ∈
      polygonVertices sec4Square.toPolygon := fun k ↦
    mem_polygonVertices_iff.mpr ⟨⟨k.val, k.isLt⟩, sec4Square_v ⟨k.val, k.isLt⟩⟩
  have hv_reg : ∀ k : Fin 4, intPt 1 (sec4SquareCoords k.val) ∈ polygonRegion sec4Square :=
    fun k ↦ by
      have h := vertex_mem_region sec4Square ⟨k.val, k.isLt⟩
      rwa [sec4Square_v] at h
  have hv_dist5 : ∀ s ∈ polygonVertices sec4Square.toPolygon, dist s 0 = 5 := by
    intro s hs
    obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hs; have hiv' : iv < 4 := hiv
    rw [sec4Square_v, dist_complex_eq_sqrt]
    interval_cases iv <;>
      (simp only [sec4SquareCoords, intPt_re, intPt_im, Complex.zero_re, Complex.zero_im]
       norm_num
       rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hedge_vis : ∀ k : Fin 4,
      IsVisibleIn sec4Square (intPt 1 (sec4SquareCoords k.val))
        (intPt 1 (sec4SquareCoords ((k.val + 1) % 4))) := by
    intro k
    rw [isVisibleIn_iff]
    refine ⟨hv_reg k, hv_reg ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩,
      Or.inr ⟨⟨k.val, k.isLt⟩, ?_⟩⟩
    left; exact ⟨(sec4Square_v ⟨k.val, k.isLt⟩).symm, (sec4Square_rot ⟨k.val, k.isLt⟩).symm⟩
  have hvis_symm : ∀ a b : ℂ, IsVisibleIn sec4Square a b → IsVisibleIn sec4Square b a := by
    intro a b h; rw [isVisibleIn_iff] at h ⊢
    refine ⟨h.2.1, h.1, ?_⟩
    rcases h.2.2 with hseg | ⟨i, hi⟩
    · left; rwa [openSegment_symm]
    · right; exact ⟨i, hi.symm⟩
  have hdiag02_vis : IsVisibleIn sec4Square (intPt 1 (3, 4)) (intPt 1 (-3, -4)) := by
    rw [isVisibleIn_iff]
    refine ⟨hv_reg 0, hv_reg 2, Or.inl ?_⟩
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rw [sec4Square_chars.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 4 := hiv
    rw [sec4Square_v, sec4Square_rot, cross2D_eq]
    interval_cases iv <;>
      (simp only [sec4SquareCoords, intPt_re, intPt_im, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im];
       linarith)
  have hdiag13_vis : IsVisibleIn sec4Square (intPt 1 (-4, 3)) (intPt 1 (4, -3)) := by
    rw [isVisibleIn_iff]
    refine ⟨hv_reg 1, hv_reg 3, Or.inl ?_⟩
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rw [sec4Square_chars.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 4 := hiv
    rw [sec4Square_v, sec4Square_rot, cross2D_eq]
    interval_cases iv <;>
      (simp only [sec4SquareCoords, intPt_re, intPt_im, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im];
       linarith)
  have hcdt_of : ∀ (i j k : Fin 4),
      cross2D (intPt 1 (sec4SquareCoords i.val)) (intPt 1 (sec4SquareCoords j.val))
        (intPt 1 (sec4SquareCoords k.val)) ≠ 0 →
      IsVisibleIn sec4Square (intPt 1 (sec4SquareCoords i.val))
        (intPt 1 (sec4SquareCoords j.val)) →
      IsVisibleIn sec4Square (intPt 1 (sec4SquareCoords i.val))
        (intPt 1 (sec4SquareCoords k.val)) →
      IsVisibleIn sec4Square (intPt 1 (sec4SquareCoords j.val))
        (intPt 1 (sec4SquareCoords k.val)) →
      IsCDTTriangle sec4Square (intPt 1 (sec4SquareCoords i.val))
        (intPt 1 (sec4SquareCoords j.val)) (intPt 1 (sec4SquareCoords k.val)) := by
    intro i j k hcr hij hik hjk
    rw [isCDTTriangle_iff]
    refine ⟨hv_mem i, hv_mem j, hv_mem k,
      fun hcol ↦ hcr ((cross2D_eq_zero_iff_collinear _ _ _).mpr hcol), hij, hik, hjk,
      0, 5, hv_dist5 _ (hv_mem i), hv_dist5 _ (hv_mem j), hv_dist5 _ (hv_mem k),
      fun s hs hlt _ ↦ by linarith [hv_dist5 s hs]⟩
  have hT012 : IsCDTTriangle sec4Square
      (intPt 1 (3, 4)) (intPt 1 (-4, 3)) (intPt 1 (-3, -4)) :=
    hcdt_of 0 1 2 (by rw [cross2D_eq]; simp [sec4SquareCoords]; norm_num)
      (hedge_vis 0) hdiag02_vis (hedge_vis 1)
  have h0_02 : (0 : ℂ) ∈ openSegment ℝ (intPt 1 (3, 4)) (intPt 1 (-3, -4)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Complex.ext <;> simp
  have h0_13 : (0 : ℂ) ∈ openSegment ℝ (intPt 1 (-4, 3)) (intPt 1 (4, -3)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Complex.ext <;> simp
  refine ⟨hgp, hT012, ?_, ?_, ?_, h0_02, h0_13,
    fun h ↦ Set.disjoint_left.mp (h _ _ _ hT012) h0_02 h0_13⟩
  · exact hcdt_of 0 2 3 (by rw [cross2D_eq]; simp [sec4SquareCoords]; norm_num)
      hdiag02_vis (hvis_symm _ _ (hedge_vis 3)) (hedge_vis 2)
  · exact hcdt_of 1 2 3 (by rw [cross2D_eq]; simp [sec4SquareCoords]; norm_num)
      (hedge_vis 1) hdiag13_vis (hedge_vis 2)
  · exact hcdt_of 1 3 0 (by rw [cross2D_eq]; simp [sec4SquareCoords]; norm_num)
      hdiag13_vis (hvis_symm _ _ (hedge_vis 0)) (hedge_vis 3)

end Papers.arxiv_2411_10043
