module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexPolygonGeometry
public import Papers.arxiv_2410_12083.Defs

import Mathlib.Analysis.Convex.Combination

/-!
# Algebraic Empty Edge-Collar Triangles for Convex Faces and Shrunk Quadrilaterals

Provides the elementary barycentric and half-plane separation lemmas needed for recursive
edge-collar insertion in 1-planar RAC cubic Bézier drawings:

* `openTriangle`, `openTriangle_subset_closedTriangle`, `mem_closedTriangle_iff`: open and closed
  triangle barycentric characterizations.
* `collar_triangle_shrink`: shrinking the apex `c` of a positively oriented triangle `(a, b, c)`
  to `c' = (1/4) • a + (1/4) • b + (1/2) • c` forces `closedTriangle a b c' \ segment ℝ a b`
  strictly inside `openTriangle a b c`.
* `openTriangle_subset_polyOpen_of_strictConvex`: any triangle formed by a directed edge and a
  non-incident vertex of a strictly convex CCW polygon lies inside `polyOpen`.
* `quad_four_empty_collars`: for a strictly convex CCW quadrilateral `B E A F` with diagonal
  intersection `X` and `δ ∈ (0, 1)`, the four open side-collar triangles
  `openTriangle B E E_δ`, `openTriangle E A E_δ`, `openTriangle A F F_δ`, and
  `openTriangle F B F_δ` are positively oriented and completely disjoint from both the shrunk
  inner quadrilateral `closedQuad B E_δ A F_δ` and the straight diagonal `segment ℝ E F`.
-/

public section

open SimpleGraph Complex Set EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2410_12083

section CollarTriangles

/-- Open triangle with strictly positive barycentric coordinates on `(a, b, c)`. -/
@[expose] def openTriangle (a b c : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    p = α • a + β • b + γ • c}

/-- Every point of `openTriangle a b c` lies in `closedTriangle a b c`. -/
theorem openTriangle_subset_closedTriangle (a b c : EuclideanSpace ℝ (Fin 2)) :
    openTriangle a b c ⊆ closedTriangle a b c := by
  rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have ha : a ∈ closedTriangle a b c := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ closedTriangle a b c := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ closedTriangle a b c := subset_convexHull ℝ _ (by simp)
  have hab_pos : 0 < α + β := by linarith
  have hab_mem : (α / (α + β)) • a + (β / (α + β)) • b ∈ closedTriangle a b c :=
    convex_convexHull ℝ _ ha hb (div_nonneg hα.le hab_pos.le) (div_nonneg hβ.le hab_pos.le)
      (by field_simp [hab_pos.ne'])
  have hmem := convex_convexHull ℝ _ hab_mem hc hab_pos.le hγ.le hsum
  have heq : (α + β) • ((α / (α + β)) • a + (β / (α + β)) • b) + γ • c =
      α • a + β • b + γ • c := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
      mul_div_cancel₀ _ hab_pos.ne']
  rwa [heq] at hmem

/-- **Closed Triangle Membership via Barycentric Coordinates**: a point lies in `closedTriangle`
iff it is a nonnegative convex combination of `a, b, c`. -/
theorem mem_closedTriangle_iff {a b c p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedTriangle a b c ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • a + β • b + γ • c := by
  constructor
  · intro hp
    have hsub : closedTriangle a b c ⊆
        {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          q = α • a + β • b + γ • c} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      · rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs1, rfl⟩ y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs2, rfl⟩
          u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂, by positivity, by positivity,
          by positivity, by nlinarith, ?_⟩
        module
    exact hsub hp
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have ha : a ∈ closedTriangle a b c := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ closedTriangle a b c := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ closedTriangle a b c := subset_convexHull ℝ _ (by simp)
    by_cases hab0 : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      simpa [hα0, hβ0, hγ1] using hc
    · have hab_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hab0)
      have hab_mem : (α / (α + β)) • a + (β / (α + β)) • b ∈ closedTriangle a b c :=
        convex_convexHull ℝ _ ha hb (div_nonneg hα hab_pos.le) (div_nonneg hβ hab_pos.le)
          (by field_simp [hab_pos.ne'])
      have hmem := convex_convexHull ℝ _ hab_mem hc hab_pos.le hγ hsum
      have heq : (α + β) • ((α / (α + β)) • a + (β / (α + β)) • b) + γ • c =
          α • a + β • b + γ • c := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
          mul_div_cancel₀ _ hab_pos.ne']
      rwa [heq] at hmem

/-- **Collar Triangle Shrink Lemma**: replacing the apex `c` of a non-degenerate triangle
`(a, b, c)` by `c' = (1/4) • a + (1/4) • b + (1/2) • c` yields a triangle `(a, b, c')` with
the same orientation such that `closedTriangle a b c' \ segment ℝ a b ⊆ openTriangle a b c`. -/
theorem collar_triangle_shrink {a b c : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < planarCross (b - a) (c - a)) :
    let c' : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • a + (1 / 4 : ℝ) • b + (1 / 2 : ℝ) • c
    0 < planarCross (b - a) (c' - a) ∧
    closedTriangle a b c' ⊆ closedTriangle a b c ∧
    ∀ p ∈ closedTriangle a b c', p ∉ segment ℝ a b → p ∈ openTriangle a b c := by
  intro c'
  have hc'_sub : c' - a = (1 / 4 : ℝ) • (b - a) + (1 / 2 : ℝ) • (c - a) := by
    dsimp only [c']
    apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hcr_pos : 0 < planarCross (b - a) (c' - a) := by
    rw [hc'_sub, planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
      planarCross_self, mul_zero, zero_add]
    linarith
  have hsub : closedTriangle a b c' ⊆ closedTriangle a b c := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact mem_closedTriangle_iff.mpr ⟨1 / 4, 1 / 4, 1 / 2, by norm_num, by norm_num,
        by norm_num, by norm_num, rfl⟩
  refine ⟨hcr_pos, hsub, fun p hp hp_not_seg ↦ ?_⟩
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := mem_closedTriangle_iff.mp hp
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ fun h0 ↦ hp_not_seg ?_
    refine ⟨α, β, hα, hβ, by linarith, ?_⟩
    rw [← h0, zero_smul, add_zero]
  refine ⟨α + γ / 4, β + γ / 4, γ / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
  dsimp only [c']
  apply mkPt_ext <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- For any counterclockwise strictly convex polygon `L` and any vertex `v` of `L` outside a
directed edge `(u, w)` of `L`, `openTriangle` on `(ν u, ν w, ν v)` maps into `polyOpen ν L`. -/
theorem openTriangle_subset_polyOpen_of_strictConvex {V : Type*} {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {i j : Fin L.length}
    (hji : j ≠ i) (hjn : j.val ≠ (i.val + 1) % L.length) :
    let hpos : 0 < L.length := by have := hL.1; omega
    let a := mkPt (ν L[i.val]).re (ν L[i.val]).im
    let b := mkPt (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos))).re
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos))).im
    let c := mkPt (ν L[j.val]).re (ν L[j.val]).im
    0 < planarCross (b - a) (c - a) ∧
    ∀ p ∈ openTriangle a b c, planarToComplex p ∈ polyOpen ν L := by
  intro hpos a b c
  have hcr_pos : 0 < planarCross (b - a) (c - a) := by
    have h := hL.2.2 i j hji hjn
    rw [planarCross_def]
    simp only [a, b, c, PiLp.sub_apply, mkPt_zero, mkPt_one]
    simpa only [cross2D_def, Complex.sub_re, Complex.sub_im] using h
  refine ⟨hcr_pos, fun p hp k ↦ ?_⟩
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have hpt : planarToComplex (α • a + β • b + γ • c) =
      α • ν L[i.val] + β • ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos)) +
        γ • ν L[j.val] := by
    apply Complex.ext <;> simp [a, b, c, Complex.real_smul]
  rw [hpt]
  have hsub : (α • ν L[i.val] + β • ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos)) +
      γ • ν L[j.val]) - ν L[k.val] =
      α • (ν L[i.val] - ν L[k.val]) +
      β • (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos)) - ν L[k.val]) +
      γ • (ν L[j.val] - ν L[k.val]) := by
    have h1 : ν L[k.val] = (α + β + γ) • ν L[k.val] := by rw [hsum, one_smul]
    rw [add_smul, add_smul] at h1
    calc α • ν L[i.val] + β • ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos)) +
          γ • ν L[j.val] - ν L[k.val]
        = (α • ν L[i.val] + β • ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos)) +
            γ • ν L[j.val]) -
          (α • ν L[k.val] + β • ν L[k.val] + γ • ν L[k.val]) := by rw [← h1]
      _ = _ := by simp only [smul_sub]; abel
  rw [hsub, cross2D_add_right, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
    cross2D_smul_right]
  have hi_cl := hL.vertex_mem_polyClosed i k
  have hi1_cl := hL.vertex_mem_polyClosed ⟨(i.val + 1) % L.length, Nat.mod_lt _ hpos⟩ k
  have hj_cl := hL.vertex_mem_polyClosed j k
  by_cases hjk : j ≠ k ∧ j.val ≠ (k.val + 1) % L.length
  · have hpos_j := hL.2.2 k j hjk.1 hjk.2
    nlinarith
  · by_cases hik : i ≠ k ∧ i.val ≠ (k.val + 1) % L.length
    · have hpos_i := hL.2.2 k i hik.1 hik.2
      nlinarith
    · have hi1_ne_k : (⟨(i.val + 1) % L.length, Nat.mod_lt _ hpos⟩ : Fin L.length) ≠ k := by
        intro hEq
        have hk_eq : k.val = (i.val + 1) % L.length := (congrArg Fin.val hEq).symm
        push Not at hjk hik
        have hi_ok : i.val = (k.val + 1) % L.length := hik (fun h ↦ by
          have : i.val = (i.val + 1) % L.length := (congrArg Fin.val h).trans hk_eq
          have h3 := hL.1; have hi' := i.isLt
          by_cases hlt : i.val + 1 < L.length
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [show i.val + 1 = L.length by omega, Nat.mod_self] at this; omega)
        have hlen3 := hL.1; have hi' := i.isLt
        rw [hk_eq, Nat.mod_add_mod] at hi_ok
        by_cases h2lt : i.val + 2 < L.length
        · rw [Nat.mod_eq_of_lt h2lt] at hi_ok; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hi_ok; omega
      have hi1_ne_k1 : (i.val + 1) % L.length ≠ (k.val + 1) % L.length := by
        intro hEq
        have hik_eq : i = k := Fin.ext (by
          have hi' := i.isLt; have hk' := k.isLt
          by_cases h1 : i.val + 1 < L.length <;> by_cases h2 : k.val + 1 < L.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq; omega
          · rw [Nat.mod_eq_of_lt h1, show k.val + 1 = L.length by omega, Nat.mod_self] at hEq
            omega
          · rw [show i.val + 1 = L.length by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hEq
            omega
          · omega)
        subst hik_eq
        push Not at hjk
        exact hjn (hjk hji)
      have hpos_i1 := hL.2.2 k ⟨(i.val + 1) % L.length, Nat.mod_lt _ hpos⟩ hi1_ne_k hi1_ne_k1
      nlinarith

private lemma planarCross_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = -planarCross v u := by
  rw [planarCross_def, planarCross_def]; ring

private lemma planarCross_neg_left (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (-u) v = -planarCross u v := by
  rw [planarCross_def, planarCross_def]; simp; ring

/-- Half-plane disjointness: if `planarCross u (· - p₀) ≤ 0` on `S`, while on `(a, b, c)` it is
nonnegative on all three vertices and strictly positive on at least one, then `openTriangle a b c`
is disjoint from `S`. -/
private lemma disjoint_openTriangle_of_sep {a b c u p₀ : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ p ∈ S, planarCross u (p - p₀) ≤ 0)
    (ha : 0 ≤ planarCross u (a - p₀)) (hb : 0 ≤ planarCross u (b - p₀))
    (hc : 0 ≤ planarCross u (c - p₀))
    (hpos : 0 < planarCross u (a - p₀) ∨ 0 < planarCross u (b - p₀) ∨
      0 < planarCross u (c - p₀)) :
    Disjoint (openTriangle a b c) S := by
  rw [Set.disjoint_left]
  rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ hpS
  have hle := hS _ hpS
  have hα' : α = 1 - β - γ := by linarith
  have hsub : α • a + β • b + γ • c - p₀ =
      α • (a - p₀) + β • (b - p₀) + γ • (c - p₀) := by
    rw [hα']; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hsub, planarCross_add_right, planarCross_add_right, planarCross_smul_right,
    planarCross_smul_right, planarCross_smul_right] at hle
  rcases hpos with h | h | h <;> nlinarith

private lemma planarCross_le_zero_on_closedQuad {q₁ q₂ q₃ q₄ u p₀ : EuclideanSpace ℝ (Fin 2)}
    (h1 : planarCross u (q₁ - p₀) ≤ 0) (h2 : planarCross u (q₂ - p₀) ≤ 0)
    (h3 : planarCross u (q₃ - p₀) ≤ 0) (h4 : planarCross u (q₄ - p₀) ≤ 0) :
    ∀ p ∈ closedQuad q₁ q₂ q₃ q₄, planarCross u (p - p₀) ≤ 0 := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | planarCross u (p - p₀) ≤ 0} := by
    intro x hx y hy r s hr hs hrs
    have hx' : planarCross u (x - p₀) ≤ 0 := hx
    have hy' : planarCross u (y - p₀) ≤ 0 := hy
    change planarCross u (r • x + s • y - p₀) ≤ 0
    have hr' : r = 1 - s := by linarith
    have hsub : r • x + s • y - p₀ = r • (x - p₀) + s • (y - p₀) := by
      rw [hr']; apply mkPt_ext <;>
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [hsub, planarCross_add_right, planarCross_smul_right, planarCross_smul_right]
    nlinarith
  exact convexHull_min (fun q hq ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption) hconv

private lemma planarCross_zero_on_segment {E F : EuclideanSpace ℝ (Fin 2)} :
    ∀ p ∈ segment ℝ E F, planarCross (F - E) (p - E) = 0 := by
  rintro p ⟨r, s, _, _, hrs, rfl⟩
  have hr' : r = 1 - s := by linarith
  have hsub : r • E + s • F - E = s • (F - E) := by
    rw [hr']; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hsub, planarCross_smul_right, planarCross_self, mul_zero]

/-- **Four Empty Side-Collar Triangles of a Shrunk Strictly Convex Quad**:
given a strictly convex CCW quad `B E A F`, its diagonal intersection
`X ∈ openSegment ℝ B A ∩ openSegment ℝ E F`, and any `δ ∈ (0, 1)` with
`E_δ = (1 - δ) • X + δ • E` and `F_δ = (1 - δ) • X + δ • F`, the four open side-collar triangles
`openTriangle B E E_δ`, `openTriangle E A E_δ`, `openTriangle A F F_δ`, and
`openTriangle F B F_δ` are each positively oriented and completely disjoint from both
`closedQuad B E_δ A F_δ` and `segment ℝ E F`. -/
theorem quad_four_empty_collars {B E A F X : EuclideanSpace ℝ (Fin 2)}
    (hQ : IsStrictConvexQuad B E A F)
    (hX_BA : X ∈ openSegment ℝ B A) (hX_EF : X ∈ openSegment ℝ E F)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let E_δ := (1 - δ) • X + δ • E
    let F_δ := (1 - δ) • X + δ • F
    let Q_δ := closedQuad B E_δ A F_δ
    (0 < planarCross (E - B) (E_δ - B) ∧
      Disjoint (openTriangle B E E_δ) Q_δ ∧ Disjoint (openTriangle B E E_δ) (segment ℝ E F)) ∧
    (0 < planarCross (A - E) (E_δ - E) ∧
      Disjoint (openTriangle E A E_δ) Q_δ ∧ Disjoint (openTriangle E A E_δ) (segment ℝ E F)) ∧
    (0 < planarCross (F - A) (F_δ - A) ∧
      Disjoint (openTriangle A F F_δ) Q_δ ∧ Disjoint (openTriangle A F F_δ) (segment ℝ E F)) ∧
    (0 < planarCross (B - F) (F_δ - F) ∧
      Disjoint (openTriangle F B F_δ) Q_δ ∧ Disjoint (openTriangle F B F_δ) (segment ℝ E F)) := by
  intro E_δ F_δ Q_δ
  rcases hX_BA with ⟨a₁, b₁, ha₁, hb₁, hab₁, hX_eq1⟩
  rcases hX_EF with ⟨a₂, b₂, ha₂, hb₂, hab₂, hX_eq2⟩
  have hBEA : 0 < planarCross (E - B) (A - B) := by
    have := hQ.1
    rw [show A - B = (A - E) + (E - B) by abel, planarCross_add_right, planarCross_self,
      add_zero]; exact this
  have hEAF : 0 < planarCross (A - E) (F - E) := by
    have := hQ.2.1
    rw [show F - E = (F - A) + (A - E) by abel, planarCross_add_right, planarCross_self,
      add_zero]; exact this
  have hAFB : 0 < planarCross (F - A) (B - A) := by
    have := hQ.2.2.1
    rw [show B - A = (B - F) + (F - A) by abel, planarCross_add_right, planarCross_self,
      add_zero]; exact this
  have hFBE : 0 < planarCross (B - F) (E - F) := by
    have := hQ.2.2.2
    rw [show E - F = (E - B) + (B - F) by abel, planarCross_add_right, planarCross_self,
      add_zero]; exact this
  have ha1_eq : a₁ = 1 - b₁ := by linarith
  have hb1_eq : b₁ = 1 - a₁ := by linarith
  have ha2_eq : a₂ = 1 - b₂ := by linarith
  have hb2_eq : b₂ = 1 - a₂ := by linarith
  have hXB : X - B = b₁ • (A - B) := by
    rw [← hX_eq1, ha1_eq]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hXA : X - A = a₁ • (B - A) := by
    rw [← hX_eq1, hb1_eq]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hXE : X - E = b₂ • (F - E) := by
    rw [← hX_eq2, ha2_eq]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hXF : X - F = a₂ • (E - F) := by
    rw [← hX_eq2, hb2_eq]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hδ0 : 0 < δ := hδ.1
  have hEδB_eq : E_δ - B = (1 - δ) • (X - B) + δ • (E - B) := by
    dsimp only [E_δ]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hFδB_eq : F_δ - B = (1 - δ) • (X - B) + δ • (F - B) := by
    dsimp only [F_δ]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hEδA_eq : E_δ - A = (1 - δ) • (X - A) + δ • (E - A) := by
    dsimp only [E_δ]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hFδA_eq : F_δ - A = (1 - δ) • (X - A) + δ • (F - A) := by
    dsimp only [F_δ]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hEδE_eq : E_δ - E = (1 - δ) • (X - E) := by
    dsimp only [E_δ]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hFδF_eq : F_δ - F = (1 - δ) • (X - F) := by
    dsimp only [F_δ]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hFδE_eq : F_δ - E = (1 - δ) • (X - E) + δ • (F - E) := by
    dsimp only [F_δ]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hcr_B_E_X : 0 < planarCross (E - B) (X - B) := by
    rw [hXB, planarCross_smul_right]; exact mul_pos hb₁ hBEA
  have hcr_E_A_X : 0 < planarCross (A - E) (X - E) := by
    rw [hXE, planarCross_smul_right]; exact mul_pos hb₂ hEAF
  have hcr_A_F_X : 0 < planarCross (F - A) (X - A) := by
    rw [hXA, planarCross_smul_right]; exact mul_pos ha₁ hAFB
  have hcr_F_B_X : 0 < planarCross (B - F) (X - F) := by
    rw [hXF, planarCross_smul_right]; exact mul_pos ha₂ hFBE
  have hBEδ_E : 0 < planarCross (E - B) (E_δ - B) := by
    rw [hEδB_eq, planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
      planarCross_self, mul_zero, add_zero]; exact mul_pos h1δ hcr_B_E_X
  have hEAδ_E : 0 < planarCross (A - E) (E_δ - E) := by
    rw [hEδE_eq, planarCross_smul_right]; exact mul_pos h1δ hcr_E_A_X
  have hAFδ_F : 0 < planarCross (F - A) (F_δ - A) := by
    rw [hFδA_eq, planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
      planarCross_self, mul_zero, add_zero]; exact mul_pos h1δ hcr_A_F_X
  have hFBδ_F : 0 < planarCross (B - F) (F_δ - F) := by
    rw [hFδF_eq, planarCross_smul_right]; exact mul_pos h1δ hcr_F_B_X
  have hB_side_EF : 0 < planarCross (F - E) (B - E) := by
    have : planarCross (F - E) (B - E) = planarCross (B - F) (E - F) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [this]; exact hFBE
  have hA_side_EF : 0 < planarCross (E - F) (A - E) := by
    rw [show E - F = -(F - E) by abel, planarCross_neg_left, planarCross_skew, neg_neg]
    exact hEAF
  have hEδ_EF : planarCross (F - E) (E_δ - E) = 0 := by
    rw [hEδE_eq, hXE, planarCross_smul_right, planarCross_smul_right, planarCross_self, mul_zero,
      mul_zero]
  have hFδ_EF : planarCross (F - E) (F_δ - E) = 0 := by
    rw [hFδE_eq, hXE, planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
      planarCross_smul_right, planarCross_self, mul_zero, mul_zero, mul_zero, add_zero]
  have hEF_cross : 0 < planarCross (E - B) (F - B) := by
    have : planarCross (E - B) (F - B) = planarCross (B - F) (E - F) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [this]; exact hFBE
  have hXB_F : 0 < planarCross (X - B) (F - B) := by
    have : planarCross (A - B) (F - B) = planarCross (F - A) (B - A) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [hXB, planarCross_smul_left, this]; exact mul_pos hb₁ hAFB
  have hEδ_Fδ_B : 0 < planarCross (E_δ - B) (F_δ - B) := by
    rw [hEδB_eq, hFδB_eq, planarCross_add_left, planarCross_add_right, planarCross_add_right,
      planarCross_smul_left, planarCross_smul_right, planarCross_self,
      planarCross_smul_left, planarCross_smul_right,
      planarCross_smul_left, planarCross_smul_right,
      planarCross_smul_left, planarCross_smul_right]
    have h12 : 0 < (1 - δ) * δ := mul_pos h1δ hδ0
    have h22 : 0 < δ * δ := mul_pos hδ0 hδ0
    have hmul1 : (1 - δ) * (δ * planarCross (X - B) (F - B)) =
        (1 - δ) * δ * planarCross (X - B) (F - B) := by ring
    have hmul2 : δ * ((1 - δ) * planarCross (E - B) (X - B)) =
        (1 - δ) * δ * planarCross (E - B) (X - B) := by ring
    have hmul3 : δ * (δ * planarCross (E - B) (F - B)) =
        δ * δ * planarCross (E - B) (F - B) := by ring
    nlinarith only [h12, h22, hmul1, hmul2, hmul3, hXB_F, hcr_B_E_X, hEF_cross]
  have hEδ_Fδ_A : planarCross (E_δ - A) (F_δ - A) < 0 := by
    have hXAF : planarCross (X - A) (F - A) < 0 := by
      rw [planarCross_skew]; linarith only [hcr_A_F_X]
    have hEAX : planarCross (E - A) (X - A) < 0 := by
      have : planarCross (E - A) (B - A) = -planarCross (E - B) (A - B) := by
        rw [planarCross_def, planarCross_def]; simp; ring
      rw [hXA, planarCross_smul_right, this]; nlinarith only [ha₁, hBEA]
    have hEAF' : planarCross (E - A) (F - A) < 0 := by
      have : planarCross (E - A) (F - A) = -planarCross (A - E) (F - E) := by
        rw [planarCross_def, planarCross_def]; simp; ring
      rw [this]; linarith only [hEAF]
    rw [hEδA_eq, hFδA_eq, planarCross_add_left, planarCross_add_right, planarCross_add_right,
      planarCross_smul_left, planarCross_smul_right, planarCross_self,
      planarCross_smul_left, planarCross_smul_right,
      planarCross_smul_left, planarCross_smul_right,
      planarCross_smul_left, planarCross_smul_right]
    have h12 : 0 < (1 - δ) * δ := mul_pos h1δ hδ0
    have h22 : 0 < δ * δ := mul_pos hδ0 hδ0
    have hmul1 : (1 - δ) * (δ * planarCross (X - A) (F - A)) =
        (1 - δ) * δ * planarCross (X - A) (F - A) := by ring
    have hmul2 : δ * ((1 - δ) * planarCross (E - A) (X - A)) =
        (1 - δ) * δ * planarCross (E - A) (X - A) := by ring
    have hmul3 : δ * (δ * planarCross (E - A) (F - A)) =
        δ * δ * planarCross (E - A) (F - A) := by ring
    nlinarith only [h12, h22, hmul1, hmul2, hmul3, hXAF, hEAX, hEAF']
  have hBEδ_A : planarCross (B - E_δ) (A - B) ≤ 0 := by
    rw [show B - E_δ = -(E_δ - B) by abel, planarCross_neg_left, hEδB_eq, planarCross_add_left,
      planarCross_smul_left, planarCross_smul_left, hXB, planarCross_smul_left, planarCross_self]
    nlinarith only [hδ0, hBEA]
  have hEδA_B : planarCross (E_δ - A) (B - A) ≤ 0 := by
    have h2 : planarCross (E - A) (B - A) = -planarCross (E - B) (A - B) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [hEδA_eq, planarCross_add_left, planarCross_smul_left, planarCross_smul_left, hXA,
      planarCross_smul_left, planarCross_self, h2]
    nlinarith only [hδ0, hBEA]
  have hAFδ_B : planarCross (A - F_δ) (B - A) ≤ 0 := by
    rw [show A - F_δ = -(F_δ - A) by abel, planarCross_neg_left, hFδA_eq, planarCross_add_left,
      planarCross_smul_left, planarCross_smul_left, hXA, planarCross_smul_left, planarCross_self]
    nlinarith only [hδ0, hAFB]
  have hFδB_A : planarCross (F_δ - B) (A - B) ≤ 0 := by
    have h2 : planarCross (F - B) (A - B) = -planarCross (F - A) (B - A) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [hFδB_eq, planarCross_add_left, planarCross_smul_left, planarCross_smul_left, hXB,
      planarCross_smul_left, planarCross_self, h2]
    nlinarith only [hδ0, hAFB]
  have h1_pos : 0 < planarCross (B - E_δ) (E - B) := by
    have : planarCross (B - E_δ) (E - B) = planarCross (E - B) (E_δ - B) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [this]; exact hBEδ_E
  have h2_pos : 0 < planarCross (E_δ - A) (E - A) := by
    have : planarCross (E_δ - A) (E - A) = planarCross (A - E) (E_δ - E) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [this]; exact hEAδ_E
  have h3_pos : 0 < planarCross (A - F_δ) (F - A) := by
    have : planarCross (A - F_δ) (F - A) = planarCross (F - A) (F_δ - A) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [this]; exact hAFδ_F
  have h4_pos : 0 < planarCross (F_δ - B) (F - B) := by
    have : planarCross (F_δ - B) (F - B) = planarCross (B - F) (F_δ - F) := by
      rw [planarCross_def, planarCross_def]; simp; ring
    rw [this]; exact hFBδ_F
  have hEF_le : ∀ p ∈ segment ℝ E F, planarCross (F - E) (p - E) ≤ 0 := fun p hp ↦
    (planarCross_zero_on_segment p hp).le
  have hFE_le : ∀ p ∈ segment ℝ E F, planarCross (E - F) (p - E) ≤ 0 := fun p hp ↦ by
    rw [show E - F = -(F - E) by abel, planarCross_neg_left, planarCross_zero_on_segment p hp,
      neg_zero]
  refine ⟨⟨hBEδ_E, ?_, ?_⟩, ⟨hEAδ_E, ?_, ?_⟩, ⟨hAFδ_F, ?_, ?_⟩, ⟨hFBδ_F, ?_, ?_⟩⟩
  · refine disjoint_openTriangle_of_sep (planarCross_le_zero_on_closedQuad
      (by rw [sub_self, planarCross_zero_right])
      (by rw [show B - E_δ = -(E_δ - B) by abel, planarCross_neg_left, planarCross_self, neg_zero])
      hBEδ_A (by rw [show B - E_δ = -(E_δ - B) by abel, planarCross_neg_left]; linarith))
      (by rw [sub_self, planarCross_zero_right]) h1_pos.le
      (by rw [show B - E_δ = -(E_δ - B) by abel, planarCross_neg_left, planarCross_self, neg_zero])
      (Or.inr (Or.inl h1_pos))
  · exact disjoint_openTriangle_of_sep hEF_le hB_side_EF.le
      (by rw [sub_self, planarCross_zero_right]) hEδ_EF.ge (Or.inl hB_side_EF)
  · refine disjoint_openTriangle_of_sep (planarCross_le_zero_on_closedQuad
      hEδA_B (by rw [planarCross_self]) (by rw [sub_self, planarCross_zero_right]) hEδ_Fδ_A.le)
      h2_pos.le (by rw [sub_self, planarCross_zero_right]) (by rw [planarCross_self])
      (Or.inl h2_pos)
  · exact disjoint_openTriangle_of_sep hFE_le (by rw [sub_self, planarCross_zero_right])
      hA_side_EF.le
      (by rw [show E - F = -(F - E) by abel, planarCross_neg_left, hEδ_EF, neg_zero])
      (Or.inr (Or.inl hA_side_EF))
  · refine disjoint_openTriangle_of_sep (planarCross_le_zero_on_closedQuad hAFδ_B
      (by rw [show A - F_δ = -(F_δ - A) by abel, planarCross_neg_left, planarCross_skew, neg_neg]
          exact hEδ_Fδ_A.le)
      (by rw [sub_self, planarCross_zero_right])
      (by rw [show A - F_δ = -(F_δ - A) by abel, planarCross_neg_left, planarCross_self, neg_zero]))
      (by rw [sub_self, planarCross_zero_right]) h3_pos.le
      (by rw [show A - F_δ = -(F_δ - A) by abel, planarCross_neg_left, planarCross_self, neg_zero])
      (Or.inr (Or.inl h3_pos))
  · exact disjoint_openTriangle_of_sep hFE_le hA_side_EF.le
      (by rw [show E - F = -(F - E) by abel, planarCross_neg_left, planarCross_self, neg_zero])
      (by rw [show E - F = -(F - E) by abel, planarCross_neg_left, hFδ_EF, neg_zero])
      (Or.inl hA_side_EF)
  · refine disjoint_openTriangle_of_sep (planarCross_le_zero_on_closedQuad
      (by rw [sub_self, planarCross_zero_right]) (by rw [planarCross_skew]; linarith)
      hFδB_A (by rw [planarCross_self]))
      h4_pos.le (by rw [sub_self, planarCross_zero_right]) (by rw [planarCross_self])
      (Or.inl h4_pos)
  · exact disjoint_openTriangle_of_sep hEF_le (by rw [planarCross_self]) hB_side_EF.le
      hFδ_EF.ge (Or.inr (Or.inl hB_side_EF))

end CollarTriangles

end Papers.arxiv_2410_12083
