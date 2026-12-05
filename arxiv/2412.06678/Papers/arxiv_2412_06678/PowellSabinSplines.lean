module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Eddargani, Carla Manni, Hendrik
   Speleers, "Quadrature rules for splines of high smoothness on uniformly refined triangles",
   arXiv:2412.06678, https://arxiv.org/abs/2412.06678, DOI: https://doi.org/10.1090/mcom/4058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06678.SubTriangleBernstein

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Powell--Sabin Normalized Simplex Splines, Half-Triangles, and Edge-Midpoint Knot Insertion

This module formalizes the Powell--Sabin simplex splines $\mathcal{N}_{\mathrm{PS}}(i, j, k, \ell,
m, n)$ from Section 4 (`\label{sec:PS-split}`, lines 672--708, 749--798) of Eddargani, Manni, and
Speleers (`arXiv:2412.06678`) under standard Lean axioms:

1. **Powell--Sabin knot tuples and raw recurrence splines**:
   `psKnots`, `psRawSpline`, `card_filter_psKnots`, Bernstein agreement on `T.openSimplex`, and all
   three edge-midpoint knot insertion identities on `ℝ²`.
2. **Median half-triangles and single-midpoint continuous macro-element lifting**:
   `psHalfTrianglePos`, `psHalfTriangleNeg`, `IsSingleMidpoint`, `exists_piecePoly_psRawSpline`,
   `psPiecePoly`, `psSplineOnTriangle`, `psSplineFun`, two-piece polynomial structure across the
   active median line, and $C^\rho$ spline-space membership `psSplineOnTriangle_mem_psSplineSpace`.
3. **Bernstein identity and edge-midpoint knot insertion in `psSplineSpace`**:
   `psSplineOnTriangle_bernstein` and `psSplineOnTriangle_bernstein_edge`.

## Main declarations

- `Papers.arxiv_2412_06678.psKnots`, `Papers.arxiv_2412_06678.psRawSpline`,
  `Papers.arxiv_2412_06678.card_filter_psKnots`,
  `Papers.arxiv_2412_06678.IsSingleMidpoint`.
- `Papers.arxiv_2412_06678.psHalfTrianglePos`, `Papers.arxiv_2412_06678.psHalfTriangleNeg`,
  `Papers.arxiv_2412_06678.psPiecePoly`, `Papers.arxiv_2412_06678.psSplineOnTriangle`,
  `Papers.arxiv_2412_06678.psSplineFun`,
  `Papers.arxiv_2412_06678.psSplineOnTriangle_twoPiece_and_mem`,
  `Papers.arxiv_2412_06678.psSplineOnTriangle_mem_psSplineSpace`.
- `Papers.arxiv_2412_06678.psSplineOnTriangle_bernstein`,
  `Papers.arxiv_2412_06678.psSplineOnTriangle_bernstein_edge`.

## Source correspondence

- `EMS_MCOM_final.tex`, equations `\label{eq:PS-graphic}` (line 675)
  and `\label{eq:Bern-edge}` (lines 701--707), and Bernstein set (line 681).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset MeasureTheory Set

section PowellSabinSplines

/-! ### 1. Powell--Sabin Knot Tuples and Raw Recurrence Splines -/

/-- Knot tuple $\mathcal{P} = \{p_0[i], p_1[j], p_2[k], p_{0,1}[\ell], p_{1,2}[m], p_{2,0}[n]\}$ on
`T` of length `(i + j + k + ℓ + m + n - 3) + 3` (`\label{eq:PS-graphic}`, line 678). -/
noncomputable def psKnots (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ m n : ℕ) : Fin ((i + j + k + ℓ + m + n - 3) + 3) → EuclideanSpace ℝ (Fin 2) :=
  fun s ↦
    if s.val < i then T.points 0
    else if s.val < i + j then T.points 1
    else if s.val < i + j + k then T.points 2
    else if s.val < i + j + k + ℓ then edgeMidpoint T 0
    else if s.val < i + j + k + ℓ + m then edgeMidpoint T 1
    else edgeMidpoint T 2

theorem psKnots_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k ℓ m n : ℕ)
    (s : Fin ((i + j + k + ℓ + m + n - 3) + 3)) :
    psKnots T i j k ℓ m n s =
      if s.val < i then T.points 0
      else if s.val < i + j then T.points 1
      else if s.val < i + j + k then T.points 2
      else if s.val < i + j + k + ℓ then edgeMidpoint T 0
      else if s.val < i + j + k + ℓ + m then edgeMidpoint T 1
      else edgeMidpoint T 2 := by rfl

/-- Raw recurrence-normalized Powell--Sabin simplex spline
$\mathcal{N}_{\mathrm{PS}}(i, j, k, \ell, m, n)$ on `ℝ²`. -/
noncomputable def psRawSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ m n : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  normAreaSpline T (psKnots T i j k ℓ m n)

theorem psRawSpline_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k ℓ m n : ℕ) :
    psRawSpline T i j k ℓ m n = normAreaSpline T (psKnots T i j k ℓ m n) := by rfl

private lemma psNormAreaSpline_congr_deg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (K : Fin (d₂ + 3) → EuclideanSpace ℝ (Fin 2)) :
    normAreaSpline T (K ∘ finCongr (congrArg (· + 3) hd)) = normAreaSpline T K := by
  subst hd; rfl

private lemma psCard_filter_val_Ico {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun s : Fin N ↦ a ≤ s.val ∧ s.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  exact Finset.card_bij (fun s _ ↦ s.val)
    (fun s hs ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ht⟩, rfl⟩)

private lemma points_ne_edgeMidpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a b : Fin 3) : T.points a ≠ edgeMidpoint T b := fun h ↦ by
  have hb0 := congrArg (baryCoord T a) h
  simp only [baryCoord_points, ↓reduceIte, baryCoord_edgeMidpoint] at hb0
  split_ifs at hb0 <;> norm_num at hb0

private lemma edgeMidpoint_injective (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (edgeMidpoint T) := by
  intro a b hab
  by_contra hne
  have h0 := congrArg (baryCoord T 0) hab
  have h1 := congrArg (baryCoord T 1) hab
  revert hne h0 h1
  fin_cases a <;> fin_cases b <;> simp [baryCoord_edgeMidpoint]

private lemma points_pairwise_ne (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.points 0 ≠ T.points 1 ∧ T.points 0 ≠ T.points 2 ∧ T.points 1 ≠ T.points 2 :=
  ⟨T.independent.injective.ne (by decide),
   T.independent.injective.ne (by decide),
   T.independent.injective.ne (by decide)⟩

/-- Exact knot multiplicities of `psKnots T i j k ℓ m n` (`3 ≤ i + j + k + ℓ + m + n`) at the three
vertices and three edge midpoints of `T`, and `0` at any other point of `ℝ²`. -/
theorem card_filter_psKnots (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) :
    by classical exact
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = T.points 0).card = i ∧
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = T.points 1).card = j ∧
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = T.points 2).card = k ∧
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = edgeMidpoint T 0).card = ℓ ∧
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = edgeMidpoint T 1).card = m ∧
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = edgeMidpoint T 2).card = n ∧
      ∀ q, q ≠ T.points 0 → q ≠ T.points 1 → q ≠ T.points 2 →
        q ≠ edgeMidpoint T 0 → q ≠ edgeMidpoint T 1 → q ≠ edgeMidpoint T 2 →
        (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = q).card = 0 := by
  classical
  obtain ⟨hp01, hp02, hp12⟩ := points_pairwise_ne T
  have hinjM := edgeMidpoint_injective T
  have hm01 : edgeMidpoint T 0 ≠ edgeMidpoint T 1 := hinjM.ne (by decide)
  have hm02 : edgeMidpoint T 0 ≠ edgeMidpoint T 2 := hinjM.ne (by decide)
  have hm12 : edgeMidpoint T 1 ≠ edgeMidpoint T 2 := hinjM.ne (by decide)
  have hpm : ∀ a b : Fin 3, T.points a ≠ edgeMidpoint T b := points_ne_edgeMidpoint T
  set N := (i + j + k + ℓ + m + n - 3) + 3
  have hN : N = i + j + k + ℓ + m + n := by omega
  have hf0 : (Finset.univ.filter fun s : Fin N ↦ psKnots T i j k ℓ m n s = T.points 0) =
      Finset.univ.filter (fun s : Fin N ↦ 0 ≤ s.val ∧ s.val < i) := by
    ext ⟨s, hs⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, psKnots_def, zero_le]
    split_ifs <;> simp [hp01.symm, hp02.symm, (hpm 0 0).symm, (hpm 0 1).symm, (hpm 0 2).symm] <;>
      omega
  have hf1 : (Finset.univ.filter fun s : Fin N ↦ psKnots T i j k ℓ m n s = T.points 1) =
      Finset.univ.filter (fun s : Fin N ↦ i ≤ s.val ∧ s.val < i + j) := by
    ext ⟨s, hs⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, psKnots_def]
    split_ifs <;> simp [hp01, hp12.symm, (hpm 1 0).symm, (hpm 1 1).symm, (hpm 1 2).symm] <;> omega
  have hf2 : (Finset.univ.filter fun s : Fin N ↦ psKnots T i j k ℓ m n s = T.points 2) =
      Finset.univ.filter (fun s : Fin N ↦ i + j ≤ s.val ∧ s.val < i + j + k) := by
    ext ⟨s, hs⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, psKnots_def]
    split_ifs <;> simp [hp02, hp12, (hpm 2 0).symm, (hpm 2 1).symm, (hpm 2 2).symm] <;> omega
  have hf3 : (Finset.univ.filter fun s : Fin N ↦ psKnots T i j k ℓ m n s = edgeMidpoint T 0) =
      Finset.univ.filter (fun s : Fin N ↦ i + j + k ≤ s.val ∧ s.val < i + j + k + ℓ) := by
    ext ⟨s, hs⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, psKnots_def]
    split_ifs <;> simp [hpm 0 0, hpm 1 0, hpm 2 0, hm01.symm, hm02.symm] <;> omega
  have hf4 : (Finset.univ.filter fun s : Fin N ↦ psKnots T i j k ℓ m n s = edgeMidpoint T 1) =
      Finset.univ.filter
        (fun s : Fin N ↦ i + j + k + ℓ ≤ s.val ∧ s.val < i + j + k + ℓ + m) := by
    ext ⟨s, hs⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, psKnots_def]
    split_ifs <;> simp [hpm 0 1, hpm 1 1, hpm 2 1, hm01, hm12.symm] <;> omega
  have hf5 : (Finset.univ.filter fun s : Fin N ↦ psKnots T i j k ℓ m n s = edgeMidpoint T 2) =
      Finset.univ.filter (fun s : Fin N ↦ i + j + k + ℓ + m ≤ s.val ∧ s.val < N) := by
    ext ⟨s, hs⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, psKnots_def, hs, and_true]
    split_ifs <;> simp [hpm 0 2, hpm 1 2, hpm 2 2, hm02, hm12] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q h0 h1 h2 hm0 hm1 hm2 ↦ ?_⟩
  · rw [hf0, psCard_filter_val_Ico (by omega)]; omega
  · rw [hf1, psCard_filter_val_Ico (by omega)]; omega
  · rw [hf2, psCard_filter_val_Ico (by omega)]; omega
  · rw [hf3, psCard_filter_val_Ico (by omega)]; omega
  · rw [hf4, psCard_filter_val_Ico (by omega)]; omega
  · rw [hf5, psCard_filter_val_Ico le_rfl]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _; rw [psKnots_def]
    split_ifs <;>
      simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm hm0, Ne.symm hm1, Ne.symm hm2]

/-- Every knot of `psKnots T i j k ℓ m n` belongs to `T.closedSimplex`. -/
theorem psKnots_mem_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ m n : ℕ) (s : Fin ((i + j + k + ℓ + m + n - 3) + 3)) :
    psKnots T i j k ℓ m n s ∈ T.closedSimplex := by
  rw [psKnots_def]
  split_ifs
  · exact T.point_mem_closedSimplex 0
  · exact T.point_mem_closedSimplex 1
  · exact T.point_mem_closedSimplex 2
  · exact edgeMidpoint_mem_closedSimplex T 0
  · exact edgeMidpoint_mem_closedSimplex T 1
  · exact edgeMidpoint_mem_closedSimplex T 2

/-- When `ℓ = m = n = 0` and `(i, j, k) ∈ bernsteinTriples d`, `psRawSpline T i j k 0 0 0` agrees
with `bernsteinFun T i j k` on `T.openSimplex` (line 681). -/
theorem psRawSpline_bernstein_on_openSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d i j k : ℕ} (h : (i, j, k) ∈ bernsteinTriples d)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.openSimplex) :
    psRawSpline T i j k 0 0 0 x = bernsteinFun T i j k x := by
  classical
  obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp h
  dsimp only at h1 h2 h3 hsum
  obtain ⟨ci, cj, ck, _, _, _, _⟩ := card_filter_psKnots T
    (i := i) (j := j) (k := k) (ℓ := 0) (m := 0) (n := 0) (by omega)
  have hval := normAreaSpline_vertexKnots_eq_bernsteinFun T T
    (d := i + j + k + 0 + 0 + 0 - 3) (a := i) (b := j) (c := k)
    (mem_bernsteinTriples_iff.mpr ⟨h1, h2, h3, by dsimp only; omega⟩)
    (psKnots T i j k 0 0 0) ci cj ck hx
  rw [div_self (triAreaOf_pos T).ne', one_mul] at hval
  exact hval

private lemma normAreaSpline_midpoint_insertion (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} {u v w mid : EuclideanSpace ℝ (Fin 2)}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hmid : mid = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
    (hmid_u : mid ≠ u) (hmid_v : mid ≠ v) (hmid_w : mid ≠ w)
    (K K₁ K₂ : Fin (2 * r + 3) → EuclideanSpace ℝ (Fin 2))
    (cu : by classical exact (Finset.univ.filter fun s ↦ K s = u).card = r + 1)
    (cv : by classical exact (Finset.univ.filter fun s ↦ K s = v).card = r + 1)
    (cw : by classical exact (Finset.univ.filter fun s ↦ K s = w).card = 1)
    (co : ∀ q, q ≠ u → q ≠ v → q ≠ w →
      by classical exact (Finset.univ.filter fun s ↦ K s = q).card = 0)
    (c1u : by classical exact (Finset.univ.filter fun s ↦ K₁ s = u).card = r)
    (c1v : by classical exact (Finset.univ.filter fun s ↦ K₁ s = v).card = r + 1)
    (c1w : by classical exact (Finset.univ.filter fun s ↦ K₁ s = w).card = 1)
    (c1m : by classical exact (Finset.univ.filter fun s ↦ K₁ s = mid).card = 1)
    (c1o : ∀ q, q ≠ u → q ≠ v → q ≠ w → q ≠ mid →
      by classical exact (Finset.univ.filter fun s ↦ K₁ s = q).card = 0)
    (c2u : by classical exact (Finset.univ.filter fun s ↦ K₂ s = u).card = r + 1)
    (c2v : by classical exact (Finset.univ.filter fun s ↦ K₂ s = v).card = r)
    (c2w : by classical exact (Finset.univ.filter fun s ↦ K₂ s = w).card = 1)
    (c2m : by classical exact (Finset.univ.filter fun s ↦ K₂ s = mid).card = 1)
    (c2o : ∀ q, q ≠ u → q ≠ v → q ≠ w → q ≠ mid →
      by classical exact (Finset.univ.filter fun s ↦ K₂ s = q).card = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    normAreaSpline T K x =
      (1 / 2 : ℝ) * (normAreaSpline T K₁ x + normAreaSpline T K₂ x) := by
  classical
  let Au := Finset.univ.filter fun s ↦ K s = u
  let Av := Finset.univ.filter fun s ↦ K s = v
  let Aw := Finset.univ.filter fun s ↦ K s = w
  have cAu : Au.card = r + 1 := cu
  have cAv : Av.card = r + 1 := cv
  have cAw : Aw.card = 1 := cw
  have hduv : Disjoint Au Av := Finset.disjoint_filter.mpr fun _ _ a b ↦ huv (a ▸ b)
  have hduvw : Disjoint (Au ∪ Av) Aw := Finset.disjoint_left.mpr fun s hs hw' ↦ by
    rcases Finset.mem_union.mp hs with ha | hb
    · exact huw ((Finset.mem_filter.mp ha).2 ▸ (Finset.mem_filter.mp hw').2)
    · exact hvw ((Finset.mem_filter.mp hb).2 ▸ (Finset.mem_filter.mp hw').2)
  have huniv : Au ∪ Av ∪ Aw = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint hduvw, Finset.card_union_of_disjoint hduv,
        cAu, cAv, cAw, Finset.card_univ, Fintype.card_fin]; omega)
  let c : ℝ := 1 / (2 * ((r : ℝ) + 1))
  have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
  let γ : Fin (2 * r + 3) → ℝ := fun s ↦ if K s = u ∨ K s = v then c else 0
  have hγ_sum : ∀ {M : Type} [AddCommMonoid M] (f : Fin (2 * r + 3) → M),
      ∑ s, f s = ∑ s ∈ Au, f s + ∑ s ∈ Av, f s + ∑ s ∈ Aw, f s := fun f ↦ by
    rw [← huniv, Finset.sum_union hduvw, Finset.sum_union hduv]
  have hγ1 : ∑ s, γ s = 1 := by
    rw [hγ_sum γ,
      Finset.sum_congr rfl (s₁ := Au) (g := fun _ ↦ c)
        (fun s hs ↦ by simp only [γ, (Finset.mem_filter.mp hs).2, true_or, ↓reduceIte]),
      Finset.sum_congr rfl (s₁ := Av) (g := fun _ ↦ c)
        (fun s hs ↦ by simp only [γ, (Finset.mem_filter.mp hs).2, or_true, ↓reduceIte]),
      Finset.sum_congr rfl (s₁ := Aw) (g := fun _ ↦ 0)
        (fun s hs ↦ by
          have hw' := (Finset.mem_filter.mp hs).2
          simp only [γ, hw', huw.symm, hvw.symm, or_self, ↓reduceIte])]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, cAu, cAv, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    dsimp [c]; field_simp [hr1_ne]; ring
  have hγy : ∑ s, γ s • K s = mid := by
    rw [hγ_sum (fun s ↦ γ s • K s),
      Finset.sum_congr rfl (s₁ := Au) (g := fun _ ↦ c • u)
        (fun s hs ↦ by
          have hu' := (Finset.mem_filter.mp hs).2; simp only [γ, hu', true_or, ↓reduceIte]),
      Finset.sum_congr rfl (s₁ := Av) (g := fun _ ↦ c • v)
        (fun s hs ↦ by
          have hv' := (Finset.mem_filter.mp hs).2; simp only [γ, hv', or_true, ↓reduceIte]),
      Finset.sum_congr rfl (s₁ := Aw) (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun s hs ↦ by
          have hw' := (Finset.mem_filter.mp hs).2
          simp only [γ, hw', huw.symm, hvw.symm, or_self, ↓reduceIte, zero_smul])]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, cAu, cAv,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one]
    have hc_mul : ((r : ℝ) + 1) * c = 1 / 2 := by dsimp [c]; field_simp [hr1_ne]
    rw [hc_mul, hmid]
  rw [normAreaSpline_knotInsertion T K mid x γ hγ1 hγy, hγ_sum]
  have hupd_card : ∀ (s : Fin _) (q : EuclideanSpace ℝ (Fin 2)),
      (Finset.univ.filter fun t ↦ Function.update K s mid t = q).card =
        ((Finset.univ.filter fun t ↦ K t = q).erase s).card +
          (if mid = q then 1 else 0) := fun s q ↦ by
    have hsplit : (Finset.univ.filter fun t ↦ Function.update K s mid t = q) =
        ((Finset.univ.filter fun t ↦ K t = q).erase s) ∪
          (if mid = q then {s} else ∅) := by
      ext t; by_cases hts : t = s
      · subst hts; by_cases hq : mid = q <;> simp [hq]
      · by_cases hq : mid = q <;> simp [hts, hq]
    have hdisj : Disjoint ((Finset.univ.filter fun t ↦ K t = q).erase s)
        (if mid = q then {s} else ∅) := by
      by_cases hq : mid = q <;> simp [hq]
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    by_cases hq : mid = q <;> simp [hq]
  have hK_mid_empty : (Finset.univ.filter fun t ↦ K t = mid) = ∅ := by
    rw [← Finset.card_eq_zero]; exact co mid hmid_u hmid_v hmid_w
  have hs_u : ∀ s ∈ Au, normAreaSpline T (Function.update K s mid) x =
      normAreaSpline T K₁ x := fun s hs ↦ by
    have hsu : K s = u := (Finset.mem_filter.mp hs).2
    refine normAreaSpline_eq_of_card_filter_eq T _ _ (fun q ↦ ?_) x
    rw [hupd_card]
    by_cases hqu : q = u
    · subst hqu; have her := Finset.card_erase_add_one hs; rw [cAu] at her
      change (Au.erase s).card + _ = _; simp only [hmid_u, ↓reduceIte, c1u]; omega
    · by_cases hqv : q = v
      · subst hqv; rw [Finset.erase_eq_of_notMem (by simp [hsu, huv]), cv, c1v]; simp [hmid_v]
      · by_cases hqw : q = w
        · subst hqw; rw [Finset.erase_eq_of_notMem (by simp [hsu, huw]), cw, c1w]; simp [hmid_w]
        · by_cases hqm : q = mid
          · subst hqm; rw [hK_mid_empty, c1m]; simp
          · have he : (Finset.univ.filter fun t ↦ K t = q) = ∅ := by
              rw [← Finset.card_eq_zero]; exact co q hqu hqv hqw
            rw [he, c1o q hqu hqv hqw hqm]; simp [Ne.symm hqm]
  have hs_v : ∀ s ∈ Av, normAreaSpline T (Function.update K s mid) x =
      normAreaSpline T K₂ x := fun s hs ↦ by
    have hsv : K s = v := (Finset.mem_filter.mp hs).2
    refine normAreaSpline_eq_of_card_filter_eq T _ _ (fun q ↦ ?_) x
    rw [hupd_card]
    by_cases hqu : q = u
    · subst hqu; rw [Finset.erase_eq_of_notMem (by simp [hsv, huv.symm]), cu, c2u]; simp [hmid_u]
    · by_cases hqv : q = v
      · subst hqv; have her := Finset.card_erase_add_one hs; rw [cAv] at her
        change (Av.erase s).card + _ = _; simp only [hmid_v, ↓reduceIte, c2v]; omega
      · by_cases hqw : q = w
        · subst hqw; rw [Finset.erase_eq_of_notMem (by simp [hsv, hvw]), cw, c2w]; simp [hmid_w]
        · by_cases hqm : q = mid
          · subst hqm; rw [hK_mid_empty, c2m]; simp
          · have he : (Finset.univ.filter fun t ↦ K t = q) = ∅ := by
              rw [← Finset.card_eq_zero]; exact co q hqu hqv hqw
            rw [he, c2o q hqu hqv hqw hqm]; simp [Ne.symm hqm]
  rw [Finset.sum_congr rfl (s₁ := Au) (g := fun _ ↦ c * normAreaSpline T K₁ x)
        (fun s hs ↦ by
          rw [hs_u s hs]; simp only [γ, (Finset.mem_filter.mp hs).2, true_or, ↓reduceIte]),
      Finset.sum_congr rfl (s₁ := Av) (g := fun _ ↦ c * normAreaSpline T K₂ x)
        (fun s hs ↦ by
          rw [hs_v s hs]; simp only [γ, (Finset.mem_filter.mp hs).2, or_true, ↓reduceIte]),
      Finset.sum_congr rfl (s₁ := Aw) (g := fun _ ↦ 0)
        (fun s hs ↦ by
          have hw' := (Finset.mem_filter.mp hs).2
          simp only [γ, hw', huw.symm, hvw.symm, or_self, ↓reduceIte, zero_mul])]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, cAu, cAv, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  dsimp [c]; field_simp [hr1_ne]

/-- **Edge-midpoint knot insertion on `ℝ²`** for all three edges of `T`. -/
theorem psRawSpline_bernstein_edge (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    psRawSpline T 1 (r + 1) (r + 1) 0 0 0 x =
      (1 / 2 : ℝ) * (psRawSpline T 1 r (r + 1) 0 1 0 x + psRawSpline T 1 (r + 1) r 0 1 0 x) ∧
    psRawSpline T (r + 1) 1 (r + 1) 0 0 0 x =
      (1 / 2 : ℝ) * (psRawSpline T (r + 1) 1 r 0 0 1 x + psRawSpline T r 1 (r + 1) 0 0 1 x) ∧
    psRawSpline T (r + 1) (r + 1) 1 0 0 0 x =
      (1 / 2 : ℝ) * (psRawSpline T r (r + 1) 1 1 0 0 x + psRawSpline T (r + 1) r 1 1 0 0 x) := by
  classical
  obtain ⟨hp01, hp02, hp12⟩ := points_pairwise_ne T
  have hpm := points_ne_edgeMidpoint T
  have hcast : ∀ {i j k ℓ m n : ℕ} (hd : 2 * r = i + j + k + ℓ + m + n - 3),
      psRawSpline T i j k ℓ m n x =
        normAreaSpline T (psKnots T i j k ℓ m n ∘ finCongr (congrArg (· + 3) hd)) x ∧
      ∀ q, (Finset.univ.filter fun s ↦
          (psKnots T i j k ℓ m n ∘ finCongr (congrArg (· + 3) hd)) s = q).card =
        (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = q).card := by
    intro i j k ℓ m n hd
    let e := finCongr (congrArg (· + 3) hd)
    refine ⟨(congrFun (psNormAreaSpline_congr_deg T hd (psKnots T i j k ℓ m n)) x).symm, fun q ↦ ?_⟩
    exact Finset.card_bij (fun s _ ↦ e s)
      (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.comp_apply, e] using (Finset.mem_filter.mp hs).2⟩, e.apply_symm_apply s⟩)
  have hzero : ∀ {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (q : EuclideanSpace ℝ (Fin 2)),
      (q = T.points 0 → i = 0) → (q = T.points 1 → j = 0) → (q = T.points 2 → k = 0) →
      (q = edgeMidpoint T 0 → ℓ = 0) → (q = edgeMidpoint T 1 → m = 0) →
      (q = edgeMidpoint T 2 → n = 0) →
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = q).card = 0 := by
    intro i j k ℓ m n h3 q p0 p1 p2 m0 m1 m2
    obtain ⟨c0, c1, c2, c3, c4, c5, co⟩ := card_filter_psKnots T h3
    rcases eq_or_ne q (T.points 0) with rfl | n0; · rw [c0, p0 rfl]
    rcases eq_or_ne q (T.points 1) with rfl | n1; · rw [c1, p1 rfl]
    rcases eq_or_ne q (T.points 2) with rfl | n2; · rw [c2, p2 rfl]
    rcases eq_or_ne q (edgeMidpoint T 0) with rfl | nm0; · rw [c3, m0 rfl]
    rcases eq_or_ne q (edgeMidpoint T 1) with rfl | nm1; · rw [c4, m1 rfl]
    rcases eq_or_ne q (edgeMidpoint T 2) with rfl | nm2; · rw [c5, m2 rfl]
    exact co q n0 n1 n2 nm0 nm1 nm2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e0, c0⟩ := hcast (i := 1) (j := r + 1) (k := r + 1) (ℓ := 0) (m := 0) (n := 0)
      (by omega)
    obtain ⟨e1, c1⟩ := hcast (i := 1) (j := r) (k := r + 1) (ℓ := 0) (m := 1) (n := 0) (by omega)
    obtain ⟨e2, c2⟩ := hcast (i := 1) (j := r + 1) (k := r) (ℓ := 0) (m := 1) (n := 0) (by omega)
    obtain ⟨a0, a1, a2, _, _, _, _⟩ := card_filter_psKnots T
      (i := 1) (j := r + 1) (k := r + 1) (ℓ := 0) (m := 0) (n := 0) (by omega)
    obtain ⟨b0, b1, b2, _, b4, _, _⟩ := card_filter_psKnots T
      (i := 1) (j := r) (k := r + 1) (ℓ := 0) (m := 1) (n := 0) (by omega)
    obtain ⟨d0, d1, d2, _, d4, _, _⟩ := card_filter_psKnots T
      (i := 1) (j := r + 1) (k := r) (ℓ := 0) (m := 1) (n := 0) (by omega)
    rw [e0, e1, e2]
    exact normAreaSpline_midpoint_insertion T hp12 hp01.symm hp02.symm (edgeMidpoint_def T 1)
      (hpm 1 1).symm (hpm 2 1).symm (hpm 0 1).symm _ _ _
      ((c0 _).trans a1) ((c0 _).trans a2) ((c0 _).trans a0)
      (fun q hq1 hq2 hq0 ↦ (c0 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)))
      ((c1 _).trans b1) ((c1 _).trans b2) ((c1 _).trans b0) ((c1 _).trans b4)
      (fun q hq1 hq2 hq0 hqm1 ↦ (c1 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun _ ↦ rfl) (fun h ↦ absurd h hqm1)
        (fun _ ↦ rfl)))
      ((c2 _).trans d1) ((c2 _).trans d2) ((c2 _).trans d0) ((c2 _).trans d4)
      (fun q hq1 hq2 hq0 hqm1 ↦ (c2 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun _ ↦ rfl) (fun h ↦ absurd h hqm1)
        (fun _ ↦ rfl))) x
  · obtain ⟨e0, c0⟩ := hcast (i := r + 1) (j := 1) (k := r + 1) (ℓ := 0) (m := 0) (n := 0)
      (by omega)
    obtain ⟨e1, c1⟩ := hcast (i := r + 1) (j := 1) (k := r) (ℓ := 0) (m := 0) (n := 1) (by omega)
    obtain ⟨e2, c2⟩ := hcast (i := r) (j := 1) (k := r + 1) (ℓ := 0) (m := 0) (n := 1) (by omega)
    obtain ⟨a0, a1, a2, _, _, _, _⟩ := card_filter_psKnots T
      (i := r + 1) (j := 1) (k := r + 1) (ℓ := 0) (m := 0) (n := 0) (by omega)
    obtain ⟨b0, b1, b2, _, _, b5, _⟩ := card_filter_psKnots T
      (i := r + 1) (j := 1) (k := r) (ℓ := 0) (m := 0) (n := 1) (by omega)
    obtain ⟨d0, d1, d2, _, _, d5, _⟩ := card_filter_psKnots T
      (i := r) (j := 1) (k := r + 1) (ℓ := 0) (m := 0) (n := 1) (by omega)
    rw [e0, e1, e2]
    have hmid2 : edgeMidpoint T 2 = (1 / 2 : ℝ) • T.points 2 + (1 / 2 : ℝ) • T.points 0 := by
      rw [edgeMidpoint_def]; rfl
    exact normAreaSpline_midpoint_insertion T hp02.symm hp12.symm hp01 hmid2
      (hpm 2 2).symm (hpm 0 2).symm (hpm 1 2).symm _ _ _
      ((c0 _).trans a2) ((c0 _).trans a0) ((c0 _).trans a1)
      (fun q hq2 hq0 hq1 ↦ (c0 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)))
      ((c1 _).trans b2) ((c1 _).trans b0) ((c1 _).trans b1) ((c1 _).trans b5)
      (fun q hq2 hq0 hq1 hqm2 ↦ (c1 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ absurd h hqm2)))
      ((c2 _).trans d2) ((c2 _).trans d0) ((c2 _).trans d1) ((c2 _).trans d5)
      (fun q hq2 hq0 hq1 hqm2 ↦ (c2 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ absurd h hqm2))) x
  · obtain ⟨e0, c0⟩ := hcast (i := r + 1) (j := r + 1) (k := 1) (ℓ := 0) (m := 0) (n := 0)
      (by omega)
    obtain ⟨e1, c1⟩ := hcast (i := r) (j := r + 1) (k := 1) (ℓ := 1) (m := 0) (n := 0) (by omega)
    obtain ⟨e2, c2⟩ := hcast (i := r + 1) (j := r) (k := 1) (ℓ := 1) (m := 0) (n := 0) (by omega)
    obtain ⟨a0, a1, a2, _, _, _, _⟩ := card_filter_psKnots T
      (i := r + 1) (j := r + 1) (k := 1) (ℓ := 0) (m := 0) (n := 0) (by omega)
    obtain ⟨b0, b1, b2, b3, _, _, _⟩ := card_filter_psKnots T
      (i := r) (j := r + 1) (k := 1) (ℓ := 1) (m := 0) (n := 0) (by omega)
    obtain ⟨d0, d1, d2, d3, _, _, _⟩ := card_filter_psKnots T
      (i := r + 1) (j := r) (k := 1) (ℓ := 1) (m := 0) (n := 0) (by omega)
    rw [e0, e1, e2]
    exact normAreaSpline_midpoint_insertion T hp01 hp02 hp12 (edgeMidpoint_def T 0)
      (hpm 0 0).symm (hpm 1 0).symm (hpm 2 0).symm _ _ _
      ((c0 _).trans a0) ((c0 _).trans a1) ((c0 _).trans a2)
      (fun q hq0 hq1 hq2 ↦ (c0 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)))
      ((c1 _).trans b0) ((c1 _).trans b1) ((c1 _).trans b2) ((c1 _).trans b3)
      (fun q hq0 hq1 hq2 hqm0 ↦ (c1 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun h ↦ absurd h hqm0) (fun _ ↦ rfl)
        (fun _ ↦ rfl)))
      ((c2 _).trans d0) ((c2 _).trans d1) ((c2 _).trans d2) ((c2 _).trans d3)
      (fun q hq0 hq1 hq2 hqm0 ↦ (c2 q).trans (hzero (by omega) q (fun h ↦ absurd h hq0)
        (fun h ↦ absurd h hq1) (fun h ↦ absurd h hq2) (fun h ↦ absurd h hqm0) (fun _ ↦ rfl)
        (fun _ ↦ rfl))) x

/-! ### 2. Median Half-Triangles and Single-Midpoint Macro-Element Lifting -/

private lemma signedArea_halfPos_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) :
    SimplexSpline.signedArea (T.points e) (edgeMidpoint T e) (T.points (e + 2)) =
      SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) / 2 := by
  rw [edgeMidpoint_def]
  fin_cases e <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
      SimplexSpline.signedArea_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma signedArea_halfNeg_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) :
    SimplexSpline.signedArea (edgeMidpoint T e) (T.points (e + 1)) (T.points (e + 2)) =
      SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) / 2 := by
  rw [edgeMidpoint_def]
  fin_cases e <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
      SimplexSpline.signedArea_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Positive half-triangle $\langle p_e, p_{e, e+1}, p_{e+2} \rangle$ where `0 ≤ medianLine T (e+2)`
(`baryCoord T (e+1) ≤ baryCoord T e`). -/
noncomputable def psHalfTrianglePos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkTriangleOfSignedArea (T.points e) (edgeMidpoint T e) (T.points (e + 2)) <| by
    rw [signedArea_halfPos_eq]; exact div_ne_zero (signedArea_points_ne_zero T) (by norm_num)

/-- Negative half-triangle $\langle p_{e, e+1}, p_{e+1}, p_{e+2} \rangle$ where
`medianLine T (e+2) ≤ 0` (`baryCoord T e ≤ baryCoord T (e+1)`). -/
noncomputable def psHalfTriangleNeg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkTriangleOfSignedArea (edgeMidpoint T e) (T.points (e + 1)) (T.points (e + 2)) <| by
    rw [signedArea_halfNeg_eq]; exact div_ne_zero (signedArea_points_ne_zero T) (by norm_num)

@[simp] theorem psHalfTrianglePos_points_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : (psHalfTrianglePos T e).points 0 = T.points e := by simp [psHalfTrianglePos]

@[simp] theorem psHalfTrianglePos_points_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : (psHalfTrianglePos T e).points 1 = edgeMidpoint T e := by simp [psHalfTrianglePos]

@[simp] theorem psHalfTrianglePos_points_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : (psHalfTrianglePos T e).points 2 = T.points (e + 2) := by simp [psHalfTrianglePos]

@[simp] theorem psHalfTriangleNeg_points_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : (psHalfTriangleNeg T e).points 0 = edgeMidpoint T e := by simp [psHalfTriangleNeg]

@[simp] theorem psHalfTriangleNeg_points_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : (psHalfTriangleNeg T e).points 1 = T.points (e + 1) := by simp [psHalfTriangleNeg]

@[simp] theorem psHalfTriangleNeg_points_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : (psHalfTriangleNeg T e).points 2 = T.points (e + 2) := by simp [psHalfTriangleNeg]

/-- Area of `psHalfTrianglePos T e` equals `triAreaOf T / 2`. -/
@[simp] theorem triAreaOf_psHalfTrianglePos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : triAreaOf (psHalfTrianglePos T e) = triAreaOf T / 2 := by
  rw [triAreaOf_def, triAreaOf_def, SimplexSpline.triArea_def, SimplexSpline.triArea_def,
    psHalfTrianglePos_points_zero, psHalfTrianglePos_points_one, psHalfTrianglePos_points_two,
    signedArea_halfPos_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Area of `psHalfTriangleNeg T e` equals `triAreaOf T / 2`. -/
@[simp] theorem triAreaOf_psHalfTriangleNeg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : triAreaOf (psHalfTriangleNeg T e) = triAreaOf T / 2 := by
  rw [triAreaOf_def, triAreaOf_def, SimplexSpline.triArea_def, SimplexSpline.triArea_def,
    psHalfTriangleNeg_points_zero, psHalfTriangleNeg_points_one, psHalfTriangleNeg_points_two,
    signedArea_halfNeg_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Barycentric coordinates of `x` on `psHalfTrianglePos T e` in terms of `baryCoord T`. -/
theorem baryCoord_psHalfTrianglePos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    baryCoord (psHalfTrianglePos T e) 0 x = baryCoord T e x - baryCoord T (e + 1) x ∧
    baryCoord (psHalfTrianglePos T e) 1 x = 2 * baryCoord T (e + 1) x ∧
    baryCoord (psHalfTrianglePos T e) 2 x = baryCoord T (e + 2) x := by
  let β : Fin 3 → ℝ := fun j ↦ match j with
    | 0 => baryCoord T e x - baryCoord T (e + 1) x
    | 1 => 2 * baryCoord T (e + 1) x
    | 2 => baryCoord T (e + 2) x
  have hsumT := sum_baryCoord T x; rw [Fin.sum_univ_three] at hsumT
  have hβ1 : ∑ j : Fin 3, β j = 1 := by
    rw [Fin.sum_univ_three]; dsimp only [β]
    fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] <;>
      linarith
  have hpt : Quadrature.triPoint (psHalfTrianglePos T e) β = x := by
    conv_rhs => rw [← triPoint_baryCoord T x]
    rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three,
      psHalfTrianglePos_points_zero, psHalfTrianglePos_points_one, psHalfTrianglePos_points_two,
      edgeMidpoint_def]
    dsimp only [β]
    fin_cases e <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]; module)
  have e0 := baryCoord_triPoint (psHalfTrianglePos T e) hβ1 0
  have e1 := baryCoord_triPoint (psHalfTrianglePos T e) hβ1 1
  have e2 := baryCoord_triPoint (psHalfTrianglePos T e) hβ1 2
  rw [hpt] at e0 e1 e2; exact ⟨e0, e1, e2⟩

/-- Barycentric coordinates of `x` on `psHalfTriangleNeg T e` in terms of `baryCoord T`. -/
theorem baryCoord_psHalfTriangleNeg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    baryCoord (psHalfTriangleNeg T e) 0 x = 2 * baryCoord T e x ∧
    baryCoord (psHalfTriangleNeg T e) 1 x = baryCoord T (e + 1) x - baryCoord T e x ∧
    baryCoord (psHalfTriangleNeg T e) 2 x = baryCoord T (e + 2) x := by
  let β : Fin 3 → ℝ := fun j ↦ match j with
    | 0 => 2 * baryCoord T e x
    | 1 => baryCoord T (e + 1) x - baryCoord T e x
    | 2 => baryCoord T (e + 2) x
  have hsumT := sum_baryCoord T x; rw [Fin.sum_univ_three] at hsumT
  have hβ1 : ∑ j : Fin 3, β j = 1 := by
    rw [Fin.sum_univ_three]; dsimp only [β]
    fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] <;>
      linarith
  have hpt : Quadrature.triPoint (psHalfTriangleNeg T e) β = x := by
    conv_rhs => rw [← triPoint_baryCoord T x]
    rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three,
      psHalfTriangleNeg_points_zero, psHalfTriangleNeg_points_one, psHalfTriangleNeg_points_two,
      edgeMidpoint_def]
    dsimp only [β]
    fin_cases e <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]; module)
  have e0 := baryCoord_triPoint (psHalfTriangleNeg T e) hβ1 0
  have e1 := baryCoord_triPoint (psHalfTriangleNeg T e) hβ1 1
  have e2 := baryCoord_triPoint (psHalfTriangleNeg T e) hβ1 2
  rw [hpt] at e0 e1 e2; exact ⟨e0, e1, e2⟩

/-- Closed-simplex characterization of `psHalfTrianglePos T e`:
`0 ≤ α_{e+1}, 0 ≤ α_{e+2}, α_{e+1} ≤ α_e`. -/
theorem mem_psHalfTrianglePos_closedSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (psHalfTrianglePos T e).closedSimplex ↔
      0 ≤ baryCoord T (e + 1) x ∧ 0 ≤ baryCoord T (e + 2) x ∧
      baryCoord T (e + 1) x ≤ baryCoord T e x := by
  obtain ⟨h0, h1, h2⟩ := baryCoord_psHalfTrianglePos T e x
  rw [mem_closedSimplex_iff_baryCoord_nonneg]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c⟩ j ↦ ?_⟩
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    rw [h0] at a0; rw [h1] at a1; rw [h2] at a2
    exact ⟨by linarith, a2, by linarith⟩
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      [rw [h0]; rw [h1]; rw [h2]] <;> linarith

/-- Open-simplex characterization of `psHalfTrianglePos T e`:
`0 < α_{e+1}, 0 < α_{e+2}, α_{e+1} < α_e`. -/
theorem mem_psHalfTrianglePos_openSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (psHalfTrianglePos T e).openSimplex ↔
      0 < baryCoord T (e + 1) x ∧ 0 < baryCoord T (e + 2) x ∧
      baryCoord T (e + 1) x < baryCoord T e x := by
  obtain ⟨h0, h1, h2⟩ := baryCoord_psHalfTrianglePos T e x
  rw [mem_openSimplex_iff_baryCoord_pos]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c⟩ j ↦ ?_⟩
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    rw [h0] at a0; rw [h1] at a1; rw [h2] at a2
    exact ⟨by linarith, a2, by linarith⟩
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      [rw [h0]; rw [h1]; rw [h2]] <;> linarith

/-- Closed-simplex characterization of `psHalfTriangleNeg T e`:
`0 ≤ α_e, 0 ≤ α_{e+2}, α_e ≤ α_{e+1}`. -/
theorem mem_psHalfTriangleNeg_closedSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (psHalfTriangleNeg T e).closedSimplex ↔
      0 ≤ baryCoord T e x ∧ 0 ≤ baryCoord T (e + 2) x ∧
      baryCoord T e x ≤ baryCoord T (e + 1) x := by
  obtain ⟨h0, h1, h2⟩ := baryCoord_psHalfTriangleNeg T e x
  rw [mem_closedSimplex_iff_baryCoord_nonneg]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c⟩ j ↦ ?_⟩
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    rw [h0] at a0; rw [h1] at a1; rw [h2] at a2
    exact ⟨by linarith, a2, by linarith⟩
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      [rw [h0]; rw [h1]; rw [h2]] <;> linarith

/-- Open-simplex characterization of `psHalfTriangleNeg T e`:
`0 < α_e, 0 < α_{e+2}, α_e < α_{e+1}`. -/
theorem mem_psHalfTriangleNeg_openSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (psHalfTriangleNeg T e).openSimplex ↔
      0 < baryCoord T e x ∧ 0 < baryCoord T (e + 2) x ∧
      baryCoord T e x < baryCoord T (e + 1) x := by
  obtain ⟨h0, h1, h2⟩ := baryCoord_psHalfTriangleNeg T e x
  rw [mem_openSimplex_iff_baryCoord_pos]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c⟩ j ↦ ?_⟩
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    rw [h0] at a0; rw [h1] at a1; rw [h2] at a2
    exact ⟨by linarith, a2, by linarith⟩
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      [rw [h0]; rw [h1]; rw [h2]] <;> linarith

/-- The two closed half-triangles `psHalfTrianglePos T e` and `psHalfTriangleNeg T e` partition
`T.closedSimplex`, with disjoint open simplices. -/
theorem psHalfTriangle_union_and_disjoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) :
    (psHalfTrianglePos T e).closedSimplex ∪ (psHalfTriangleNeg T e).closedSimplex =
      T.closedSimplex ∧
    Disjoint (psHalfTrianglePos T e).openSimplex (psHalfTriangleNeg T e).openSimplex := by
  refine ⟨Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_), Set.disjoint_left.mpr fun x hp hn ↦ ?_⟩
  · rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
    rcases hx with hp | hn
    · obtain ⟨a, b, c⟩ := (mem_psHalfTrianglePos_closedSimplex_iff T e).mp hp
      fin_cases e <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
          at a b c ⊢ <;> linarith
    · obtain ⟨a, b, c⟩ := (mem_psHalfTriangleNeg_closedSimplex_iff T e).mp hn
      fin_cases e <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
          at a b c ⊢ <;> linarith
  · have hb := (mem_closedSimplex_iff_baryCoord_nonneg T).mp hx
    by_cases hle : baryCoord T (e + 1) x ≤ baryCoord T e x
    · exact Or.inl ((mem_psHalfTrianglePos_closedSimplex_iff T e).mpr ⟨hb (e + 1), hb (e + 2), hle⟩)
    · exact Or.inr ((mem_psHalfTriangleNeg_closedSimplex_iff T e).mpr
        ⟨hb e, hb (e + 2), le_of_not_ge hle⟩)
  · have hp' := ((mem_psHalfTrianglePos_openSimplex_iff T e).mp hp).2.2
    have hn' := ((mem_psHalfTriangleNeg_openSimplex_iff T e).mp hn).2.2
    linarith

/-- Predicate stating that at most one of the three edge midpoints `(ℓ, m, n)` has nonzero
multiplicity (satisfied by every Powell--Sabin simplex spline in `arXiv:2412.06678`). -/
abbrev IsSingleMidpoint (ℓ m n : ℕ) : Prop :=
  (m = 0 ∧ n = 0) ∨ (ℓ = 0 ∧ n = 0) ∨ (ℓ = 0 ∧ m = 0)

/-- Predicate stating that the two edge midpoints other than `e` (`0 ↦ ℓ`, `1 ↦ m`, `2 ↦ n`) have
multiplicity `0`. -/
abbrev psZeroOthers (e : Fin 3) (ℓ m n : ℕ) : Prop :=
  match e with | 0 => m = 0 ∧ n = 0 | 1 => ℓ = 0 ∧ n = 0 | 2 => ℓ = 0 ∧ m = 0

/-- Knot multiplicity on `medianLine T (e + 2)` when `psZeroOthers e ℓ m n` holds. -/
def psMedCount (e : Fin 3) (i j k ℓ m n : ℕ) : ℕ :=
  match e with | 0 => k + ℓ | 1 => i + m | 2 => j + n

@[simp]
theorem psMedCount_zero (i j k ℓ m n : ℕ) : psMedCount 0 i j k ℓ m n = k + ℓ := by rfl

@[simp]
theorem psMedCount_one (i j k ℓ m n : ℕ) : psMedCount 1 i j k ℓ m n = i + m := by rfl

@[simp]
theorem psMedCount_two (i j k ℓ m n : ℕ) : psMedCount 2 i j k ℓ m n = j + n := by rfl

private lemma triPoint_vertices_and_midpoints (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.points 0 = Quadrature.triPoint T ![1, 0, 0] ∧
    T.points 1 = Quadrature.triPoint T ![0, 1, 0] ∧
    T.points 2 = Quadrature.triPoint T ![0, 0, 1] ∧
    edgeMidpoint T 0 = Quadrature.triPoint T ![1 / 2, 1 / 2, 0] ∧
    edgeMidpoint T 1 = Quadrature.triPoint T ![0, 1 / 2, 1 / 2] ∧
    edgeMidpoint T 2 = Quadrature.triPoint T ![1 / 2, 0, 1 / 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  · simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  · simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  · rw [edgeMidpoint_def, Quadrature.triPoint_def, Fin.sum_univ_three]
    simp only [Fin.isValue, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  · rw [edgeMidpoint_def, Quadrature.triPoint_def, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    module
  · rw [edgeMidpoint_def, Quadrature.triPoint_def, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    module

private lemma psKnots_mem_four (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (e : Fin 3)
    (he : psZeroOthers e ℓ m n)
    (s : Fin ((i + j + k + ℓ + m + n - 3) + 3)) :
    psKnots T i j k ℓ m n s = T.points 0 ∨ psKnots T i j k ℓ m n s = T.points 1 ∨
    psKnots T i j k ℓ m n s = T.points 2 ∨ psKnots T i j k ℓ m n s = edgeMidpoint T e := by
  rw [psKnots_def]; have hs_lt := s.2
  fin_cases e
  · rcases he with ⟨rfl, rfl⟩; split_ifs <;> [tauto; tauto; tauto; tauto; omega; omega]
  · rcases he with ⟨rfl, rfl⟩; split_ifs <;> [tauto; tauto; tauto; omega; tauto; omega]
  · rcases he with ⟨rfl, rfl⟩; split_ifs <;> tauto

private lemma isOffKnotLines_psKnots_of_bary_conditions
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) {e : Fin 3}
    (he : psZeroOthers e ℓ m n)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : baryCoord T 0 x ≠ 0) (hx1 : baryCoord T 1 x ≠ 0) (hx2 : baryCoord T 2 x ≠ 0)
    (hx_med : baryCoord T e x ≠ baryCoord T (e + 1) x) :
    SimplexSpline.IsOffKnotLines (psKnots T i j k ℓ m n) x := by
  intro a b hab
  have hD := signedArea_points_ne_zero T
  obtain ⟨ep0, ep1, ep2, em0, em1, em2⟩ := triPoint_vertices_and_midpoints T
  have hs100 : ∑ s : Fin 3, (![1, 0, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs010 : ∑ s : Fin 3, (![0, 1, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs001 : ∑ s : Fin 3, (![0, 0, (1 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsm0 : ∑ s : Fin 3, (![1 / 2, 1 / 2, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsm1 : ∑ s : Fin 3, (![0, 1 / 2, (1 / 2 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsm2 : ∑ s : Fin 3, (![1 / 2, 0, (1 / 2 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsx : ∑ s : Fin 3, baryCoord T s x = 1 := sum_baryCoord T x
  have hx_pt := (triPoint_baryCoord T x).symm
  have hsa : ∀ u v : EuclideanSpace ℝ (Fin 2),
      (u = T.points 0 ∨ u = T.points 1 ∨ u = T.points 2 ∨ u = edgeMidpoint T e) →
      (v = T.points 0 ∨ v = T.points 1 ∨ v = T.points 2 ∨ v = edgeMidpoint T e) →
      u ≠ v → SimplexSpline.signedArea u v x ≠ 0 := by
    intro u v hu hv huv h0
    rw [hx_pt] at h0
    fin_cases e <;>
      (dsimp only at hu hv hx_med;
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
         zero_add] at hx_med;
       rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv;
       all_goals try exact huv (hu.trans hv.symm);
       all_goals
         have eu := hu.trans
           (by first | exact ep0 | exact ep1 | exact ep2 | exact em0 | exact em1 | exact em2);
         have ev := hv.trans
           (by first | exact ep0 | exact ep1 | exact ep2 | exact em0 | exact em1 | exact em2);
         rw [eu, ev, signedArea_triPoint T _ _ _ (by assumption) (by assumption) hsx] at h0;
         have hdet := (mul_eq_zero.mp h0).resolve_right hD;
         simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
           at hdet;
         first
         | exact hx0 (by linarith)
         | exact hx1 (by linarith)
         | exact hx2 (by linarith)
         | exact hx_med (by linarith))
  exact hsa _ _ (psKnots_mem_four T h3 e he a) (psKnots_mem_four T h3 e he b) hab

/-- Every open Powell--Sabin micro-triangle avoids all knot lines of `psKnots T i j k ℓ m n`
whenever `3 ≤ i + j + k + ℓ + m + n` and `IsSingleMidpoint ℓ m n` hold. -/
theorem isOffKnotLines_psKnots_openSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (hsingle : IsSingleMidpoint ℓ m n)
    (τ : Fin 6) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (powellSabinSplit T τ).openSimplex) :
    SimplexSpline.IsOffKnotLines (psKnots T i j k ℓ m n) x := by
  have hm := (mem_powellSabinSplit_openSimplex_iff T τ).mp hx
  rw [psChamber_def] at hm
  have hneq : baryCoord T 0 x ≠ 0 ∧ baryCoord T 1 x ≠ 0 ∧ baryCoord T 2 x ≠ 0 ∧
      baryCoord T 0 x ≠ baryCoord T 1 x ∧ baryCoord T 1 x ≠ baryCoord T 2 x ∧
      baryCoord T 2 x ≠ baryCoord T 0 x := by
    fin_cases τ <;> dsimp only at hm <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases hneq with ⟨h0, h1, h2, h01, h12, h20⟩
  rcases hsingle with he0 | he1 | he2
  · exact isOffKnotLines_psKnots_of_bary_conditions T h3 (e := 0) he0 h0 h1 h2 h01
  · exact isOffKnotLines_psKnots_of_bary_conditions T h3 (e := 1) he1 h0 h1 h2 h12
  · exact isOffKnotLines_psKnots_of_bary_conditions T h3 (e := 2) he2 h0 h1 h2 h20

/-- On every open Powell--Sabin micro-triangle `(powellSabinSplit T τ).openSimplex`, any
single-midpoint `psRawSpline T i j k ℓ m n` (`3 ≤ i + j + k + ℓ + m + n`) agrees with a bivariate
polynomial of total degree `≤ i + j + k + ℓ + m + n - 3`. -/
theorem exists_piecePoly_psRawSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (hsingle : IsSingleMidpoint ℓ m n)
    (τ : Fin 6) :
    ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (i + j + k + ℓ + m + n - 3),
      ∀ x ∈ (powellSabinSplit T τ).openSimplex,
        psRawSpline T i j k ℓ m n x = SimplexSpline.polyEval2 P x := by
  rw [psRawSpline_def]
  exact normAreaSpline_eq_polyEval2_on_convex_off_knotlines T (psKnots T i j k ℓ m n)
    (powellSabinSplit T τ).convex_openSimplex
    (fun x hx ↦ isOffKnotLines_psKnots_openSimplex T h3 hsingle τ hx)

/-- Canonical piece polynomial of `psRawSpline T i j k ℓ m n` on
`(powellSabinSplit T τ).openSimplex` (`τ : Fin 6`). -/
noncomputable def psPiecePoly (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ m n : ℕ) (τ : Fin 6) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ (i + j + k + ℓ + m + n - 3) :=
  @dite _ (3 ≤ i + j + k + ℓ + m + n ∧ IsSingleMidpoint ℓ m n) (Classical.propDecidable _)
    (fun h ↦ ⟨(exists_piecePoly_psRawSpline T h.1 h.2 τ).choose,
      (exists_piecePoly_psRawSpline T h.1 h.2 τ).choose_spec.1⟩)
    (fun _ ↦ 0)

/-- Evaluation of `psRawSpline T i j k ℓ m n` on `(powellSabinSplit T τ).openSimplex` via
`psPiecePoly T i j k ℓ m n τ`. -/
theorem psPiecePoly_eval (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (hsingle : IsSingleMidpoint ℓ m n)
    (τ : Fin 6) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (powellSabinSplit T τ).openSimplex) :
    psRawSpline T i j k ℓ m n x = SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n τ).1 x := by
  have hcond : 3 ≤ i + j + k + ℓ + m + n ∧ IsSingleMidpoint ℓ m n := ⟨h3, hsingle⟩
  dsimp only [psPiecePoly]
  simp only [hcond]
  exact (exists_piecePoly_psRawSpline T hcond.1 hcond.2 τ).choose_spec.2 x hx

/-- Continuous Powell--Sabin spline on `T.closedSimplex` associated with `(i, j, k, ℓ, m, n)`. -/
noncomputable def psSplineOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ m n : ℕ) : T.closedSimplex → ℝ := fun x ↦
  @ite ℝ (x.1 ∈ (powellSabinSplit T 0).closedSimplex) (Classical.propDecidable _)
    (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 0).1 x.1)
  (@ite ℝ (x.1 ∈ (powellSabinSplit T 1).closedSimplex) (Classical.propDecidable _)
    (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 1).1 x.1)
  (@ite ℝ (x.1 ∈ (powellSabinSplit T 2).closedSimplex) (Classical.propDecidable _)
    (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 2).1 x.1)
  (@ite ℝ (x.1 ∈ (powellSabinSplit T 3).closedSimplex) (Classical.propDecidable _)
    (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 3).1 x.1)
  (@ite ℝ (x.1 ∈ (powellSabinSplit T 4).closedSimplex) (Classical.propDecidable _)
    (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 4).1 x.1)
    (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 5).1 x.1)))))

theorem psSplineOnTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ m n : ℕ) (x : T.closedSimplex) :
    psSplineOnTriangle T i j k ℓ m n x =
      @ite ℝ (x.1 ∈ (powellSabinSplit T 0).closedSimplex) (Classical.propDecidable _)
        (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 0).1 x.1)
      (@ite ℝ (x.1 ∈ (powellSabinSplit T 1).closedSimplex) (Classical.propDecidable _)
        (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 1).1 x.1)
      (@ite ℝ (x.1 ∈ (powellSabinSplit T 2).closedSimplex) (Classical.propDecidable _)
        (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 2).1 x.1)
      (@ite ℝ (x.1 ∈ (powellSabinSplit T 3).closedSimplex) (Classical.propDecidable _)
        (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 3).1 x.1)
      (@ite ℝ (x.1 ∈ (powellSabinSplit T 4).closedSimplex) (Classical.propDecidable _)
        (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 4).1 x.1)
        (SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n 5).1 x.1))))) := by rfl

/-- Zero-extended ambient function on `ℝ²` corresponding to `psSplineOnTriangle T i j k ℓ m n`. -/
noncomputable def psSplineFun (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ m n : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  extendZeroLinear T (psSplineOnTriangle T i j k ℓ m n)

theorem psSplineFun_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k ℓ m n : ℕ) :
    psSplineFun T i j k ℓ m n = extendZeroLinear T (psSplineOnTriangle T i j k ℓ m n) := by rfl

private lemma knotCountOnLine_psKnots_medianLine (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (e : Fin 3)
    (he : psZeroOthers e ℓ m n) :
    SimplexSpline.knotCountOnLine (psKnots T i j k ℓ m n) (medianLine T (e + 2)) =
      psMedCount e i j k ℓ m n := by
  classical
  obtain ⟨hp01, hp02, hp12⟩ := points_pairwise_ne T
  have hpm := points_ne_edgeMidpoint T
  obtain ⟨ci, cj, ck, cℓ, cm, cn, _⟩ := card_filter_psKnots T
    (i := i) (j := j) (k := k) (ℓ := ℓ) (m := m) (n := n) h3
  rw [SimplexSpline.knotCountOnLine_def]
  dsimp only
  rw [Finset.filter_congr_decidable Finset.univ
    (fun s ↦ medianLine T (e + 2) (psKnots T i j k ℓ m n s) = 0) _]
  have hdisj : Disjoint
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = T.points (e + 2))
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = edgeMidpoint T e) :=
    Finset.disjoint_filter.mpr fun _ _ a b ↦ hpm (e + 2) e (a ▸ b)
  have hfilt : (Finset.univ.filter fun s ↦ medianLine T (e + 2) (psKnots T i j k ℓ m n s) = 0) =
      (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = T.points (e + 2)) ∪
        (Finset.univ.filter fun s ↦ psKnots T i j k ℓ m n s = edgeMidpoint T e) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [psKnots_def]; have hs_lt := s.2
    fin_cases e
    · rcases he with ⟨rfl, rfl⟩
      simp only [Fin.zero_eta, Fin.isValue, zero_add]
      by_cases h1 : s.val < i
      · simp [h1, medianLine_apply, hp02, hpm 0 0]
      · by_cases h2 : s.val < i + j
        · simp [h1, h2, medianLine_apply, hp12, hpm 1 0]
        · by_cases h3' : s.val < i + j + k
          · simp [h1, h2, h3', medianLine_apply, hpm 2 0]
          · have h4 : s.val < i + j + k + ℓ := by omega
            simp [h1, h2, h3', h4, medianLine_apply, (hpm 2 0).symm]
    · rcases he with ⟨rfl, rfl⟩
      simp only [Fin.mk_one, Fin.isValue, Fin.reduceAdd]
      by_cases h1 : s.val < i
      · simp [h1, medianLine_apply, hpm 0 1]
      · by_cases h2 : s.val < i + j
        · simp [h1, h2, medianLine_apply, hp01.symm, hpm 1 1]
        · by_cases h3' : s.val < i + j + k
          · simp [h1, h2, h3', medianLine_apply, hp02.symm, hpm 2 1]
          · have h5 : s.val < i + j + k + m := by omega
            simp [h1, h2, h3', h5, medianLine_apply, (hpm 0 1).symm]
    · rcases he with ⟨rfl, rfl⟩
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
      by_cases h1 : s.val < i
      · simp [h1, medianLine_apply, hp01, hpm 0 2]
      · by_cases h2 : s.val < i + j
        · simp [h1, h2, medianLine_apply, hpm 1 2]
        · by_cases h3' : s.val < i + j + k
          · simp [h1, h2, h3', medianLine_apply, hp12.symm, hpm 2 2]
          · simp [h1, h2, h3', medianLine_apply, (hpm 1 2).symm]
  rw [hfilt, Finset.card_union_of_disjoint hdisj]
  fin_cases e <;> dsimp only [psMedCount] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add]
  · exact congrArg₂ (· + ·) ck cℓ
  · exact congrArg₂ (· + ·) ci cm
  · exact congrArg₂ (· + ·) cj cn

private lemma signedArea_psKnots_type0Point_ne_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (e : Fin 3)
    (he : psZeroOthers e ℓ m n)
    (a b : Fin ((i + j + k + ℓ + m + n - 3) + 3))
    (hab : psKnots T i j k ℓ m n a ≠ psKnots T i j k ℓ m n b)
    (hnot : ¬ (medianLine T (e + 2) (psKnots T i j k ℓ m n a) = 0 ∧
      medianLine T (e + 2) (psKnots T i j k ℓ m n b) = 0)) :
    SimplexSpline.signedArea (psKnots T i j k ℓ m n a) (psKnots T i j k ℓ m n b)
      (Quadrature.type0Point T) ≠ 0 := by
  have hD := signedArea_points_ne_zero T
  obtain ⟨ep0, ep1, ep2, em0, em1, em2⟩ := triPoint_vertices_and_midpoints T
  have epc : Quadrature.type0Point T = Quadrature.triPoint T ![1 / 3, 1 / 3, 1 / 3] := by
    rw [Quadrature.type0Point_def]; congr 1; ext s; fin_cases s <;> rfl
  have hs100 : ∑ s : Fin 3, (![1, 0, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs010 : ∑ s : Fin 3, (![0, 1, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs001 : ∑ s : Fin 3, (![0, 0, (1 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsm0 : ∑ s : Fin 3, (![1 / 2, 1 / 2, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsm1 : ∑ s : Fin 3, (![0, 1 / 2, (1 / 2 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsm2 : ∑ s : Fin 3, (![1 / 2, 0, (1 / 2 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hw13 : ∑ s : Fin 3, (![1 / 3, 1 / 3, (1 / 3 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsa : ∀ u v : EuclideanSpace ℝ (Fin 2),
      (u = T.points 0 ∨ u = T.points 1 ∨ u = T.points 2 ∨ u = edgeMidpoint T e) →
      (v = T.points 0 ∨ v = T.points 1 ∨ v = T.points 2 ∨ v = edgeMidpoint T e) →
      u ≠ v → ¬ (medianLine T (e + 2) u = 0 ∧ medianLine T (e + 2) v = 0) →
      SimplexSpline.signedArea u v (Quadrature.type0Point T) ≠ 0 := by
    intro u v hu hv huv hnv
    rw [epc]
    fin_cases e <;>
      (dsimp only at hu hv hnv ⊢;
       rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv;
       all_goals
         first
         | exact absurd (hu.trans hv.symm) huv
         | (exfalso; apply hnv; rw [hu, hv]; simp [medianLine_apply]; done)
         | (have eu := hu.trans
              (by first | exact ep0 | exact ep1 | exact ep2 | exact em0 | exact em1 | exact em2);
            have ev := hv.trans
              (by first | exact ep0 | exact ep1 | exact ep2 | exact em0 | exact em1 | exact em2);
            rw [eu, ev, signedArea_triPoint T _ _ _ (by assumption) (by assumption) hw13];
            exact mul_ne_zero (by norm_num) hD))
  exact hsa _ _ (psKnots_mem_four T h3 e he a) (psKnots_mem_four T h3 e he b) hab hnot

private lemma powellSabinSplit_openSimplex_subset_psHalfTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) (τ : Fin 6) :
    (powellSabinSplit T τ).openSimplex ⊆ (psHalfTrianglePos T e).openSimplex ∨
    (powellSabinSplit T τ).openSimplex ⊆ (psHalfTriangleNeg T e).openSimplex := by
  fin_cases e <;> fin_cases τ
  all_goals
    first
    | (refine Or.inl fun x hx ↦ (mem_psHalfTrianglePos_openSimplex_iff T _).mpr ?_;
       have hm := (mem_powellSabinSplit_openSimplex_iff T _).mp hx;
       rw [psChamber_def] at hm; dsimp only at hm ⊢;
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add];
       exact ⟨by linarith, by linarith, by linarith⟩)
    | (refine Or.inr fun x hx ↦ (mem_psHalfTriangleNeg_openSimplex_iff T _).mpr ?_;
       have hm := (mem_powellSabinSplit_openSimplex_iff T _).mp hx;
       rw [psChamber_def] at hm; dsimp only at hm ⊢;
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add];
       exact ⟨by linarith, by linarith, by linarith⟩)

/-- **Two-piece structure, median-line cofactor divisibility, and $C^\rho$ spline-space membership**
of single-midpoint Powell--Sabin simplex splines: whenever `(ℓ, m, n)` has active midpoint `e`
(`0 ↦ ℓ`, `1 ↦ m`, `2 ↦ n`), `psRawSpline T i j k ℓ m n` reduces to two degree-`≤ d` polynomials
`(Ppos, Pneg)` on the positive and negative half-triangles `psHalfTrianglePos T e` and
`psHalfTriangleNeg T e`, with `(affineToMvPoly (medianLine T (e + 2))) ^ (ρ + 1) ∣ (Ppos - Pneg)`
and `psSplineOnTriangle T i j k ℓ m n ∈ psSplineSpace T ρ d`. -/
theorem psSplineOnTriangle_twoPiece_and_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n ρ d : ℕ} (hd : i + j + k + ℓ + m + n = d + 3) (e : Fin 3)
    (he : psZeroOthers e ℓ m n)
    (hmult : psMedCount e i j k ℓ m n + ρ ≤ d + 1) :
    ∃ Ppos Pneg : MvPolynomial (Fin 2) ℝ,
      Ppos ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d ∧
      Pneg ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d ∧
      (∀ x ∈ (psHalfTrianglePos T e).openSimplex,
        psRawSpline T i j k ℓ m n x = SimplexSpline.polyEval2 Ppos x) ∧
      (∀ x ∈ (psHalfTriangleNeg T e).openSimplex,
        psRawSpline T i j k ℓ m n x = SimplexSpline.polyEval2 Pneg x) ∧
      (SimplexSpline.affineToMvPoly (medianLine T (e + 2))) ^ (ρ + 1) ∣ (Ppos - Pneg) ∧
      psSplineOnTriangle T i j k ℓ m n ∈ psSplineSpace T ρ d ∧
      (∀ x (hx : x ∈ (psHalfTrianglePos T e).closedSimplex),
        psSplineOnTriangle T i j k ℓ m n
          ⟨x, (psHalfTriangle_union_and_disjoint T e).1 ▸ Or.inl hx⟩ =
          SimplexSpline.polyEval2 Ppos x) ∧
      (∀ x (hx : x ∈ (psHalfTriangleNeg T e).closedSimplex),
        psSplineOnTriangle T i j k ℓ m n
          ⟨x, (psHalfTriangle_union_and_disjoint T e).1 ▸ Or.inr hx⟩ =
          SimplexSpline.polyEval2 Pneg x) ∧
      (∀ τ (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ (powellSabinSplit T τ).closedSimplex),
        psSplineOnTriangle T i j k ℓ m n ⟨x, powellSabinSplit_subset_closedSimplex T τ hx⟩ =
          SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n τ).1 x) := by
  classical
  have h3 : 3 ≤ i + j + k + ℓ + m + n := by omega
  have hd_sub : i + j + k + ℓ + m + n - 3 = d := by omega
  have hsingle : IsSingleMidpoint ℓ m n := by
    fin_cases e
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  have hoff_pos : ∀ x ∈ (psHalfTrianglePos T e).openSimplex,
      SimplexSpline.IsOffKnotLines (psKnots T i j k ℓ m n) x := fun x hx ↦ by
    obtain ⟨a, b, c⟩ := (mem_psHalfTrianglePos_openSimplex_iff T e).mp hx
    refine isOffKnotLines_psKnots_of_bary_conditions T h3 he ?_ ?_ ?_ (by linarith) <;>
      (fin_cases e <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add]
          at a b c <;> linarith)
  have hoff_neg : ∀ x ∈ (psHalfTriangleNeg T e).openSimplex,
      SimplexSpline.IsOffKnotLines (psKnots T i j k ℓ m n) x := fun x hx ↦ by
    obtain ⟨a, b, c⟩ := (mem_psHalfTriangleNeg_openSimplex_iff T e).mp hx
    refine isOffKnotLines_psKnots_of_bary_conditions T h3 he ?_ ?_ ?_ (by linarith) <;>
      (fin_cases e <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add]
          at a b c <;> linarith)
  obtain ⟨Ppos, hPpos_d', hPpos_ev⟩ := normAreaSpline_eq_polyEval2_on_convex_off_knotlines T
    (psKnots T i j k ℓ m n) (psHalfTrianglePos T e).convex_openSimplex hoff_pos
  obtain ⟨Pneg, hPneg_d', hPneg_ev⟩ := normAreaSpline_eq_polyEval2_on_convex_off_knotlines T
    (psKnots T i j k ℓ m n) (psHalfTriangleNeg T e).convex_openSimplex hoff_neg
  have hPpos_d : Ppos ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
    simpa [hd_sub] using hPpos_d'
  have hPneg_d : Pneg ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
    simpa [hd_sub] using hPneg_d'
  have hdvd : (SimplexSpline.affineToMvPoly (medianLine T (e + 2))) ^ (ρ + 1) ∣ (Ppos - Pneg) := by
    let W : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 < baryCoord T e x ∧ 0 < baryCoord T (e + 1) x ∧ 0 < baryCoord T (e + 2) x}
    have hW : IsOpen W :=
      (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous)
    have hx₀W : Quadrature.type0Point T ∈ W := by
      change 0 < baryCoord T e _ ∧ 0 < baryCoord T (e + 1) _ ∧ 0 < baryCoord T (e + 2) _
      simp only [baryCoord_type0Point]; norm_num
    refine dvd_pow_of_normAreaSpline_across_line T (psKnots T i j k ℓ m n)
      (medianLine_linear_ne_zero T (e + 2)) hW hx₀W (medianLine_type0Point T (e + 2))
      (signedArea_psKnots_type0Point_ne_zero T h3 e he)
      (by rw [knotCountOnLine_psKnots_medianLine T h3 e he]; omega)
      (fun x ⟨h1, h2, h3'⟩ hpos ↦ hPpos_ev x ((mem_psHalfTrianglePos_openSimplex_iff T e).mpr ?_))
      (fun x ⟨h1, h2, h3'⟩ hneg ↦ hPneg_ev x ((mem_psHalfTriangleNeg_openSimplex_iff T e).mpr ?_))
    · rw [medianLine_apply] at hpos
      fin_cases e <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add]
          at h1 h2 h3' hpos ⊢ <;> exact ⟨h2, h3', by linarith⟩
    · rw [medianLine_apply] at hneg
      fin_cases e <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add]
          at h1 h2 h3' hneg ⊢ <;> exact ⟨h1, h3', by linarith⟩
  have hpiece_eq : ∀ τ : Fin 6,
      ((powellSabinSplit T τ).openSimplex ⊆ (psHalfTrianglePos T e).openSimplex ∧
        (psPiecePoly T i j k ℓ m n τ).1 = Ppos) ∨
      ((powellSabinSplit T τ).openSimplex ⊆ (psHalfTriangleNeg T e).openSimplex ∧
        (psPiecePoly T i j k ℓ m n τ).1 = Pneg) := fun τ ↦ by
    rcases powellSabinSplit_openSimplex_subset_psHalfTriangle T e τ with hp | hn
    · refine Or.inl ⟨hp, sub_eq_zero.mp <|
        SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
          (isOpen_openSimplex_triangle (powellSabinSplit T τ))
          (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun x hx ↦ ?_⟩
      rw [map_sub, Pi.sub_apply, ← psPiecePoly_eval T h3 hsingle τ hx, psRawSpline_def,
        hPpos_ev x (hp hx), sub_self]
    · refine Or.inr ⟨hn, sub_eq_zero.mp <|
        SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
          (isOpen_openSimplex_triangle (powellSabinSplit T τ))
          (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun x hx ↦ ?_⟩
      rw [map_sub, Pi.sub_apply, ← psPiecePoly_eval T h3 hsingle τ hx, psRawSpline_def,
        hPneg_ev x (hn hx), sub_self]
  let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![(psHalfTrianglePos T e).closedSimplex, (psHalfTriangleNeg T e).closedSimplex]
  let gB : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![SimplexSpline.polyEval2 Ppos, SimplexSpline.polyEval2 Pneg]
  have hB_med0 : ∀ x ∈ B 0 ∩ B 1, medianLine T (e + 2) x = 0 := fun x ⟨hp, hn⟩ ↦ by
    have hp' := ((mem_psHalfTrianglePos_closedSimplex_iff T e).mp hp).2.2
    have hn' := ((mem_psHalfTriangleNeg_closedSimplex_iff T e).mp hn).2.2
    rw [medianLine_apply]
    fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at hp' hn' ⊢ <;> linarith
  obtain ⟨Q, hQ⟩ := hdvd
  have hinterB : ∀ b₁ b₂ : Fin 2, ∀ s ≤ ρ, ∀ x ∈ B b₁ ∩ B b₂,
      iteratedFDeriv ℝ s (gB b₁) x = iteratedFDeriv ℝ s (gB b₂) x := by
    intro b₁ b₂ s hs x hx
    fin_cases b₁ <;> fin_cases b₂ <;> simp only [Fin.zero_eta, Fin.mk_one] at hx ⊢
    · have hℓ0 := hB_med0 x hx
      dsimp only [gB, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiff : SimplexSpline.polyEval2 Ppos = SimplexSpline.polyEval2 Pneg +
          SimplexSpline.polyEval2
            (Q * SimplexSpline.affineToMvPoly (medianLine T (e + 2)) ^ (ρ + 1)) := by
        rw [mul_comm Q, ← hQ, map_sub]; ext y; simp
      rw [hdiff, iteratedFDeriv_add_apply
          ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top)
          ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top),
        iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero (medianLine_linear_ne_zero T (e + 2))
          Q hs hℓ0, add_zero]
    · have hℓ0 := hB_med0 x ⟨hx.2, hx.1⟩
      dsimp only [gB, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiff : SimplexSpline.polyEval2 Pneg = SimplexSpline.polyEval2 Ppos -
          SimplexSpline.polyEval2
            (Q * SimplexSpline.affineToMvPoly (medianLine T (e + 2)) ^ (ρ + 1)) := by
        rw [mul_comm Q, ← hQ, map_sub]; ext y; simp
      rw [hdiff, iteratedFDeriv_sub_apply
          ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top)
          ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top),
        iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero (medianLine_linear_ne_zero T (e + 2))
          Q hs hℓ0, sub_zero]
  have hinterB0 : ∀ x ∈ B 0 ∩ B 1, SimplexSpline.polyEval2 Ppos x =
      SimplexSpline.polyEval2 Pneg x := fun x hx ↦ by
    have h0 := hinterB 0 1 0 (Nat.zero_le ρ) x hx
    simpa [gB, iteratedFDeriv_zero_eq_comp] using congrArg (fun f ↦ f Fin.elim0) h0
  have hτ_val : ∀ (τ : Fin 6) (x : EuclideanSpace ℝ (Fin 2))
      (hx : x ∈ (powellSabinSplit T τ).closedSimplex) (b : Fin 2) (hb : x ∈ B b),
      SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n τ).1 x = gB b x := by
    intro τ x hx b hb
    rcases hpiece_eq τ with ⟨hsub_p, heq_p⟩ | ⟨hsub_n, heq_n⟩
    · have hx_p : x ∈ B 0 := by
        have hcl :
            (powellSabinSplit T τ).closedSimplex ⊆ (psHalfTrianglePos T e).closedSimplex := by
          rw [← (powellSabinSplit T τ).closure_openSimplex,
            ← (psHalfTrianglePos T e).closure_openSimplex]
          exact closure_mono hsub_p
        exact hcl hx
      rw [heq_p]; fin_cases b
      · rfl
      · exact hinterB0 x ⟨hx_p, hb⟩
    · have hx_n : x ∈ B 1 := by
        have hcl :
            (powellSabinSplit T τ).closedSimplex ⊆ (psHalfTriangleNeg T e).closedSimplex := by
          rw [← (powellSabinSplit T τ).closure_openSimplex,
            ← (psHalfTriangleNeg T e).closure_openSimplex]
          exact closure_mono hsub_n
        exact hcl hx
      rw [heq_n]; fin_cases b
      · exact (hinterB0 x ⟨hb, hx_n⟩).symm
      · rfl
  have heval_B : ∀ (b : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (hb : x ∈ B b)
      (hxT : x ∈ T.closedSimplex),
      psSplineOnTriangle T i j k ℓ m n ⟨x, hxT⟩ = gB b x := by
    intro b x hb hxT
    dsimp only [psSplineOnTriangle]
    by_cases h0 : x ∈ (powellSabinSplit T 0).closedSimplex
    · simp only [h0, ↓reduceIte]; exact hτ_val 0 x h0 b hb
    · by_cases h1 : x ∈ (powellSabinSplit T 1).closedSimplex
      · simp only [h0, h1, ↓reduceIte]; exact hτ_val 1 x h1 b hb
      · by_cases h2 : x ∈ (powellSabinSplit T 2).closedSimplex
        · simp only [h0, h1, h2, ↓reduceIte]; exact hτ_val 2 x h2 b hb
        · by_cases h3' : x ∈ (powellSabinSplit T 3).closedSimplex
          · simp only [h0, h1, h2, h3', ↓reduceIte]; exact hτ_val 3 x h3' b hb
          · by_cases h4 : x ∈ (powellSabinSplit T 4).closedSimplex
            · simp only [h0, h1, h2, h3', h4, ↓reduceIte]; exact hτ_val 4 x h4 b hb
            · simp only [h0, h1, h2, h3', h4, ↓reduceIte]
              have hxU := hxT
              rw [← triDomain_powellSabinSplit T, SimplexSpline.mem_triDomain_iff] at hxU
              obtain ⟨τ', hτ'⟩ := hxU
              have h5 : τ' = 5 := by fin_cases τ' <;> tauto
              subst h5; exact hτ_val 5 x hτ' b hb
  have heval_ps : ∀ τ (x : EuclideanSpace ℝ (Fin 2))
      (hx : x ∈ (powellSabinSplit T τ).closedSimplex),
      psSplineOnTriangle T i j k ℓ m n ⟨x, powellSabinSplit_subset_closedSimplex T τ hx⟩ =
        SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n τ).1 x := by
    intro τ x hx
    have hxT := powellSabinSplit_subset_closedSimplex T τ hx
    have hxU : x ∈ B 0 ∪ B 1 := (psHalfTriangle_union_and_disjoint T e).1.symm ▸ hxT
    rcases hxU with hb0 | hb1
    · exact (heval_B 0 x hb0 hxT).trans (hτ_val τ x hx 0 hb0).symm
    · exact (heval_B 1 x hb1 hxT).trans (hτ_val τ x hx 1 hb1).symm
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if hx : x ∈ T.closedSimplex then psSplineOnTriangle T i j k ℓ m n ⟨x, hx⟩ else 0
  have hF_agree : ∀ b : Fin 2, ∀ x ∈ B b, F x = gB b x := fun b x hb ↦ by
    have hxT : x ∈ T.closedSimplex := (psHalfTriangle_union_and_disjoint T e).1 ▸
      (by fin_cases b <;> [exact Or.inl hb; exact Or.inr hb])
    simp only [F, hxT, ↓reduceDIte, heval_B b x hb hxT]
  have hB_union : (⋃ b : Fin 2, B b) = T.closedSimplex := by
    rw [← (psHalfTriangle_union_and_disjoint T e).1]
    ext y; simp [B, Fin.exists_fin_two]
  have hF_cd : ContDiffOn ℝ ρ F T.closedSimplex := by
    rw [← hB_union]
    exact contDiffOn_of_piecewise_closed B
      (fun b ↦ by fin_cases b <;> exact Affine.Simplex.isClosed_closedSimplex _) ρ F gB
      (fun b ↦ by fin_cases b <;> exact (SimplexSpline.contDiff_polyEval2 _).of_le le_top)
      hF_agree hinterB
  have hmem_ps : psSplineOnTriangle T i j k ℓ m n ∈ psSplineSpace T ρ d := by
    rw [psSplineSpace_def, mem_splineSpace_iff]
    refine ⟨F, fun ⟨x, hx⟩ ↦ by simp [F, hx], hF_cd, fun τ ↦ ?_⟩
    refine ⟨SimplexSpline.polyEval2 (psPiecePoly T i j k ℓ m n τ).1,
      SimplexSpline.mem_polyFun2_iff.mpr ⟨(psPiecePoly T i j k ℓ m n τ).1,
        by simpa [hd_sub] using (psPiecePoly T i j k ℓ m n τ).2, rfl⟩,
      fun x hx ↦ ?_⟩
    have hxT := powellSabinSplit_subset_closedSimplex T τ hx
    simp only [F, hxT, ↓reduceDIte, heval_ps τ x hx]
  exact ⟨Ppos, Pneg, hPpos_d, hPneg_d,
    fun x hx ↦ by rw [psRawSpline_def, hPpos_ev x hx],
    fun x hx ↦ by rw [psRawSpline_def, hPneg_ev x hx],
    ⟨Q, hQ⟩, hmem_ps,
    fun x hx ↦ heval_B 0 x hx _,
    fun x hx ↦ heval_B 1 x hx _,
    heval_ps⟩

/-- Convenience wrapper for $C^\rho$ spline-space membership of single-midpoint Powell--Sabin
simplex splines. -/
theorem psSplineOnTriangle_mem_psSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n ρ d : ℕ} (hd : i + j + k + ℓ + m + n = d + 3) (e : Fin 3)
    (he : psZeroOthers e ℓ m n)
    (hmult : psMedCount e i j k ℓ m n + ρ ≤ d + 1) :
    psSplineOnTriangle T i j k ℓ m n ∈ psSplineSpace T ρ d :=
  (psSplineOnTriangle_twoPiece_and_mem T hd e he hmult).choose_spec.choose_spec.2.2.2.2.2.1

/-- On every open Powell--Sabin micro-triangle `(powellSabinSplit T τ).openSimplex`, any
single-midpoint `psSplineFun T i j k ℓ m n` (`3 ≤ i + j + k + ℓ + m + n`) equals
`psRawSpline T i j k ℓ m n`. -/
theorem psSplineFun_eq_psRawSpline_on_openSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (hsingle : IsSingleMidpoint ℓ m n)
    (τ : Fin 6) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (powellSabinSplit T τ).openSimplex) :
    psSplineFun T i j k ℓ m n x = psRawSpline T i j k ℓ m n x := by
  have hxc := (powellSabinSplit T τ).openSimplex_subset_closedSimplex hx
  have hxT := powellSabinSplit_subset_closedSimplex T τ hxc
  rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT, psPiecePoly_eval T h3 hsingle τ hx]
  have hnot : ∀ a b : Fin 6, a ≠ b → x ∈ (powellSabinSplit T a).openSimplex →
      x ∉ (powellSabinSplit T b).closedSimplex := fun a b hne hxa ↦
    notMem_closedSimplex_of_mem_openSimplex_of_disjoint
      (SimplexSpline.openSimplex_disjoint_of_ne (isConformalTriangulation_powellSabinSplit T) hne)
      hxa
  dsimp only [psSplineOnTriangle]
  fin_cases τ
  · have hc0 : x ∈ (powellSabinSplit T 0).closedSimplex := hxc
    simp only [hc0, ↓reduceIte]; rfl
  · have hn0 := hnot 1 0 (by decide) hx
    have hc1 : x ∈ (powellSabinSplit T 1).closedSimplex := hxc
    simp only [hn0, hc1, ↓reduceIte]; rfl
  · have hn0 := hnot 2 0 (by decide) hx; have hn1 := hnot 2 1 (by decide) hx
    have hc2 : x ∈ (powellSabinSplit T 2).closedSimplex := hxc
    simp only [hn0, hn1, hc2, ↓reduceIte]; rfl
  · have hn0 := hnot 3 0 (by decide) hx; have hn1 := hnot 3 1 (by decide) hx
    have hn2 := hnot 3 2 (by decide) hx
    have hc3 : x ∈ (powellSabinSplit T 3).closedSimplex := hxc
    simp only [hn0, hn1, hn2, hc3, ↓reduceIte]; rfl
  · have hn0 := hnot 4 0 (by decide) hx; have hn1 := hnot 4 1 (by decide) hx
    have hn2 := hnot 4 2 (by decide) hx; have hn3 := hnot 4 3 (by decide) hx
    have hc4 : x ∈ (powellSabinSplit T 4).closedSimplex := hxc
    simp only [hn0, hn1, hn2, hn3, hc4, ↓reduceIte]; rfl
  · have hn0 := hnot 5 0 (by decide) hx; have hn1 := hnot 5 1 (by decide) hx
    have hn2 := hnot 5 2 (by decide) hx; have hn3 := hnot 5 3 (by decide) hx
    have hn4 := hnot 5 4 (by decide) hx
    simp only [hn0, hn1, hn2, hn3, hn4, ↓reduceIte]; rfl

/-- `psSplineFun T i j k ℓ m n` and `psRawSpline T i j k ℓ m n` have the exact same set integral
over `T.closedSimplex` whenever `3 ≤ i + j + k + ℓ + m + n` and `IsSingleMidpoint ℓ m n`. -/
theorem setIntegral_psSplineFun_eq_psRawSpline
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ m n : ℕ} (h3 : 3 ≤ i + j + k + ℓ + m + n) (hsingle : IsSingleMidpoint ℓ m n) :
    (∫ x in T.closedSimplex, psSplineFun T i j k ℓ m n x) =
      ∫ x in T.closedSimplex, psRawSpline T i j k ℓ m n x :=
  setIntegral_congr_on_openSimplex T (triDomain_powellSabinSplit T) fun τ _ hx ↦
    psSplineFun_eq_psRawSpline_on_openSimplex T h3 hsingle τ hx

/-! ### 3. Bernstein Identity, Edge Knot Insertion, $\mathfrak{S}_3$ Symmetry, and Integrals -/

/-- **Bernstein identity on `T.closedSimplex` (line 681)**: when `(i, j, k) ∈ bernsteinTriples d`,
`psSplineOnTriangle T i j k 0 0 0 = bernsteinOnTriangle T i j k` everywhere on `T.closedSimplex`. -/
theorem psSplineOnTriangle_bernstein (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d i j k : ℕ} (h : (i, j, k) ∈ bernsteinTriples d) :
    psSplineOnTriangle T i j k 0 0 0 = bernsteinOnTriangle T i j k := by
  obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp h
  dsimp only at h1 h2 h3 hsum
  have hs := psSplineOnTriangle_mem_psSplineSpace T (i := i) (j := j) (k := k)
    (ℓ := 0) (m := 0) (n := 0) (ρ := 0) (d := d) (by omega) 0 ⟨rfl, rfl⟩
    (by simp only [psMedCount_zero]; omega)
  rw [psSplineSpace_def] at hs
  have hb := polyOnTriangle_le_splineSpace T (powellSabinSplit T) 0 d
    (bernsteinOnTriangle_mem_polyOnTriangle T h)
  have hcov : ⋃ τ, (powellSabinSplit T τ).closedSimplex = T.closedSimplex := by
    rw [← triDomain_powellSabinSplit T]; ext y; simp [SimplexSpline.mem_triDomain_iff]
  refine eq_of_mem_splineSpace_of_eq_on_openSimplex hcov (powellSabinSplit_subset_closedSimplex T)
    hs hb fun τ x hx ↦ ?_
  have hx_open : x ∈ T.openSimplex := by
    have hm := (mem_powellSabinSplit_openSimplex_iff T τ).mp hx
    rw [psChamber_def] at hm
    rw [mem_openSimplex_iff_baryCoord_pos]; intro s
    fin_cases τ <;> fin_cases s <;> dsimp only at hm ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hxT := T.openSimplex_subset_closedSimplex hx_open
  have hev := psSplineFun_eq_psRawSpline_on_openSimplex T (i := i) (j := j) (k := k)
    (ℓ := 0) (m := 0) (n := 0) (by omega) (Or.inl ⟨rfl, rfl⟩) τ hx
  rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT] at hev
  rw [bernsteinOnTriangle_def, restrictTriangle_apply]
  exact hev.trans (psRawSpline_bernstein_on_openSimplex T h hx_open)

/-- **Edge-midpoint knot insertion in `psSplineSpace` (`\label{eq:Bern-edge}`, lines 701--707)**:
all three Bernstein edge-midpoint knot insertion identities hold everywhere on `T.closedSimplex` for
every `r ≥ 1`. -/
theorem psSplineOnTriangle_bernstein_edge (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    psSplineOnTriangle T 1 (r + 1) (r + 1) 0 0 0 =
      (1 / 2 : ℝ) • (psSplineOnTriangle T 1 r (r + 1) 0 1 0 +
        psSplineOnTriangle T 1 (r + 1) r 0 1 0) ∧
    psSplineOnTriangle T (r + 1) 1 (r + 1) 0 0 0 =
      (1 / 2 : ℝ) • (psSplineOnTriangle T (r + 1) 1 r 0 0 1 +
        psSplineOnTriangle T r 1 (r + 1) 0 0 1) ∧
    psSplineOnTriangle T (r + 1) (r + 1) 1 0 0 0 =
      (1 / 2 : ℝ) • (psSplineOnTriangle T r (r + 1) 1 1 0 0 +
        psSplineOnTriangle T (r + 1) r 1 1 0 0) := by
  have hcov : ⋃ τ, (powellSabinSplit T τ).closedSimplex = T.closedSimplex := by
    rw [← triDomain_powellSabinSplit T]; ext y; simp [SimplexSpline.mem_triDomain_iff]
  have hraw := psRawSpline_bernstein_edge T r
  have hedge : ∀ (i₀ j₀ k₀ i₁ j₁ k₁ ℓ₁ m₁ n₁ i₂ j₂ k₂ ℓ₂ m₂ n₂ : ℕ) (e : Fin 3)
      (he₀ : psZeroOthers e 0 0 0)
      (he₁ : psZeroOthers e ℓ₁ m₁ n₁)
      (he₂ : psZeroOthers e ℓ₂ m₂ n₂)
      (hd₀ : i₀ + j₀ + k₀ + 0 + 0 + 0 = 2 * r + 3)
      (hd₁ : i₁ + j₁ + k₁ + ℓ₁ + m₁ + n₁ = 2 * r + 3)
      (hd₂ : i₂ + j₂ + k₂ + ℓ₂ + m₂ + n₂ = 2 * r + 3)
      (hm₀ : psMedCount e i₀ j₀ k₀ 0 0 0 + 0 ≤ 2 * r + 1)
      (hm₁ : psMedCount e i₁ j₁ k₁ ℓ₁ m₁ n₁ + 0 ≤ 2 * r + 1)
      (hm₂ : psMedCount e i₂ j₂ k₂ ℓ₂ m₂ n₂ + 0 ≤ 2 * r + 1)
      (hs₁ : IsSingleMidpoint ℓ₁ m₁ n₁) (hs₂ : IsSingleMidpoint ℓ₂ m₂ n₂)
      (hpt : ∀ x, psRawSpline T i₀ j₀ k₀ 0 0 0 x =
        (1 / 2 : ℝ) * (psRawSpline T i₁ j₁ k₁ ℓ₁ m₁ n₁ x + psRawSpline T i₂ j₂ k₂ ℓ₂ m₂ n₂ x)),
      psSplineOnTriangle T i₀ j₀ k₀ 0 0 0 =
        (1 / 2 : ℝ) • (psSplineOnTriangle T i₁ j₁ k₁ ℓ₁ m₁ n₁ +
          psSplineOnTriangle T i₂ j₂ k₂ ℓ₂ m₂ n₂) := by
    intro i₀ j₀ k₀ i₁ j₁ k₁ ℓ₁ m₁ n₁ i₂ j₂ k₂ ℓ₂ m₂ n₂ e he₀ he₁ he₂ hd₀ hd₁ hd₂ hm₀ hm₁ hm₂
      hs₁ hs₂ hpt
    have hL := psSplineOnTriangle_mem_psSplineSpace T hd₀ e he₀ hm₀
    have h1 := psSplineOnTriangle_mem_psSplineSpace T hd₁ e he₁ hm₁
    have h2 := psSplineOnTriangle_mem_psSplineSpace T hd₂ e he₂ hm₂
    rw [psSplineSpace_def] at hL h1 h2
    refine eq_of_mem_splineSpace_of_eq_on_openSimplex hcov (powellSabinSplit_subset_closedSimplex T)
      hL (Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ h1 h2)) fun τ x hx ↦ ?_
    have hxT := powellSabinSplit_subset_closedSimplex T τ
      ((powellSabinSplit T τ).openSimplex_subset_closedSimplex hx)
    have eL := psSplineFun_eq_psRawSpline_on_openSimplex T (i := i₀) (j := j₀) (k := k₀)
      (ℓ := 0) (m := 0) (n := 0) (by omega) (Or.inl ⟨rfl, rfl⟩) τ hx
    have e1 := psSplineFun_eq_psRawSpline_on_openSimplex T (i := i₁) (j := j₁) (k := k₁)
      (ℓ := ℓ₁) (m := m₁) (n := n₁) (by omega) hs₁ τ hx
    have e2 := psSplineFun_eq_psRawSpline_on_openSimplex T (i := i₂) (j := j₂) (k := k₂)
      (ℓ := ℓ₂) (m := m₂) (n := n₂) (by omega) hs₂ τ hx
    simp only [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT] at eL e1 e2
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, eL, e1, e2]
    exact hpt x
  exact ⟨hedge 1 (r + 1) (r + 1) 1 r (r + 1) 0 1 0 1 (r + 1) r 0 1 0 1
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by omega) (by omega) (by omega)
      (by dsimp [psMedCount]; omega) (by dsimp [psMedCount]; omega) (by dsimp [psMedCount]; omega)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun x ↦ (hraw x).1),
    hedge (r + 1) 1 (r + 1) (r + 1) 1 r 0 0 1 r 1 (r + 1) 0 0 1 2
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by omega) (by omega) (by omega)
      (by dsimp [psMedCount]; omega) (by dsimp [psMedCount]; omega) (by dsimp [psMedCount]; omega)
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun x ↦ (hraw x).2.1),
    hedge (r + 1) (r + 1) 1 r (r + 1) 1 1 0 0 (r + 1) r 1 1 0 0 0
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by omega) (by omega) (by omega)
      (by dsimp [psMedCount]; omega) (by dsimp [psMedCount]; omega) (by dsimp [psMedCount]; omega)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (fun x ↦ (hraw x).2.2)⟩

end PowellSabinSplines

end Papers.arxiv_2412_06678
