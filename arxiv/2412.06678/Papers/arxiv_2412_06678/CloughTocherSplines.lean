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
# Clough--Tocher Normalized Simplex Splines, Piece Polynomials, and Knot Insertion

This module formalizes the Clough--Tocher simplex splines $\mathcal{N}(i, j, k, \ell)$ from
Section 3 (`\label{sec:CT-split}`, lines 506--533) of Eddargani, Manni, and Speleers
(`arXiv:2412.06678`) under standard Lean axioms:

1. **Clough--Tocher knot tuples and raw recurrence splines**:
   `ctKnots`, `ctRawSpline`, Bernstein agreement on `T.openSimplex`, central knot insertion on
   `ℝ²`, and open micro-triangle polynomiality `exists_piecePoly_ctRawSpline` via Micchelli
   recurrence.
2. **Continuous macro-element lifting and $C^\rho$ smoothness**:
   `ctPiecePoly`, `knotCountOnLine_ctKnots_medianLine`, `dvd_ctPiecePoly_across_median`,
   `ctSplineOnTriangle`, `ctSplineFun`, and `ctSplineOnTriangle_mem_ctSplineSpace`.
3. **Bernstein identity, central knot insertion, $\mathfrak{S}_3$ symmetry, and exact integrals**:
   `ctSplineOnTriangle_bernstein`,
   `ctSplineOnTriangle_bernstein_central`,
   `permOnTriangle_ctSplineOnTriangle`, and `setIntegral_ctCentralSplines`.

## Main declarations

- `Papers.arxiv_2412_06678.ctKnots`, `Papers.arxiv_2412_06678.ctRawSpline`,
  `Papers.arxiv_2412_06678.exists_piecePoly_ctRawSpline`,
  `Papers.arxiv_2412_06678.ctPiecePoly`,
  `Papers.arxiv_2412_06678.dvd_ctPiecePoly_across_median`.
- `Papers.arxiv_2412_06678.ctSplineOnTriangle`, `Papers.arxiv_2412_06678.ctSplineFun`,
  `Papers.arxiv_2412_06678.ctSplineOnTriangle_mem_ctSplineSpace`.
- `Papers.arxiv_2412_06678.ctSplineOnTriangle_bernstein`,
  `Papers.arxiv_2412_06678.ctSplineOnTriangle_bernstein_central`,
  `Papers.arxiv_2412_06678.permOnTriangle_ctSplineOnTriangle`,
  `Papers.arxiv_2412_06678.setIntegral_ctCentralSplines`.

## Source correspondence

- `EMS_MCOM_final.tex`, equations `\label{eq:CT-graphic}` (line 509),
  `\label{eq:Bernstein}` (line 515), and `\label{eq:Bern-central}` (line 531).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset MeasureTheory Set

section CloughTocherSplines

/-- Knot tuple $\mathcal{P} = \{p_0[i], p_1[j], p_2[k], p_c[\ell]\}$ on `T` of length
`(i + j + k + ℓ - 3) + 3`. -/
noncomputable def ctKnots (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ : ℕ) : Fin ((i + j + k + ℓ - 3) + 3) → EuclideanSpace ℝ (Fin 2) := fun m ↦
  if m.val < i then T.points 0
  else if m.val < i + j then T.points 1
  else if m.val < i + j + k then T.points 2
  else Quadrature.type0Point T

theorem ctKnots_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k ℓ : ℕ)
    (m : Fin ((i + j + k + ℓ - 3) + 3)) :
    ctKnots T i j k ℓ m =
      if m.val < i then T.points 0
      else if m.val < i + j then T.points 1
      else if m.val < i + j + k then T.points 2
      else Quadrature.type0Point T := by rfl

/-- Raw recurrence-normalized Clough--Tocher simplex spline $\mathcal{N}(i, j, k, \ell)$ on `ℝ²`. -/
noncomputable def ctRawSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  normAreaSpline T (ctKnots T i j k ℓ)

theorem ctRawSpline_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k ℓ : ℕ) :
    ctRawSpline T i j k ℓ = normAreaSpline T (ctKnots T i j k ℓ) := by rfl

private lemma points_ne_type0Point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : Fin 3) : T.points a ≠ Quadrature.type0Point T := fun h ↦ by
  have hb := congrArg (baryCoord T a) h
  rw [baryCoord_points, baryCoord_type0Point] at hb
  norm_num at hb

private lemma ctKnots_Distinct (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.points 0 ≠ T.points 1 ∧ T.points 0 ≠ T.points 2 ∧ T.points 1 ≠ T.points 2 ∧
    T.points 0 ≠ Quadrature.type0Point T ∧ T.points 1 ≠ Quadrature.type0Point T ∧
    T.points 2 ≠ Quadrature.type0Point T :=
  ⟨T.independent.injective.ne (by decide), T.independent.injective.ne (by decide),
    T.independent.injective.ne (by decide), points_ne_type0Point T 0,
    points_ne_type0Point T 1, points_ne_type0Point T 2⟩

private lemma normAreaSpline_congr_deg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (K : Fin (d₂ + 3) → EuclideanSpace ℝ (Fin 2)) :
    normAreaSpline T (K ∘ finCongr (congrArg (· + 3) hd)) = normAreaSpline T K := by
  subst hd; rfl

private lemma card_filter_val_Ico {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun m : Fin N ↦ a ≤ m.val ∧ m.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  exact Finset.card_bij (fun m _ ↦ m.val)
    (fun m hm ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩)

/-- Exact knot multiplicities of `ctKnots T i j k ℓ` (`3 ≤ i + j + k + ℓ`) at `T.points 0`,
`T.points 1`, `T.points 2`, `Quadrature.type0Point T`, and any other point of `ℝ²`. -/
theorem card_filter_ctKnots (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) :
    by classical exact
      (Finset.univ.filter fun m ↦ ctKnots T i j k ℓ m = T.points 0).card = i ∧
      (Finset.univ.filter fun m ↦ ctKnots T i j k ℓ m = T.points 1).card = j ∧
      (Finset.univ.filter fun m ↦ ctKnots T i j k ℓ m = T.points 2).card = k ∧
      (Finset.univ.filter fun m ↦ ctKnots T i j k ℓ m = Quadrature.type0Point T).card = ℓ ∧
      ∀ q, q ≠ T.points 0 → q ≠ T.points 1 → q ≠ T.points 2 → q ≠ Quadrature.type0Point T →
        (Finset.univ.filter fun m ↦ ctKnots T i j k ℓ m = q).card = 0 := by
  classical
  obtain ⟨h01, h02, h12, h0c, h1c, h2c⟩ := ctKnots_Distinct T
  set N := (i + j + k + ℓ - 3) + 3
  have hN : N = i + j + k + ℓ := by omega
  have hf0 : (Finset.univ.filter fun m : Fin N ↦ ctKnots T i j k ℓ m = T.points 0) =
      Finset.univ.filter (fun m : Fin N ↦ 0 ≤ m.val ∧ m.val < i) := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ctKnots_def, zero_le]
    by_cases hm0 : m < i
    · simp [hm0]
    · by_cases hm1 : m < i + j
      · simp [hm0, hm1, h01.symm]
      · by_cases hm2 : m < i + j + k <;> simp [hm0, hm1, hm2, h02.symm, h0c.symm]
  have hf1 : (Finset.univ.filter fun m : Fin N ↦ ctKnots T i j k ℓ m = T.points 1) =
      Finset.univ.filter (fun m : Fin N ↦ i ≤ m.val ∧ m.val < i + j) := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ctKnots_def]
    by_cases hm0 : m < i
    · simp [hm0, h01, show ¬ i ≤ m by omega]
    · by_cases hm1 : m < i + j
      · simp [hm0, hm1, show i ≤ m by omega]
      · by_cases hm2 : m < i + j + k <;> simp [hm0, hm1, hm2, h12.symm, h1c.symm]
  have hf2 : (Finset.univ.filter fun m : Fin N ↦ ctKnots T i j k ℓ m = T.points 2) =
      Finset.univ.filter (fun m : Fin N ↦ i + j ≤ m.val ∧ m.val < i + j + k) := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ctKnots_def]
    by_cases hm0 : m < i
    · simp [hm0, h02, show ¬ i + j ≤ m by omega]
    · by_cases hm1 : m < i + j
      · simp [hm0, hm1, h12, show ¬ i + j ≤ m by omega]
      · by_cases hm2 : m < i + j + k <;>
          simp [hm0, hm1, hm2, show i + j ≤ m by omega, h2c.symm]
  have hfc : (Finset.univ.filter fun m : Fin N ↦ ctKnots T i j k ℓ m = Quadrature.type0Point T) =
      Finset.univ.filter (fun m : Fin N ↦ i + j + k ≤ m.val ∧ m.val < N) := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ctKnots_def, hm, and_true]
    by_cases hm0 : m < i
    · simp [hm0, h0c, show ¬ i + j + k ≤ m by omega]
    · by_cases hm1 : m < i + j
      · simp [hm0, hm1, h1c, show ¬ i + j + k ≤ m by omega]
      · by_cases hm2 : m < i + j + k
        · simp [hm0, hm1, hm2, h2c, show ¬ i + j + k ≤ m by omega]
        · simp [hm0, hm1, hm2, show i + j + k ≤ m by omega]
  refine ⟨?_, ?_, ?_, ?_, fun q hq0 hq1 hq2 hqc ↦ ?_⟩
  · rw [hf0, card_filter_val_Ico (by omega)]; omega
  · rw [hf1, card_filter_val_Ico (by omega)]; omega
  · rw [hf2, card_filter_val_Ico (by omega)]; omega
  · rw [hfc, card_filter_val_Ico le_rfl]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; rw [ctKnots_def]
    split_ifs <;> simp [Ne.symm hq0, Ne.symm hq1, Ne.symm hq2, Ne.symm hqc]

/-- Every knot of `ctKnots T i j k ℓ` lies in `T.closedSimplex`. -/
theorem ctKnots_mem_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ : ℕ) (m : Fin ((i + j + k + ℓ - 3) + 3)) :
    ctKnots T i j k ℓ m ∈ T.closedSimplex := by
  rw [ctKnots_def]
  split_ifs
  · exact T.point_mem_closedSimplex 0
  · exact T.point_mem_closedSimplex 1
  · exact T.point_mem_closedSimplex 2
  · exact Quadrature.type0Point_mem_closedSimplex T

/-- When `ℓ = 0` and `(i, j, k) ∈ bernsteinTriples d`, `ctRawSpline T i j k 0` agrees with
`bernsteinFun T i j k` at every point of `T.openSimplex`. -/
theorem ctRawSpline_bernstein_on_openSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d i j k : ℕ} (h : (i, j, k) ∈ bernsteinTriples d)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.openSimplex) :
    ctRawSpline T i j k 0 x = bernsteinFun T i j k x := by
  classical
  obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp h
  dsimp only at h1 h2 h3 hsum
  obtain ⟨ci, cj, ck, _, _⟩ := card_filter_ctKnots T (i := i) (j := j) (k := k) (ℓ := 0) (by omega)
  have hval := normAreaSpline_vertexKnots_eq_bernsteinFun T T (d := i + j + k + 0 - 3)
    (a := i) (b := j) (c := k)
    (mem_bernsteinTriples_iff.mpr ⟨h1, h2, h3, by dsimp only; omega⟩)
    (ctKnots T i j k 0) ci cj ck hx
  rw [div_self (triAreaOf_pos T).ne', one_mul] at hval
  exact hval

/-- **Central knot insertion on $\Delta_{\mathrm{CT}}$**: inserting `type0Point T` into
`ctRawSpline T (r + 1) (r + 1) (r + 1) 0` yields the average of the three symmetric central
splines on all of `ℝ²`. -/
theorem ctRawSpline_bernstein_central (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ctRawSpline T (r + 1) (r + 1) (r + 1) 0 x =
      (1 / 3 : ℝ) * (ctRawSpline T r (r + 1) (r + 1) 1 x +
        ctRawSpline T (r + 1) r (r + 1) 1 x +
        ctRawSpline T (r + 1) (r + 1) r 1 x) := by
  classical
  obtain ⟨h01, h02, h12, h0c, h1c, h2c⟩ := ctKnots_Distinct T
  have hd0 : (r + 1) + (r + 1) + (r + 1) + 0 - 3 = 3 * r := by omega
  set K := ctKnots T (r + 1) (r + 1) (r + 1) 0
  let A₀ := Finset.univ.filter fun m ↦ K m = T.points 0
  let A₁ := Finset.univ.filter fun m ↦ K m = T.points 1
  let A₂ := Finset.univ.filter fun m ↦ K m = T.points 2
  obtain ⟨c0', c1', c2', _, _⟩ := card_filter_ctKnots T (i := r + 1) (j := r + 1) (k := r + 1)
    (ℓ := 0) (by omega)
  have c0 : A₀.card = r + 1 := c0'
  have c1 : A₁.card = r + 1 := c1'
  have c2 : A₂.card = r + 1 := c2'
  have hdisj01 : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun _ _ a b ↦ h01 (a ▸ b)
  have hdisj012 : Disjoint (A₀ ∪ A₁) A₂ := Finset.disjoint_left.mpr fun m hm h2 ↦ by
    rcases Finset.mem_union.mp hm with h0 | h1
    · exact h02 ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h2).2)
    · exact h12 ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
  have huniv : A₀ ∪ A₁ ∪ A₂ = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
        c0, c1, c2, Finset.card_univ, Fintype.card_fin]; omega)
  let w : ℝ := 1 / (3 * ((r : ℝ) + 1))
  have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hγ1 : ∑ _ : Fin (((r + 1) + (r + 1) + (r + 1) + 0 - 3) + 3), w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd0, nsmul_eq_mul]
    dsimp [w]; push_cast; field_simp [hr1_ne]
  have hγy : ∑ m, w • K m = Quadrature.type0Point T := by
    rw [← huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01,
      Finset.sum_congr rfl (s₁ := A₀) (g := fun _ ↦ w • T.points 0)
        (fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]),
      Finset.sum_congr rfl (s₁ := A₁) (g := fun _ ↦ w • T.points 1)
        (fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]),
      Finset.sum_congr rfl (s₁ := A₂) (g := fun _ ↦ w • T.points 2)
        (fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]),
      Finset.sum_const, Finset.sum_const, Finset.sum_const, c0, c1, c2,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, smul_smul, smul_smul]
    simp only [Nat.cast_add, Nat.cast_one]
    have hw_mul : ((r : ℝ) + 1) * w = 1 / 3 := by dsimp [w]; field_simp [hr1_ne]
    rw [hw_mul, Quadrature.type0Point_def, Quadrature.triPoint_def, Fin.sum_univ_three]
  rw [ctRawSpline_def, normAreaSpline_knotInsertion T K (Quadrature.type0Point T) x (fun _ ↦ w)
    hγ1 hγy, ← huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  have hupd_card : ∀ (m : Fin _) (q : EuclideanSpace ℝ (Fin 2)),
      (Finset.univ.filter fun s ↦ Function.update K m (Quadrature.type0Point T) s = q).card =
        ((Finset.univ.filter fun s ↦ K s = q).erase m).card +
          (if Quadrature.type0Point T = q then 1 else 0) := fun m q ↦ by
    have hsplit : (Finset.univ.filter fun s ↦
        Function.update K m (Quadrature.type0Point T) s = q) =
        ((Finset.univ.filter fun s ↦ K s = q).erase m) ∪
          (if Quadrature.type0Point T = q then {m} else ∅) := by
      ext s; by_cases hsm : s = m
      · subst hsm; by_cases hq : Quadrature.type0Point T = q <;> simp [hq]
      · by_cases hq : Quadrature.type0Point T = q <;> simp [hsm, hq]
    have hdisj : Disjoint ((Finset.univ.filter fun s ↦ K s = q).erase m)
        (if Quadrature.type0Point T = q then {m} else ∅) := by
      by_cases hq : Quadrature.type0Point T = q <;> simp [hq]
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    by_cases hq : Quadrature.type0Point T = q <;> simp [hq]
  have hcast_spline : ∀ (i' j' k' : ℕ) (hd : i' + j' + k' + 1 - 3 =
      (r + 1) + (r + 1) + (r + 1) + 0 - 3) (m : Fin _)
      (hmatch : ∀ q, (Finset.univ.filter fun s ↦
          Function.update K m (Quadrature.type0Point T) s = q).card =
        (Finset.univ.filter fun s ↦ ctKnots T i' j' k' 1 s = q).card),
      normAreaSpline T (Function.update K m (Quadrature.type0Point T)) x =
        ctRawSpline T i' j' k' 1 x := by
    intro i' j' k' hd m hmatch
    let e : Fin ((i' + j' + k' + 1 - 3) + 3) ≃
        Fin (((r + 1) + (r + 1) + (r + 1) + 0 - 3) + 3) := finCongr (congrArg (· + 3) hd)
    rw [← congrFun (normAreaSpline_congr_deg T hd
      (Function.update K m (Quadrature.type0Point T))) x, ctRawSpline_def]
    refine normAreaSpline_eq_of_card_filter_eq T _ _ (fun q ↦ ?_) x
    rw [← hmatch q]
    exact Finset.card_bij (fun s _ ↦ e s)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.comp_apply, e] using (Finset.mem_filter.mp hs).2⟩,
        e.apply_symm_apply s⟩)
  obtain ⟨_, _, _, _, cother0⟩ := card_filter_ctKnots T (i := r + 1) (j := r + 1) (k := r + 1)
    (ℓ := 0) (by omega)
  have hs0 : ∀ m ∈ A₀, normAreaSpline T (Function.update K m (Quadrature.type0Point T)) x =
      ctRawSpline T r (r + 1) (r + 1) 1 x := fun m hm ↦ by
    have hm0 : K m = T.points 0 := (Finset.mem_filter.mp hm).2
    obtain ⟨d0, d1, d2, dc, dother⟩ := card_filter_ctKnots T (i := r) (j := r + 1) (k := r + 1)
      (ℓ := 1) (by omega)
    refine hcast_spline r (r + 1) (r + 1) (by omega) m fun q ↦ ?_
    rw [hupd_card]
    by_cases hq0 : q = T.points 0
    · subst hq0; have her := Finset.card_erase_add_one hm; rw [c0] at her
      change (A₀.erase m).card + _ = _
      simp only [h0c.symm, ↓reduceIte, d0]; omega
    · by_cases hq1 : q = T.points 1
      · subst hq1
        rw [Finset.erase_eq_of_notMem (by simp [hm0, h01]), c1', d1]; simp [h1c.symm]
      · by_cases hq2 : q = T.points 2
        · subst hq2
          rw [Finset.erase_eq_of_notMem (by simp [hm0, h02]), c2', d2]; simp [h2c.symm]
        · by_cases hqc : q = Quadrature.type0Point T
          · subst hqc
            have h0c_card : (Finset.univ.filter fun s ↦ K s = Quadrature.type0Point T) = ∅ := by
              rw [← Finset.card_eq_zero]
              exact (card_filter_ctKnots T (i := r + 1) (j := r + 1) (k := r + 1) (ℓ := 0)
                (by omega)).2.2.2.1
            rw [h0c_card, dc]; simp
          · have he : (Finset.univ.filter fun s ↦ K s = q) = ∅ := by
              rw [← Finset.card_eq_zero]; exact cother0 q hq0 hq1 hq2 hqc
            rw [he, dother q hq0 hq1 hq2 hqc]; simp [Ne.symm hqc]
  have hs1 : ∀ m ∈ A₁, normAreaSpline T (Function.update K m (Quadrature.type0Point T)) x =
      ctRawSpline T (r + 1) r (r + 1) 1 x := fun m hm ↦ by
    have hm1 : K m = T.points 1 := (Finset.mem_filter.mp hm).2
    obtain ⟨d0, d1, d2, dc, dother⟩ := card_filter_ctKnots T (i := r + 1) (j := r) (k := r + 1)
      (ℓ := 1) (by omega)
    refine hcast_spline (r + 1) r (r + 1) (by omega) m fun q ↦ ?_
    rw [hupd_card]
    by_cases hq0 : q = T.points 0
    · subst hq0
      rw [Finset.erase_eq_of_notMem (by simp [hm1, h01.symm]), c0', d0]; simp [h0c.symm]
    · by_cases hq1 : q = T.points 1
      · subst hq1; have her := Finset.card_erase_add_one hm; rw [c1] at her
        change (A₁.erase m).card + _ = _
        simp only [h1c.symm, ↓reduceIte, d1]; omega
      · by_cases hq2 : q = T.points 2
        · subst hq2
          rw [Finset.erase_eq_of_notMem (by simp [hm1, h12]), c2', d2]; simp [h2c.symm]
        · by_cases hqc : q = Quadrature.type0Point T
          · subst hqc
            have h0c_card : (Finset.univ.filter fun s ↦ K s = Quadrature.type0Point T) = ∅ := by
              rw [← Finset.card_eq_zero]
              exact (card_filter_ctKnots T (i := r + 1) (j := r + 1) (k := r + 1) (ℓ := 0)
                (by omega)).2.2.2.1
            rw [h0c_card, dc]; simp
          · have he : (Finset.univ.filter fun s ↦ K s = q) = ∅ := by
              rw [← Finset.card_eq_zero]; exact cother0 q hq0 hq1 hq2 hqc
            rw [he, dother q hq0 hq1 hq2 hqc]; simp [Ne.symm hqc]
  have hs2 : ∀ m ∈ A₂, normAreaSpline T (Function.update K m (Quadrature.type0Point T)) x =
      ctRawSpline T (r + 1) (r + 1) r 1 x := fun m hm ↦ by
    have hm2 : K m = T.points 2 := (Finset.mem_filter.mp hm).2
    obtain ⟨d0, d1, d2, dc, dother⟩ := card_filter_ctKnots T (i := r + 1) (j := r + 1) (k := r)
      (ℓ := 1) (by omega)
    refine hcast_spline (r + 1) (r + 1) r (by omega) m fun q ↦ ?_
    rw [hupd_card]
    by_cases hq0 : q = T.points 0
    · subst hq0
      rw [Finset.erase_eq_of_notMem (by simp [hm2, h02.symm]), c0', d0]; simp [h0c.symm]
    · by_cases hq1 : q = T.points 1
      · subst hq1
        rw [Finset.erase_eq_of_notMem (by simp [hm2, h12.symm]), c1', d1]; simp [h1c.symm]
      · by_cases hq2 : q = T.points 2
        · subst hq2; have her := Finset.card_erase_add_one hm; rw [c2] at her
          change (A₂.erase m).card + _ = _
          simp only [h2c.symm, ↓reduceIte, d2]; omega
        · by_cases hqc : q = Quadrature.type0Point T
          · subst hqc
            have h0c_card : (Finset.univ.filter fun s ↦ K s = Quadrature.type0Point T) = ∅ := by
              rw [← Finset.card_eq_zero]
              exact (card_filter_ctKnots T (i := r + 1) (j := r + 1) (k := r + 1) (ℓ := 0)
                (by omega)).2.2.2.1
            rw [h0c_card, dc]; simp
          · have he : (Finset.univ.filter fun s ↦ K s = q) = ∅ := by
              rw [← Finset.card_eq_zero]; exact cother0 q hq0 hq1 hq2 hqc
            rw [he, dother q hq0 hq1 hq2 hqc]; simp [Ne.symm hqc]
  rw [Finset.sum_congr rfl (s₁ := A₀)
        (g := fun _ ↦ w * ctRawSpline T r (r + 1) (r + 1) 1 x)
        (fun m hm ↦ by rw [hs0 m hm]),
    Finset.sum_congr rfl (s₁ := A₁)
        (g := fun _ ↦ w * ctRawSpline T (r + 1) r (r + 1) 1 x)
        (fun m hm ↦ by rw [hs1 m hm]),
    Finset.sum_congr rfl (s₁ := A₂)
        (g := fun _ ↦ w * ctRawSpline T (r + 1) (r + 1) r 1 x)
        (fun m hm ↦ by rw [hs2 m hm]),
    Finset.sum_const, Finset.sum_const, Finset.sum_const, c0, c1, c2]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  dsimp [w]; field_simp [hr1_ne]

/-- On every open Clough--Tocher micro-triangle `(cloughTocherSplit T m).openSimplex`,
`ctRawSpline T i j k ℓ` (`3 ≤ i + j + k + ℓ`) agrees with a bivariate polynomial of total degree
`≤ i + j + k + ℓ - 3`. -/
theorem exists_piecePoly_ctRawSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) (m : Fin 3) :
    ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (i + j + k + ℓ - 3),
      ∀ x ∈ (cloughTocherSplit T m).openSimplex,
        ctRawSpline T i j k ℓ x = SimplexSpline.polyEval2 P x := by
  classical
  obtain ⟨h01, h02, h12, h0c, h1c, h2c⟩ := ctKnots_Distinct T
  have hopen_sub : (cloughTocherSplit T m).openSimplex ⊆ T.openSimplex := fun x hx ↦ by
    obtain ⟨ha, hb, hc⟩ := (mem_cloughTocherSplit_openSimplex_iff T m).mp hx
    rw [mem_openSimplex_iff_baryCoord_pos]
    intro s
    fin_cases m <;> fin_cases s <;> dsimp only at ha hb hc ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at ha hb hc ⊢ <;> linarith
  have hcase_ℓ0 : ∀ {a b c d : ℕ}, a + b + c = d + 3 →
      ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ∀ x ∈ (cloughTocherSplit T m).openSimplex,
          ctRawSpline T a b c 0 x = SimplexSpline.polyEval2 P x := by
    intro a b c d habc
    by_cases hpos : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c
    · have hbt : (a, b, c) ∈ bernsteinTriples d :=
        mem_bernsteinTriples_iff.mpr ⟨hpos.1, hpos.2.1, hpos.2.2, habc⟩
      obtain ⟨P, hP, hPfun⟩ := SimplexSpline.mem_polyFun2_iff.mp (bernsteinFun_mem_polyFun2 T hbt)
      exact ⟨P, hP, fun x hx ↦
        (ctRawSpline_bernstein_on_openSimplex T hbt (hopen_sub hx)).trans
          (congrFun hPfun.symm x)⟩
    · refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
      simp only [map_zero, Pi.zero_apply, ctRawSpline_def]
      have hxT := (mem_openSimplex_iff_baryCoord_pos T).mp (hopen_sub hx)
      have hzero_edge : ∃ s : Fin 3, ∀ r, baryCoord T s (ctKnots T a b c 0 r) = 0 := by
        by_cases ha0 : a = 0
        · refine ⟨0, fun r ↦ ?_⟩
          subst ha0; rw [ctKnots_def]
          have hlt_all : r.val < b + c := by have := r.2; omega
          simp only [Nat.not_lt_zero, zero_add, ↓reduceIte]
          by_cases hr1 : r.val < b <;> simp [hr1, hlt_all]
        · by_cases hb0 : b = 0
          · refine ⟨1, fun r ↦ ?_⟩
            rw [ctKnots_def]
            have hlt_all : r.val < a + b + c := by have := r.2; omega
            by_cases hr0 : r.val < a
            · simp [hr0]
            · simp [hr0, show ¬ r.val < a + b by omega, hlt_all]
          · have hc0 : c = 0 := by omega
            refine ⟨2, fun r ↦ ?_⟩
            rw [ctKnots_def]
            have hlt_ab : r.val < a + b := by have := r.2; omega
            by_cases hr0 : r.val < a <;> simp [hr0, hlt_ab]
      obtain ⟨s, hs0⟩ := hzero_edge
      refine normAreaSpline_eq_zero_of_notMem_convexHull T fun hmem ↦ (hxT s).ne' ?_
      have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | baryCoord T s z = 0} :=
        ((convex_singleton (0 : ℝ)).affine_preimage (baryCoord T s))
      exact convexHull_min (by rintro _ ⟨r, rfl⟩; exact hs0 r) hconv hmem
  have hcase_cm0 : ∀ {a b c l d : ℕ},
      (match m with | 0 => a | 1 => b | 2 => c) = 0 →
      ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ∀ x ∈ (cloughTocherSplit T m).openSimplex,
          ctRawSpline T a b c l x = SimplexSpline.polyEval2 P x := by
    intro a b c l d hcm0
    refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
    simp only [map_zero, Pi.zero_apply, ctRawSpline_def]
    refine normAreaSpline_eq_zero_of_range_subset_closedSimplex T
      (cloughTocherSplit T (m + 1)) ?_
      (notMem_closedSimplex_of_mem_openSimplex_of_disjoint
        (SimplexSpline.openSimplex_disjoint_of_ne
          (isConformalTriangulation_cloughTocherSplit T) (by fin_cases m <;> decide)) hx)
    rintro _ ⟨r, rfl⟩
    rw [ctKnots_def]
    fin_cases m <;> dsimp only at hcm0 <;> subst hcm0
    · simp only [Nat.not_lt_zero, ↓reduceIte, zero_add]
      split_ifs
      · simpa using (cloughTocherSplit T 1).point_mem_closedSimplex 0
      · simpa using (cloughTocherSplit T 1).point_mem_closedSimplex 1
      · simpa using (cloughTocherSplit T 1).point_mem_closedSimplex 2
    · by_cases hr0 : r.val < a
      · simp only [hr0, ↓reduceIte]
        simpa using (cloughTocherSplit T 2).point_mem_closedSimplex 1
      · simp only [hr0, ↓reduceIte, add_zero]
        split_ifs
        · simpa using (cloughTocherSplit T 2).point_mem_closedSimplex 0
        · simpa using (cloughTocherSplit T 2).point_mem_closedSimplex 2
    · by_cases hr0 : r.val < a
      · simp only [hr0, ↓reduceIte]
        simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 0
      · by_cases hr1 : r.val < a + b
        · simp only [hr0, hr1, ↓reduceIte]
          simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 1
        · simp only [hr0, hr1, ↓reduceIte, add_zero]
          simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 2
  have hcase_cm10 : ∀ {a b c l d : ℕ},
      (match m with | 0 => b | 1 => c | 2 => a) = 0 →
      ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ∀ x ∈ (cloughTocherSplit T m).openSimplex,
          ctRawSpline T a b c l x = SimplexSpline.polyEval2 P x := by
    intro a b c l d hcm10
    refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
    simp only [map_zero, Pi.zero_apply, ctRawSpline_def]
    refine normAreaSpline_eq_zero_of_range_subset_closedSimplex T
      (cloughTocherSplit T (m + 2)) ?_
      (notMem_closedSimplex_of_mem_openSimplex_of_disjoint
        (SimplexSpline.openSimplex_disjoint_of_ne
          (isConformalTriangulation_cloughTocherSplit T) (by fin_cases m <;> decide)) hx)
    rintro _ ⟨r, rfl⟩
    rw [ctKnots_def]
    fin_cases m <;> dsimp only at hcm10 <;> subst hcm10
    · by_cases hr0 : r.val < a
      · simp only [hr0, ↓reduceIte]
        simpa using (cloughTocherSplit T 2).point_mem_closedSimplex 1
      · simp only [hr0, ↓reduceIte, add_zero]
        split_ifs
        · simpa using (cloughTocherSplit T 2).point_mem_closedSimplex 0
        · simpa using (cloughTocherSplit T 2).point_mem_closedSimplex 2
    · by_cases hr0 : r.val < a
      · simp only [hr0, ↓reduceIte]
        simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 0
      · by_cases hr1 : r.val < a + b
        · simp only [hr0, hr1, ↓reduceIte]
          simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 1
        · simp only [hr0, hr1, ↓reduceIte, add_zero]
          simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 2
    · simp only [Nat.not_lt_zero, ↓reduceIte, zero_add]
      split_ifs
      · simpa using (cloughTocherSplit T 1).point_mem_closedSimplex 0
      · simpa using (cloughTocherSplit T 1).point_mem_closedSimplex 1
      · simpa using (cloughTocherSplit T 1).point_mem_closedSimplex 2
  set d := i + j + k + ℓ - 3 with hd_def
  have hsum : i + j + k + ℓ = d + 3 := by omega
  clear_value d
  induction d generalizing i j k ℓ with
  | zero =>
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · exact hcase_ℓ0 (by omega)
    · let cm := match m with | 0 => i | 1 => j | 2 => k
      let cm1 := match m with | 0 => j | 1 => k | 2 => i
      by_cases hcm0 : cm = 0
      · exact hcase_cm0 hcm0
      · by_cases hcm10 : cm1 = 0
        · exact hcase_cm10 hcm10
        · refine ⟨MvPolynomial.C 3, by rw [MvPolynomial.mem_restrictTotalDegree]; simp,
            fun x hx ↦ ?_⟩
          rw [SimplexSpline.polyEval2_apply, MvPolynomial.eval_C, ctRawSpline_def]
          obtain ⟨ci, cj, ck, cℓ, _⟩ := card_filter_ctKnots T (i := i) (j := j) (k := k) (ℓ := ℓ)
            (by omega)
          have hval : normAreaSpline T (ctKnots T i j k ℓ) x =
              (triAreaOf T / triAreaOf (cloughTocherSplit T m)) *
                bernsteinFun (cloughTocherSplit T m) 1 1 1 x := by
            have h111 : (1, 1, 1) ∈ bernsteinTriples (i + j + k + ℓ - 3) :=
              mem_bernsteinTriples_iff.mpr
                ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; omega⟩
            fin_cases m <;> dsimp only [cm, cm1] at hcm0 hcm10
            · have hi1 : i = 1 := by omega
              have hj1 : j = 1 := by omega
              have hℓ1 : ℓ = 1 := by omega
              exact normAreaSpline_vertexKnots_eq_bernsteinFun T (cloughTocherSplit T 0) h111 _
                (by rw [cloughTocherSplit_points_zero]; simpa [hi1] using ci)
                (by rw [cloughTocherSplit_points_one]; simpa [hj1] using cj)
                (by rw [cloughTocherSplit_points_two]; simpa [hℓ1] using cℓ) hx
            · have hj1 : j = 1 := by omega
              have hk1 : k = 1 := by omega
              have hℓ1 : ℓ = 1 := by omega
              exact normAreaSpline_vertexKnots_eq_bernsteinFun T (cloughTocherSplit T 1) h111 _
                (by rw [cloughTocherSplit_points_zero]; simpa [hj1] using cj)
                (by rw [cloughTocherSplit_points_one]; simpa [hk1] using ck)
                (by rw [cloughTocherSplit_points_two]; simpa [hℓ1] using cℓ) hx
            · have hk1 : k = 1 := by omega
              have hi1 : i = 1 := by omega
              have hℓ1 : ℓ = 1 := by omega
              exact normAreaSpline_vertexKnots_eq_bernsteinFun T (cloughTocherSplit T 2) h111 _
                (by rw [cloughTocherSplit_points_zero]; simpa [hk1] using ck)
                (by rw [cloughTocherSplit_points_one]; simpa [hi1] using ci)
                (by rw [cloughTocherSplit_points_two]; simpa [hℓ1] using cℓ) hx
          rw [hval, triAreaOf_cloughTocherSplit, bernsteinFun_apply]
          have hpos := (triAreaOf_pos T).ne'
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
          field_simp [hpos]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · exact hcase_ℓ0 (by omega)
    · let cm := match m with | 0 => i | 1 => j | 2 => k
      let cm1 := match m with | 0 => j | 1 => k | 2 => i
      by_cases hcm0 : cm = 0
      · exact hcase_cm0 hcm0
      · by_cases hcm10 : cm1 = 0
        · exact hcase_cm10 hcm10
        · set S := cloughTocherSplit T m
          set K := ctKnots T i j k ℓ
          have hinjS : Function.Injective S.points := S.independent.injective
          have hs01 : S.points 0 ≠ S.points 1 := hinjS.ne (by decide)
          have hs02 : S.points 0 ≠ S.points 2 := hinjS.ne (by decide)
          have hs12 : S.points 1 ≠ S.points 2 := hinjS.ne (by decide)
          obtain ⟨ci, cj, ck, cℓ, cother⟩ := card_filter_ctKnots T (i := i) (j := j) (k := k)
            (ℓ := ℓ) h3
          let B₀ := Finset.univ.filter fun s ↦ K s = S.points 0
          let B₁ := Finset.univ.filter fun s ↦ K s = S.points 1
          let B₂ := Finset.univ.filter fun s ↦ K s = S.points 2
          have hB0 : B₀.card = cm := by
            dsimp only [B₀, S, K]; rw [cloughTocherSplit_points_zero]
            fin_cases m <;> dsimp only [cm] <;> [exact ci; exact cj; exact ck]
          have hB1 : B₁.card = cm1 := by
            dsimp only [B₁, S, K]; rw [cloughTocherSplit_points_one]
            fin_cases m <;> dsimp only [cm1] <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
                Fin.reduceAdd, zero_add]
            · exact cj
            · exact ck
            · exact ci
          have hB2 : B₂.card = ℓ := by
            dsimp only [B₂, S, K]; rw [cloughTocherSplit_points_two]; exact cℓ
          obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by rw [hB0]; omega : 0 < B₀.card)
          obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by rw [hB1]; omega : 0 < B₁.card)
          obtain ⟨s₂, hs₂⟩ := Finset.card_pos.mp (by rw [hB2]; omega : 0 < B₂.card)
          have hd_eq : d + 1 = i + j + k + ℓ - 3 := by omega
          let eK : Fin ((d + 1) + 3) ≃ Fin ((i + j + k + ℓ - 3) + 3) :=
            finCongr (congrArg (· + 3) hd_eq)
          have hKpos : SimplexSpline.hasPositiveArea (K ∘ eK) := ⟨eK.symm s₀, eK.symm s₁,
            eK.symm s₂, by
              simp only [Function.comp_apply, eK.apply_symm_apply,
                (Finset.mem_filter.mp hs₀).2, (Finset.mem_filter.mp hs₁).2,
                (Finset.mem_filter.mp hs₂).2]
              exact signedArea_points_ne_zero S⟩
          let i₀ := match m with | 0 => i - 1 | 1 => i | 2 => i
          let j₀ := match m with | 0 => j | 1 => j - 1 | 2 => j
          let k₀ := match m with | 0 => k | 1 => k | 2 => k - 1
          let i₁ := match m with | 0 => i | 1 => i | 2 => i - 1
          let j₁ := match m with | 0 => j - 1 | 1 => j | 2 => j
          let k₁ := match m with | 0 => k | 1 => k - 1 | 2 => k
          have hsum0 : i₀ + j₀ + k₀ + ℓ = d + 3 := by
            fin_cases m <;> dsimp only [i₀, j₀, k₀, cm] at hcm0 ⊢ <;> omega
          have hsum1 : i₁ + j₁ + k₁ + ℓ = d + 3 := by
            fin_cases m <;> dsimp only [i₁, j₁, k₁, cm1] at hcm10 ⊢ <;> omega
          have hsum2 : i + j + k + (ℓ - 1) = d + 3 := by omega
          obtain ⟨P₀, hP₀, hP₀_ev⟩ := ih (i := i₀) (j := j₀) (k := k₀) (ℓ := ℓ)
            (by omega) (by omega) hsum0
          obtain ⟨P₁, hP₁, hP₁_ev⟩ := ih (i := i₁) (j := j₁) (k := k₁) (ℓ := ℓ)
            (by omega) (by omega) hsum1
          obtain ⟨P₂, hP₂, hP₂_ev⟩ := ih (i := i) (j := j) (k := k) (ℓ := ℓ - 1)
            (by omega) (by omega) hsum2
          let Q : MvPolynomial (Fin 2) ℝ :=
            SimplexSpline.affineToMvPoly (baryCoord S 0) * P₀ +
            SimplexSpline.affineToMvPoly (baryCoord S 1) * P₁ +
            SimplexSpline.affineToMvPoly (baryCoord S 2) * P₂
          have hmul_deg : ∀ (ℓ' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) {R : MvPolynomial (Fin 2) ℝ},
              R ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d →
              SimplexSpline.affineToMvPoly ℓ' * R ∈
                MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d + 1) := fun ℓ' {R} hR ↦ by
            rw [MvPolynomial.mem_restrictTotalDegree] at hR ⊢
            have hℓ' := SimplexSpline.totalDegree_affineToMvPoly_le ℓ'
            exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
          refine ⟨Q, Submodule.add_mem _ (Submodule.add_mem _
            (hmul_deg _ hP₀) (hmul_deg _ hP₁)) (hmul_deg _ hP₂), fun x hx ↦ ?_⟩
          let C₀ := Finset.univ.filter fun s : Fin ((d + 1) + 3) ↦ (K ∘ eK) s = S.points 0
          let C₁ := Finset.univ.filter fun s : Fin ((d + 1) + 3) ↦ (K ∘ eK) s = S.points 1
          let C₂ := Finset.univ.filter fun s : Fin ((d + 1) + 3) ↦ (K ∘ eK) s = S.points 2
          have hC_card : ∀ q, (Finset.univ.filter fun s ↦ (K ∘ eK) s = q).card =
              (Finset.univ.filter fun s ↦ K s = q).card := fun q ↦
            Finset.card_bij (fun s _ ↦ eK s)
              (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
              (fun _ _ _ _ h ↦ eK.injective h)
              (fun s hs ↦ ⟨eK.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [Function.comp_apply] using (Finset.mem_filter.mp hs).2⟩,
                eK.apply_symm_apply s⟩)
          have hC0 : C₀.card = cm := (hC_card (S.points 0)).trans hB0
          have hC1 : C₁.card = cm1 := (hC_card (S.points 1)).trans hB1
          have hC2 : C₂.card = ℓ := (hC_card (S.points 2)).trans hB2
          have hd01 : Disjoint C₀ C₁ := Finset.disjoint_filter.mpr fun _ _ a b ↦ hs01 (a ▸ b)
          have hd012 : Disjoint (C₀ ∪ C₁) C₂ := Finset.disjoint_left.mpr fun s hs h2 ↦ by
            rcases Finset.mem_union.mp hs with h0 | h1
            · exact hs02 ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h2).2)
            · exact hs12 ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
          let β : Fin ((d + 1) + 3) → ℝ := fun s ↦
            if (K ∘ eK) s = S.points 0 then baryCoord S 0 x / (cm : ℝ)
            else if (K ∘ eK) s = S.points 1 then baryCoord S 1 x / (cm1 : ℝ)
            else if (K ∘ eK) s = S.points 2 then baryCoord S 2 x / (ℓ : ℝ)
            else 0
          have hβ_supp : ∀ {M : Type} [AddCommMonoid M] (f : Fin ((d + 1) + 3) → M),
              (∀ s, s ∉ C₀ ∪ C₁ ∪ C₂ → f s = 0) →
              ∑ s, f s = ∑ s ∈ C₀, f s + ∑ s ∈ C₁, f s + ∑ s ∈ C₂, f s := fun f hf ↦ by
            rw [← Finset.sum_subset (Finset.subset_univ (C₀ ∪ C₁ ∪ C₂)) (fun s _ hs ↦ hf s hs),
              Finset.sum_union hd012, Finset.sum_union hd01]
          have hβ_out : ∀ s, s ∉ C₀ ∪ C₁ ∪ C₂ → β s = 0 := fun s hs ↦ by
            simp only [C₀, C₁, C₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, not_or] at hs
            simp only [β, hs.1.1, hs.1.2, hs.2, ↓reduceIte]
          have hcm_ne : (cm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcm0
          have hcm1_ne : (cm1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcm10
          have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hβ1 : ∑ s, β s = 1 := by
            rw [hβ_supp β hβ_out,
              Finset.sum_congr rfl (s₁ := C₀) (g := fun _ ↦ baryCoord S 0 x / (cm : ℝ))
                (fun s hs ↦ by simp only [β, (Finset.mem_filter.mp hs).2, ↓reduceIte]),
              Finset.sum_congr rfl (s₁ := C₁) (g := fun _ ↦ baryCoord S 1 x / (cm1 : ℝ))
                (fun s hs ↦ by
                  have h1 := (Finset.mem_filter.mp hs).2
                  simp only [β, h1, hs01.symm, ↓reduceIte]),
              Finset.sum_congr rfl (s₁ := C₂) (g := fun _ ↦ baryCoord S 2 x / (ℓ : ℝ))
                (fun s hs ↦ by
                  have h2 := (Finset.mem_filter.mp hs).2
                  simp only [β, h2, hs02.symm, hs12.symm, ↓reduceIte])]
            simp only [Finset.sum_const, hC0, hC1, hC2, nsmul_eq_mul,
              mul_div_cancel₀ _ hcm_ne, mul_div_cancel₀ _ hcm1_ne, mul_div_cancel₀ _ hℓ_ne]
            simpa [Fin.sum_univ_three, add_assoc] using sum_baryCoord S x
          have hβx : ∑ s, β s • (K ∘ eK) s = x := by
            rw [hβ_supp (fun s ↦ β s • (K ∘ eK) s) (fun s hs ↦ by rw [hβ_out s hs, zero_smul]),
              Finset.sum_congr rfl (s₁ := C₀)
                (g := fun _ ↦ (baryCoord S 0 x / (cm : ℝ)) • S.points 0)
                (fun s hs ↦ by
                  have h0 := (Finset.mem_filter.mp hs).2; simp only [β, h0, ↓reduceIte]),
              Finset.sum_congr rfl (s₁ := C₁)
                (g := fun _ ↦ (baryCoord S 1 x / (cm1 : ℝ)) • S.points 1)
                (fun s hs ↦ by
                  have h1 := (Finset.mem_filter.mp hs).2
                  simp only [β, h1, hs01.symm, ↓reduceIte]),
              Finset.sum_congr rfl (s₁ := C₂)
                (g := fun _ ↦ (baryCoord S 2 x / (ℓ : ℝ)) • S.points 2)
                (fun s hs ↦ by
                  have h2 := (Finset.mem_filter.mp hs).2
                  simp only [β, h2, hs02.symm, hs12.symm, ↓reduceIte])]
            simp only [Finset.sum_const, hC0, hC1, hC2]
            rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
              smul_smul, smul_smul, smul_smul,
              mul_div_cancel₀ _ hcm_ne, mul_div_cancel₀ _ hcm1_ne, mul_div_cancel₀ _ hℓ_ne]
            simpa [Quadrature.triPoint_def, Fin.sum_univ_three, add_assoc] using
              triPoint_baryCoord S x
          have hK_eq : ctRawSpline T i j k ℓ x = normAreaSpline T (K ∘ eK) x := by
            rw [ctRawSpline_def]
            exact (congrFun (normAreaSpline_congr_deg T hd_eq K) x).symm
          rw [hK_eq, normAreaSpline_recurrence T hKpos x β hβ1 hβx,
            hβ_supp _ (fun s hs ↦ by rw [hβ_out s hs, zero_mul])]
          have hred : ∀ (i' j' k' ℓ' : ℕ) (hs' : i' + j' + k' + ℓ' = d + 3)
              (s : Fin ((d + 1) + 3))
              (hcnt : ∀ q, (Finset.univ.filter fun t ↦ (K ∘ eK) (s.succAbove t) = q).card =
                (Finset.univ.filter fun t ↦ ctKnots T i' j' k' ℓ' t = q).card),
              normAreaSpline T ((K ∘ eK) ∘ s.succAbove) x = ctRawSpline T i' j' k' ℓ' x := by
            intro i' j' k' ℓ' hs' s hcnt
            have hd' : d = i' + j' + k' + ℓ' - 3 := by omega
            let e' : Fin (d + 3) ≃ Fin ((i' + j' + k' + ℓ' - 3) + 3) :=
              finCongr (congrArg (· + 3) hd')
            have h1 : ctRawSpline T i' j' k' ℓ' x =
                normAreaSpline T (ctKnots T i' j' k' ℓ' ∘ e') x := by
              rw [ctRawSpline_def]
              exact (congrFun (normAreaSpline_congr_deg T hd' (ctKnots T i' j' k' ℓ')) x).symm
            rw [h1]
            refine normAreaSpline_eq_of_card_filter_eq T _ _ (fun q ↦ ?_) x
            change (Finset.univ.filter fun t ↦ (K ∘ eK) (s.succAbove t) = q).card = _
            rw [hcnt q]
            exact (Finset.card_bij (fun t _ ↦ e' t)
              (fun _ ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
              (fun _ _ _ _ h ↦ e'.injective h)
              (fun t ht ↦ ⟨e'.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [Function.comp_apply, e'] using (Finset.mem_filter.mp ht).2⟩,
                e'.apply_symm_apply t⟩)).symm
          have hr0 : ∀ s ∈ C₀, normAreaSpline T ((K ∘ eK) ∘ s.succAbove) x =
              ctRawSpline T i₀ j₀ k₀ ℓ x := fun s hs ↦ by
            have hs0_eq : (K ∘ eK) s = T.points m := by
              simpa [S] using (Finset.mem_filter.mp hs).2
            obtain ⟨di, dj, dk, dℓ, do_⟩ := card_filter_ctKnots T (i := i₀) (j := j₀) (k := k₀)
              (ℓ := ℓ) (by omega)
            refine hred i₀ j₀ k₀ ℓ hsum0 s fun q ↦ ?_
            rw [card_filter_succAbove (K ∘ eK) s q, hC_card q, hs0_eq]
            by_cases hq0 : q = T.points 0
            · subst hq0; rw [ci, di]
              fin_cases m <;> dsimp only [i₀, cm] at hcm0 ⊢ <;>
                simp [h01.symm, h02.symm]
            · by_cases hq1 : q = T.points 1
              · subst hq1; rw [cj, dj]
                fin_cases m <;> dsimp only [j₀, cm] at hcm0 ⊢ <;>
                  simp [h01, h12.symm]
              · by_cases hq2 : q = T.points 2
                · subst hq2; rw [ck, dk]
                  fin_cases m <;> dsimp only [k₀, cm] at hcm0 ⊢ <;>
                    simp [h02, h12]
                · by_cases hqc : q = Quadrature.type0Point T
                  · subst hqc; rw [cℓ, dℓ]
                    fin_cases m <;> simp [h0c, h1c, h2c]
                  · rw [cother q hq0 hq1 hq2 hqc, do_ q hq0 hq1 hq2 hqc]; simp
          have hr1 : ∀ s ∈ C₁, normAreaSpline T ((K ∘ eK) ∘ s.succAbove) x =
              ctRawSpline T i₁ j₁ k₁ ℓ x := fun s hs ↦ by
            have hs1_eq : (K ∘ eK) s = T.points (m + 1) := by
              simpa [S] using (Finset.mem_filter.mp hs).2
            obtain ⟨di, dj, dk, dℓ, do_⟩ := card_filter_ctKnots T (i := i₁) (j := j₁) (k := k₁)
              (ℓ := ℓ) (by omega)
            refine hred i₁ j₁ k₁ ℓ hsum1 s fun q ↦ ?_
            rw [card_filter_succAbove (K ∘ eK) s q, hC_card q, hs1_eq]
            by_cases hq0 : q = T.points 0
            · subst hq0; rw [ci, di]
              fin_cases m <;> dsimp only [i₁, cm1] at hcm10 ⊢ <;>
                simp [h01.symm, h02.symm]
            · by_cases hq1 : q = T.points 1
              · subst hq1; rw [cj, dj]
                fin_cases m <;> dsimp only [j₁, cm1] at hcm10 ⊢ <;>
                  simp [h01, h12.symm]
              · by_cases hq2 : q = T.points 2
                · subst hq2; rw [ck, dk]
                  fin_cases m <;> dsimp only [k₁, cm1] at hcm10 ⊢ <;>
                    simp [h02, h12]
                · by_cases hqc : q = Quadrature.type0Point T
                  · subst hqc; rw [cℓ, dℓ]
                    fin_cases m <;> simp [h0c, h1c, h2c]
                  · rw [cother q hq0 hq1 hq2 hqc, do_ q hq0 hq1 hq2 hqc]; simp
          have hr2 : ∀ s ∈ C₂, normAreaSpline T ((K ∘ eK) ∘ s.succAbove) x =
              ctRawSpline T i j k (ℓ - 1) x := fun s hs ↦ by
            have hs2_eq : (K ∘ eK) s = Quadrature.type0Point T := by
              simpa [S] using (Finset.mem_filter.mp hs).2
            obtain ⟨di, dj, dk, dℓ, do_⟩ := card_filter_ctKnots T (i := i) (j := j) (k := k)
              (ℓ := ℓ - 1) (by omega)
            refine hred i j k (ℓ - 1) hsum2 s fun q ↦ ?_
            rw [card_filter_succAbove (K ∘ eK) s q, hC_card q, hs2_eq]
            by_cases hq0 : q = T.points 0
            · subst hq0; rw [ci, di]; simp [h0c.symm]
            · by_cases hq1 : q = T.points 1
              · subst hq1; rw [cj, dj]; simp [h1c.symm]
              · by_cases hq2 : q = T.points 2
                · subst hq2; rw [ck, dk]; simp [h2c.symm]
                · by_cases hqc : q = Quadrature.type0Point T
                  · subst hqc; rw [cℓ, dℓ]; simp
                  · rw [cother q hq0 hq1 hq2 hqc, do_ q hq0 hq1 hq2 hqc]; simp
          rw [Finset.sum_congr rfl (s₁ := C₀)
                (g := fun _ ↦ (baryCoord S 0 x / (cm : ℝ)) * SimplexSpline.polyEval2 P₀ x)
                (fun s hs ↦ by
                  have h0 := (Finset.mem_filter.mp hs).2
                  rw [hr0 s hs, hP₀_ev x hx]; simp only [β, h0, ↓reduceIte]),
            Finset.sum_congr rfl (s₁ := C₁)
                (g := fun _ ↦ (baryCoord S 1 x / (cm1 : ℝ)) * SimplexSpline.polyEval2 P₁ x)
                (fun s hs ↦ by
                  have h1 := (Finset.mem_filter.mp hs).2
                  rw [hr1 s hs, hP₁_ev x hx]; simp only [β, h1, hs01.symm, ↓reduceIte]),
            Finset.sum_congr rfl (s₁ := C₂)
                (g := fun _ ↦ (baryCoord S 2 x / (ℓ : ℝ)) * SimplexSpline.polyEval2 P₂ x)
                (fun s hs ↦ by
                  have h2 := (Finset.mem_filter.mp hs).2
                  rw [hr2 s hs, hP₂_ev x hx]; simp only [β, h2, hs02.symm, hs12.symm, ↓reduceIte]),
            Finset.sum_const, Finset.sum_const, Finset.sum_const, hC0, hC1, hC2]
          simp only [nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hcm_ne,
            mul_div_cancel₀ _ hcm1_ne, mul_div_cancel₀ _ hℓ_ne, Q, map_add, Pi.add_apply,
            SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_affineToMvPoly]

/-- Canonical piece polynomial of `ctRawSpline T i j k ℓ` on `(cloughTocherSplit T m).openSimplex`.
-/
noncomputable def ctPiecePoly (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ : ℕ) (m : Fin 3) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ (i + j + k + ℓ - 3) :=
  if h3 : 3 ≤ i + j + k + ℓ then
    ⟨(exists_piecePoly_ctRawSpline T h3 m).choose,
      (exists_piecePoly_ctRawSpline T h3 m).choose_spec.1⟩
  else 0

/-- Evaluation of `ctRawSpline T i j k ℓ` on `(cloughTocherSplit T m).openSimplex` via
`ctPiecePoly T i j k ℓ m`. -/
theorem ctPiecePoly_eval (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) (m : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (cloughTocherSplit T m).openSimplex) :
    ctRawSpline T i j k ℓ x = SimplexSpline.polyEval2 (ctPiecePoly T i j k ℓ m).1 x := by
  dsimp only [ctPiecePoly]
  simp only [h3, ↓reduceDIte]
  exact (exists_piecePoly_ctRawSpline T h3 m).choose_spec.2 x hx

/-- Knot multiplicity of `ctKnots T i j k ℓ` along `medianLine T m`. -/
theorem knotCountOnLine_ctKnots_medianLine (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) (m : Fin 3) :
    SimplexSpline.knotCountOnLine (ctKnots T i j k ℓ) (medianLine T m) =
      (match m with | 0 => i | 1 => j | 2 => k) + ℓ := by
  classical
  obtain ⟨h01, h02, h12, h0c, h1c, h2c⟩ := ctKnots_Distinct T
  obtain ⟨ci, cj, ck, cℓ, _⟩ := card_filter_ctKnots T (i := i) (j := j) (k := k) (ℓ := ℓ) h3
  rw [SimplexSpline.knotCountOnLine_def]
  dsimp only
  rw [Finset.filter_congr_decidable Finset.univ
    (fun r ↦ medianLine T m (ctKnots T i j k ℓ r) = 0) _]
  have hdisj : Disjoint (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = T.points m)
      (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = Quadrature.type0Point T) :=
    Finset.disjoint_filter.mpr fun _ _ ha hb ↦ points_ne_type0Point T m (ha ▸ hb)
  have hfilt : (Finset.univ.filter fun r ↦ medianLine T m (ctKnots T i j k ℓ r) = 0) =
      (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = T.points m) ∪
        (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = Quadrature.type0Point T) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [ctKnots_def]
    fin_cases m
    · split_ifs <;> simp [medianLine_apply, h01.symm, h02.symm, h0c, h0c.symm, h1c, h2c]
    · split_ifs <;> simp [medianLine_apply, h01, h12.symm, h0c, h1c, h1c.symm, h2c]
    · split_ifs <;> simp [medianLine_apply, h02, h12, h0c, h1c, h2c, h2c.symm]
  rw [hfilt, Finset.card_union_of_disjoint hdisj]
  fin_cases m <;> simp [ci, cj, ck, cℓ]

private lemma triPoint_vertex_and_center (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.points 0 = Quadrature.triPoint T ![1, 0, 0] ∧
    T.points 1 = Quadrature.triPoint T ![0, 1, 0] ∧
    T.points 2 = Quadrature.triPoint T ![0, 0, 1] ∧
    Quadrature.type0Point T = Quadrature.triPoint T ![1 / 3, 1 / 3, 1 / 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  · simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  · simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  · rw [Quadrature.type0Point_def]
    congr 1; ext s; fin_cases s <;> rfl

/-- Across `medianLine T m`, `(affineToMvPoly (medianLine T m)) ^ (ρ + 1)` divides
`ctPiecePoly m - ctPiecePoly (m + 2)` whenever `(m-th vertex count) + ℓ + ρ ≤ d + 1`. -/
theorem dvd_ctPiecePoly_across_median (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ ρ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) (m : Fin 3)
    (hmult : (match m with | 0 => i | 1 => j | 2 => k) + ℓ + ρ ≤ (i + j + k + ℓ - 3) + 1) :
    (SimplexSpline.affineToMvPoly (medianLine T m)) ^ (ρ + 1) ∣
      (ctPiecePoly T i j k ℓ m).1 - (ctPiecePoly T i j k ℓ (m + 2)).1 := by
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 < baryCoord T (m + 1) x ∧ 0 < baryCoord T (m + 2) x ∧
      baryCoord T (m + 1) x < baryCoord T m x ∧ baryCoord T (m + 2) x < baryCoord T m x}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
      (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
        (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
          (SimplexSpline.contDiff_affineMap _).continuous).inter
        (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
          (SimplexSpline.contDiff_affineMap _).continuous)
  let w : Fin 3 → ℝ := fun s ↦ if s = m then (2 / 3 : ℝ) else 1 / 6
  have hw : ∑ s : Fin 3, w s = 1 := by fin_cases m <;> norm_num [w, Fin.sum_univ_three]
  let x₀ := Quadrature.triPoint T w
  have hx₀W : x₀ ∈ W := by
    change 0 < baryCoord T (m + 1) x₀ ∧ 0 < baryCoord T (m + 2) x₀ ∧
      baryCoord T (m + 1) x₀ < baryCoord T m x₀ ∧ baryCoord T (m + 2) x₀ < baryCoord T m x₀
    simp only [x₀, baryCoord_triPoint T hw]
    fin_cases m <;> norm_num [w]
  have hx₀_med : medianLine T m x₀ = 0 := by
    simp only [x₀, medianLine_apply, baryCoord_triPoint T hw]
    fin_cases m <;> norm_num [w]
  have hother : ∀ a b, ctKnots T i j k ℓ a ≠ ctKnots T i j k ℓ b →
      ¬ (medianLine T m (ctKnots T i j k ℓ a) = 0 ∧
        medianLine T m (ctKnots T i j k ℓ b) = 0) →
      SimplexSpline.signedArea (ctKnots T i j k ℓ a) (ctKnots T i j k ℓ b) x₀ ≠ 0 := by
    intro a b hab hnot
    have hD := signedArea_points_ne_zero T
    obtain ⟨ep0, ep1, ep2, epc⟩ := triPoint_vertex_and_center T
    have hs100 : ∑ s : Fin 3, (![1, 0, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
    have hs010 : ∑ s : Fin 3, (![0, 1, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
    have hs001 : ∑ s : Fin 3, (![0, 0, (1 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
    have hs13 : ∑ s : Fin 3, (![1 / 3, 1 / 3, (1 / 3 : ℝ)] s) = 1 := by
      norm_num [Fin.sum_univ_three]
    have hmem : ∀ r, ctKnots T i j k ℓ r = T.points 0 ∨ ctKnots T i j k ℓ r = T.points 1 ∨
        ctKnots T i j k ℓ r = T.points 2 ∨ ctKnots T i j k ℓ r = Quadrature.type0Point T := by
      intro r; rw [ctKnots_def]; split_ifs <;> tauto
    have hsa_pt : ∀ u v : EuclideanSpace ℝ (Fin 2),
        (u = T.points 0 ∨ u = T.points 1 ∨ u = T.points 2 ∨ u = Quadrature.type0Point T) →
        (v = T.points 0 ∨ v = T.points 1 ∨ v = T.points 2 ∨ v = Quadrature.type0Point T) →
        u ≠ v → ¬ (medianLine T m u = 0 ∧ medianLine T m v = 0) →
        SimplexSpline.signedArea u v x₀ ≠ 0 := by
      intro u v hu hv huv hnv
      rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv
      all_goals
        fin_cases m <;>
        first
        | exact absurd (hu.trans hv.symm) huv
        | (exfalso; apply hnv; rw [hu, hv]; simp [medianLine_apply]; done)
        | (have eu := hu.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact epc);
           have ev := hv.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact epc);
           rw [eu, ev, show x₀ = Quadrature.triPoint T w from rfl,
             signedArea_triPoint T _ _ _ (by assumption) (by assumption) hw];
           exact mul_ne_zero (by norm_num [w]) hD)
    exact hsa_pt _ _ (hmem a) (hmem b) hab hnot
  refine dvd_pow_of_normAreaSpline_across_line T (ctKnots T i j k ℓ)
    (medianLine_linear_ne_zero T m) hW hx₀W hx₀_med hother
    (by rwa [knotCountOnLine_ctKnots_medianLine T h3 m])
    (fun x hxW hpos ↦ ?_) (fun x hxW hneg ↦ ?_)
  · refine ctPiecePoly_eval T h3 m ((mem_cloughTocherSplit_openSimplex_iff T m).mpr ?_)
    obtain ⟨_, h2, _, h4⟩ := hxW; rw [medianLine_apply] at hpos
    exact ⟨h2, h4, by linarith⟩
  · refine ctPiecePoly_eval T h3 (m + 2) ((mem_cloughTocherSplit_openSimplex_iff T (m + 2)).mpr ?_)
    obtain ⟨h1, _, h3', _⟩ := hxW; rw [medianLine_apply] at hneg
    fin_cases m <;> dsimp only at h1 h3' hneg ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at h1 h3' hneg ⊢ <;>
      exact ⟨h1, by linarith, h3'⟩

/-- Continuous Clough--Tocher spline on `T.closedSimplex` associated with `(i, j, k, ℓ)`. -/
noncomputable def ctSplineOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ : ℕ) : T.closedSimplex → ℝ := fun x ↦
  @ite ℝ (x.1 ∈ (cloughTocherSplit T 0).closedSimplex) (Classical.propDecidable _)
    (SimplexSpline.polyEval2 (ctPiecePoly T i j k ℓ 0).1 x.1)
    (@ite ℝ (x.1 ∈ (cloughTocherSplit T 1).closedSimplex) (Classical.propDecidable _)
      (SimplexSpline.polyEval2 (ctPiecePoly T i j k ℓ 1).1 x.1)
      (SimplexSpline.polyEval2 (ctPiecePoly T i j k ℓ 2).1 x.1))

/-- Zero-extended ambient function on `ℝ²` corresponding to `ctSplineOnTriangle T i j k ℓ`. -/
noncomputable def ctSplineFun (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k ℓ : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  extendZeroLinear T (ctSplineOnTriangle T i j k ℓ)

theorem ctSplineFun_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k ℓ : ℕ) :
    ctSplineFun T i j k ℓ = extendZeroLinear T (ctSplineOnTriangle T i j k ℓ) := by rfl

/-- If all three median-line differences of `ctPiecePoly T i j k ℓ` (`i + j + k + ℓ = d + 3`) are
divisible by `(affineToMvPoly (medianLine T m)) ^ (ρ + 1)`, then `ctSplineOnTriangle T i j k ℓ`
belongs to `ctSplineSpace T ρ d` and evaluates on each closed micro-triangle to `ctPiecePoly`. -/
theorem mem_ctSplineSpace_of_dvd_median (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ ρ d : ℕ} (hd : i + j + k + ℓ = d + 3)
    (hdvd : ∀ m : Fin 3,
      (SimplexSpline.affineToMvPoly (medianLine T m)) ^ (ρ + 1) ∣
        (ctPiecePoly T i j k ℓ m).1 - (ctPiecePoly T i j k ℓ (m + 2)).1) :
    ctSplineOnTriangle T i j k ℓ ∈ ctSplineSpace T ρ d ∧
    ∀ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ (cloughTocherSplit T m).closedSimplex),
      ctSplineOnTriangle T i j k ℓ ⟨x, cloughTocherSplit_subset_closedSimplex T m hx⟩ =
        SimplexSpline.polyEval2 (ctPiecePoly T i j k ℓ m).1 x := by
  classical
  have hd_sub : i + j + k + ℓ - 3 = d := by omega
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ (cloughTocherSplit T m).closedSimplex
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun m ↦
    SimplexSpline.polyEval2 (ctPiecePoly T i j k ℓ m).1
  have hseg_zero : ∀ (m : Fin 3) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ segment ℝ (T.points m) (Quadrature.type0Point T) → medianLine T m x = 0 := by
    rintro m x ⟨a, b, _, _, hab, rfl⟩
    rw [show a • T.points m + b • Quadrature.type0Point T =
        AffineMap.lineMap (Quadrature.type0Point T) (T.points m) a by
      rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]]
    rw [AffineMap.apply_lineMap, medianLine_type0Point, medianLine_point_self]; simp
  have hinter : ∀ m₁ m₂, ∀ s ≤ ρ, ∀ x ∈ A m₁ ∩ A m₂,
      iteratedFDeriv ℝ s (g m₁) x = iteratedFDeriv ℝ s (g m₂) x := by
    intro m₁ m₂ s hs x hx
    by_cases h12 : m₁ = m₂
    · subst h12; rfl
    · have hcase : m₂ = m₁ + 2 ∨ m₁ = m₂ + 2 := by
        revert h12; fin_cases m₁ <;> fin_cases m₂ <;> decide
      rcases hcase with rfl | rfl
      · obtain ⟨Q, hQ⟩ := hdvd m₁
        have hℓ0 := hseg_zero m₁
          (by dsimp only [A] at hx; rwa [cloughTocherSplit_inter_prev T m₁] at hx)
        have hdiff : g m₁ = g (m₁ + 2) +
            SimplexSpline.polyEval2
              (Q * SimplexSpline.affineToMvPoly (medianLine T m₁) ^ (ρ + 1)) := by
          dsimp only [g]
          rw [mul_comm Q, ← hQ, map_sub]; ext y; simp
        rw [hdiff, iteratedFDeriv_add_apply
            ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top)
            ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top),
          iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero (medianLine_linear_ne_zero T m₁) Q hs hℓ0,
          add_zero]
      · obtain ⟨Q, hQ⟩ := hdvd m₂
        have hℓ0 := hseg_zero m₂ (by
          dsimp only [A] at hx; rw [Set.inter_comm] at hx
          rwa [cloughTocherSplit_inter_prev T m₂] at hx)
        have hdiff : g (m₂ + 2) = g m₂ -
            SimplexSpline.polyEval2
              (Q * SimplexSpline.affineToMvPoly (medianLine T m₂) ^ (ρ + 1)) := by
          dsimp only [g]
          rw [mul_comm Q, ← hQ, map_sub]; ext y; simp
        rw [hdiff, iteratedFDeriv_sub_apply
            ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top)
            ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top),
          iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero (medianLine_linear_ne_zero T m₂) Q hs hℓ0,
          sub_zero]
  have hinter0 : ∀ m₁ m₂, ∀ x ∈ A m₁ ∩ A m₂, g m₁ x = g m₂ x := fun m₁ m₂ x hx ↦ by
    have h0 := hinter m₁ m₂ 0 (Nat.zero_le ρ) x hx
    simpa [iteratedFDeriv_zero_eq_comp] using congrArg (fun f ↦ f Fin.elim0) h0
  have heval_closed : ∀ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ A m),
      ctSplineOnTriangle T i j k ℓ ⟨x, cloughTocherSplit_subset_closedSimplex T m hx⟩ = g m x := by
    intro m x hx
    dsimp only [ctSplineOnTriangle]
    by_cases hx0 : x ∈ A 0
    · simp only [show x ∈ (cloughTocherSplit T 0).closedSimplex from hx0, ↓reduceIte]
      exact hinter0 0 m x ⟨hx0, hx⟩
    · by_cases hx1 : x ∈ A 1
      · simp only [show x ∉ (cloughTocherSplit T 0).closedSimplex from hx0,
          show x ∈ (cloughTocherSplit T 1).closedSimplex from hx1, ↓reduceIte]
        exact hinter0 1 m x ⟨hx1, hx⟩
      · simp only [show x ∉ (cloughTocherSplit T 0).closedSimplex from hx0,
          show x ∉ (cloughTocherSplit T 1).closedSimplex from hx1, ↓reduceIte]
        have hxT := cloughTocherSplit_subset_closedSimplex T m hx
        rw [← triDomain_cloughTocherSplit T, SimplexSpline.mem_triDomain_iff] at hxT
        obtain ⟨m', hm'⟩ := hxT
        have hm'2 : m' = 2 := by fin_cases m' <;> tauto
        subst hm'2
        exact hinter0 2 m x ⟨hm', hx⟩
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if hx : x ∈ T.closedSimplex then ctSplineOnTriangle T i j k ℓ ⟨x, hx⟩ else 0
  have hF_agree : ∀ m, ∀ x ∈ A m, F x = g m x := fun m x hx ↦ by
    have hxT := cloughTocherSplit_subset_closedSimplex T m hx
    simp only [F, hxT, ↓reduceDIte, heval_closed m x hx]
  have hF_cd : ContDiffOn ℝ ρ F T.closedSimplex := by
    rw [← triDomain_cloughTocherSplit T]
    exact contDiffOn_of_piecewise_closed A
      (fun m ↦ (cloughTocherSplit T m).isClosed_closedSimplex) ρ F g
      (fun m ↦ (SimplexSpline.contDiff_polyEval2 _).of_le le_top) hF_agree hinter
  refine ⟨?_, heval_closed⟩
  rw [ctSplineSpace_def, mem_splineSpace_iff]
  refine ⟨F, fun ⟨x, hx⟩ ↦ by simp [F, hx], hF_cd, fun m ↦ ⟨g m, ?_, hF_agree m⟩⟩
  refine SimplexSpline.mem_polyFun2_iff.mpr ⟨(ctPiecePoly T i j k ℓ m).1, ?_, rfl⟩
  simpa [hd_sub] using (ctPiecePoly T i j k ℓ m).2

/-- Piecewise polynomial evaluation and $C^\rho$ spline-space membership of
`ctSplineOnTriangle T i j k ℓ` whenever all three median knot counts satisfy
`count + ρ ≤ d + 1`. -/
theorem ctSplineOnTriangle_mem_ctSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ ρ d : ℕ} (hd : i + j + k + ℓ = d + 3)
    (hi : i + ℓ + ρ ≤ d + 1) (hj : j + ℓ + ρ ≤ d + 1) (hk : k + ℓ + ρ ≤ d + 1) :
    ctSplineOnTriangle T i j k ℓ ∈ ctSplineSpace T ρ d ∧
    ∀ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ (cloughTocherSplit T m).closedSimplex),
      ctSplineOnTriangle T i j k ℓ ⟨x, cloughTocherSplit_subset_closedSimplex T m hx⟩ =
        SimplexSpline.polyEval2 (ctPiecePoly T i j k ℓ m).1 x :=
  mem_ctSplineSpace_of_dvd_median T hd fun m ↦
    dvd_ctPiecePoly_across_median T (by omega) m (by fin_cases m <;> dsimp only <;> omega)

/-- On every open micro-triangle `(cloughTocherSplit T m).openSimplex`, `ctSplineFun T i j k ℓ`
equals `ctRawSpline T i j k ℓ`. -/
theorem ctSplineFun_eq_ctRawSpline_on_openSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) (m : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (cloughTocherSplit T m).openSimplex) :
    ctSplineFun T i j k ℓ x = ctRawSpline T i j k ℓ x := by
  have hxc := (cloughTocherSplit T m).openSimplex_subset_closedSimplex hx
  have hxT := cloughTocherSplit_subset_closedSimplex T m hxc
  rw [ctSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT, ctPiecePoly_eval T h3 m hx]
  have hdisj : ∀ a b : Fin 3, a ≠ b →
      Disjoint (cloughTocherSplit T a).openSimplex (cloughTocherSplit T b).openSimplex :=
    fun _ _ hne ↦ SimplexSpline.openSimplex_disjoint_of_ne
      (isConformalTriangulation_cloughTocherSplit T) hne
  dsimp only [ctSplineOnTriangle]
  fin_cases m
  · have hxc0 : x ∈ (cloughTocherSplit T 0).closedSimplex := hxc
    simp only [hxc0, ↓reduceIte]; rfl
  · have hn0 := notMem_closedSimplex_of_mem_openSimplex_of_disjoint (hdisj 1 0 (by decide)) hx
    have hxc1 : x ∈ (cloughTocherSplit T 1).closedSimplex := hxc
    simp only [hn0, hxc1, ↓reduceIte]; rfl
  · have hn0 := notMem_closedSimplex_of_mem_openSimplex_of_disjoint (hdisj 2 0 (by decide)) hx
    have hn1 := notMem_closedSimplex_of_mem_openSimplex_of_disjoint (hdisj 2 1 (by decide)) hx
    simp only [hn0, hn1, ↓reduceIte]; rfl

/-- `ctSplineFun T i j k ℓ` and `ctRawSpline T i j k ℓ` have the exact same set integral over
`T.closedSimplex` whenever `3 ≤ i + j + k + ℓ`. -/
theorem setIntegral_ctSplineFun_eq_ctRawSpline
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) :
    (∫ x in T.closedSimplex, ctSplineFun T i j k ℓ x) =
      ∫ x in T.closedSimplex, ctRawSpline T i j k ℓ x :=
  setIntegral_congr_on_openSimplex T (triDomain_cloughTocherSplit T) fun m _ hx ↦
    ctSplineFun_eq_ctRawSpline_on_openSimplex T h3 m hx

/-- **Bernstein identity on `T.closedSimplex`**: when `ℓ = 0` and `(i, j, k) ∈ bernsteinTriples d`,
`ctSplineOnTriangle T i j k 0 = bernsteinOnTriangle T i j k` everywhere on `T.closedSimplex`. -/
theorem ctSplineOnTriangle_bernstein (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d i j k : ℕ} (h : (i, j, k) ∈ bernsteinTriples d) :
    ctSplineOnTriangle T i j k 0 = bernsteinOnTriangle T i j k := by
  obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp h
  dsimp only at h1 h2 h3 hsum
  have hs := (ctSplineOnTriangle_mem_ctSplineSpace T (i := i) (j := j) (k := k) (ℓ := 0)
    (ρ := 0) (d := d) (by omega) (by omega) (by omega) (by omega)).1
  rw [ctSplineSpace_def] at hs
  have hb := polyOnTriangle_le_splineSpace T (cloughTocherSplit T) 0 d
    (bernsteinOnTriangle_mem_polyOnTriangle T h)
  have hcov : ⋃ m, (cloughTocherSplit T m).closedSimplex = T.closedSimplex := by
    rw [← triDomain_cloughTocherSplit T]; ext y; simp [SimplexSpline.mem_triDomain_iff]
  refine eq_of_mem_splineSpace_of_eq_on_openSimplex hcov (cloughTocherSplit_subset_closedSimplex T)
    hs hb fun m x hx ↦ ?_
  have hx_open : x ∈ T.openSimplex := by
    obtain ⟨ha, hb', hc⟩ := (mem_cloughTocherSplit_openSimplex_iff T m).mp hx
    rw [mem_openSimplex_iff_baryCoord_pos]; intro s
    fin_cases m <;> fin_cases s <;> dsimp only at ha hb' hc ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at ha hb' hc ⊢ <;> linarith
  have hxT := T.openSimplex_subset_closedSimplex hx_open
  have hev := ctSplineFun_eq_ctRawSpline_on_openSimplex T (i := i) (j := j) (k := k) (ℓ := 0)
    (by omega) m hx
  rw [ctSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT] at hev
  rw [bernsteinOnTriangle_def, restrictTriangle_apply]
  exact hev.trans (ctRawSpline_bernstein_on_openSimplex T h hx_open)

/-- **Central knot insertion in `ctSplineSpace`**: for every `r ≥ 1`,
`ctSplineOnTriangle T (r + 1) (r + 1) (r + 1) 0` equals the average of the three symmetric central
splines on all of `T.closedSimplex`. -/
theorem ctSplineOnTriangle_bernstein_central (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    ctSplineOnTriangle T (r + 1) (r + 1) (r + 1) 0 =
      (1 / 3 : ℝ) • (ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
        ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
        ctSplineOnTriangle T (r + 1) (r + 1) r 1) := by
  have hbt : (r + 1, r + 1, r + 1) ∈ bernsteinTriples (3 * r) :=
    mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have hL : ctSplineOnTriangle T (r + 1) (r + 1) (r + 1) 0 ∈
      splineSpace T (cloughTocherSplit T) (2 * r - 1) (3 * r) := by
    rw [ctSplineOnTriangle_bernstein T hbt]
    exact polyOnTriangle_le_splineSpace T (cloughTocherSplit T) (2 * r - 1) (3 * r)
      (bernsteinOnTriangle_mem_polyOnTriangle T hbt)
  have h0 := (ctSplineOnTriangle_mem_ctSplineSpace T (i := r) (j := r + 1) (k := r + 1) (ℓ := 1)
    (ρ := 2 * r - 1) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)).1
  have h1 := (ctSplineOnTriangle_mem_ctSplineSpace T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1)
    (ρ := 2 * r - 1) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)).1
  have h2 := (ctSplineOnTriangle_mem_ctSplineSpace T (i := r + 1) (j := r + 1) (k := r) (ℓ := 1)
    (ρ := 2 * r - 1) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)).1
  rw [ctSplineSpace_def] at h0 h1 h2
  have hR := Submodule.smul_mem _ (1 / 3 : ℝ) (Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2)
  have hcov : ⋃ m, (cloughTocherSplit T m).closedSimplex = T.closedSimplex := by
    rw [← triDomain_cloughTocherSplit T]; ext y; simp [SimplexSpline.mem_triDomain_iff]
  refine eq_of_mem_splineSpace_of_eq_on_openSimplex hcov (cloughTocherSplit_subset_closedSimplex T)
    hL hR fun m x hx ↦ ?_
  have hxT := cloughTocherSplit_subset_closedSimplex T m
    ((cloughTocherSplit T m).openSimplex_subset_closedSimplex hx)
  have eL := ctSplineFun_eq_ctRawSpline_on_openSimplex T (i := r + 1) (j := r + 1) (k := r + 1)
    (ℓ := 0) (by omega) m hx
  have e0 := ctSplineFun_eq_ctRawSpline_on_openSimplex T (i := r) (j := r + 1) (k := r + 1)
    (ℓ := 1) (by omega) m hx
  have e1 := ctSplineFun_eq_ctRawSpline_on_openSimplex T (i := r + 1) (j := r) (k := r + 1)
    (ℓ := 1) (by omega) m hx
  have e2 := ctSplineFun_eq_ctRawSpline_on_openSimplex T (i := r + 1) (j := r + 1) (k := r)
    (ℓ := 1) (by omega) m hx
  simp only [ctSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT] at eL e0 e1 e2
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, eL, e0, e1, e2]
  exact ctRawSpline_bernstein_central T r x

private lemma isOffKnotLines_ctKnots_psOpenSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k ℓ : ℕ) (τ : Fin 6)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (powellSabinSplit T τ).openSimplex) :
    SimplexSpline.IsOffKnotLines (ctKnots T i j k ℓ) x := by
  intro a b hab
  have hD := signedArea_points_ne_zero T
  obtain ⟨ep0, ep1, ep2, epc⟩ := triPoint_vertex_and_center T
  have hs100 : ∑ s : Fin 3, (![1, 0, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs010 : ∑ s : Fin 3, (![0, 1, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs001 : ∑ s : Fin 3, (![0, 0, (1 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs13 : ∑ s : Fin 3, (![1 / 3, 1 / 3, (1 / 3 : ℝ)] s) = 1 := by
    norm_num [Fin.sum_univ_three]
  have hsx : ∑ s : Fin 3, baryCoord T s x = 1 := sum_baryCoord T x
  have hm := (mem_powellSabinSplit_openSimplex_iff T τ).mp hx
  rw [psChamber_def] at hm
  have hneq_bary : baryCoord T 0 x ≠ 0 ∧ baryCoord T 1 x ≠ 0 ∧ baryCoord T 2 x ≠ 0 ∧
      baryCoord T 0 x ≠ baryCoord T 1 x ∧ baryCoord T 1 x ≠ baryCoord T 2 x ∧
      baryCoord T 2 x ≠ baryCoord T 0 x := by
    fin_cases τ <;> dsimp only at hm <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases hneq_bary with ⟨hn0, hn1, hn2, hn01, hn12, hn20⟩
  have hmem : ∀ r, ctKnots T i j k ℓ r = T.points 0 ∨ ctKnots T i j k ℓ r = T.points 1 ∨
      ctKnots T i j k ℓ r = T.points 2 ∨ ctKnots T i j k ℓ r = Quadrature.type0Point T := by
    intro r; rw [ctKnots_def]; split_ifs <;> tauto
  have hsa : ∀ u v : EuclideanSpace ℝ (Fin 2),
      (u = T.points 0 ∨ u = T.points 1 ∨ u = T.points 2 ∨ u = Quadrature.type0Point T) →
      (v = T.points 0 ∨ v = T.points 1 ∨ v = Quadrature.type0Point T ∨ v = T.points 2) →
      u ≠ v → SimplexSpline.signedArea u v x ≠ 0 := by
    intro u v hu hv huv h0
    have hx_pt := (triPoint_baryCoord T x).symm
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv
    all_goals try exact huv (hu.trans hv.symm)
    all_goals
      have eu := hu.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact epc)
      have ev := hv.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact epc)
      rw [eu, ev, hx_pt, signedArea_triPoint T _ _ _ (by assumption) (by assumption) hsx] at h0
      have hdet := (mul_eq_zero.mp h0).resolve_right hD
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdet
      first
      | exact hn0 (by linarith)
      | exact hn1 (by linarith)
      | exact hn2 (by linarith)
      | exact hn01 (by linarith)
      | exact hn12 (by linarith)
      | exact hn20 (by linarith)
  exact hsa _ _ (hmem a) (by rcases hmem b with h | h | h | h <;> tauto) hab

/-- $\mathfrak{S}_3$ permutation equivariance of continuous Clough--Tocher simplex splines:
`permOnTriangle T σ` permutes the vertex multiplicities `(mult 0, mult 1, mult 2)` to
`(mult (σ 0), mult (σ 1), mult (σ 2))`. -/
theorem permOnTriangle_ctSplineOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (mult : Fin 3 → ℕ) {ℓ d : ℕ}
    (hd : mult 0 + mult 1 + mult 2 + ℓ = d + 3)
    (h0 : mult 0 + ℓ ≤ d + 1) (h1 : mult 1 + ℓ ≤ d + 1) (h2 : mult 2 + ℓ ≤ d + 1) :
    permOnTriangle T σ (ctSplineOnTriangle T (mult 0) (mult 1) (mult 2) ℓ) =
      ctSplineOnTriangle T (mult (σ 0)) (mult (σ 1)) (mult (σ 2)) ℓ := by
  classical
  have hsum_σ : mult (σ 0) + mult (σ 1) + mult (σ 2) = mult 0 + mult 1 + mult 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ mult
  have hle_σ : ∀ a : Fin 3, mult (σ a) + ℓ ≤ d + 1 := fun a ↦ by
    generalize hu : σ a = u
    fin_cases u <;> simp [h0, h1, h2]
  have hsL : permOnTriangle T σ (ctSplineOnTriangle T (mult 0) (mult 1) (mult 2) ℓ) ∈
      ctSplineSpace T 0 d := permOnTriangle_mem_ctSplineSpace T σ
    (ctSplineOnTriangle_mem_ctSplineSpace T hd (by omega) (by omega) (by omega)).1
  have hsR : ctSplineOnTriangle T (mult (σ 0)) (mult (σ 1)) (mult (σ 2)) ℓ ∈
      ctSplineSpace T 0 d :=
    (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by simpa using hle_σ 0)
      (by simpa using hle_σ 1) (by simpa using hle_σ 2)).1
  rw [ctSplineSpace_def] at hsL hsR
  have hcov : ⋃ τ, (powellSabinSplit T τ).closedSimplex = T.closedSimplex := by
    rw [← triDomain_powellSabinSplit T]; ext y; simp [SimplexSpline.mem_triDomain_iff]
  have hsub_ps : ∀ {s : T.closedSimplex → ℝ},
      s ∈ splineSpace T (cloughTocherSplit T) 0 d →
      s ∈ splineSpace T (powellSabinSplit T) 0 d := by
    intro s hs
    obtain ⟨F, hFs, hFr, hFp⟩ := (mem_splineSpace_iff T).mp hs
    refine (mem_splineSpace_iff T).mpr ⟨F, hFs, hFr, fun τ ↦ ?_⟩
    let m : Fin 3 := ⟨τ.val / 2, by omega⟩
    obtain ⟨p, hp, hpeq⟩ := hFp m
    refine ⟨p, hp, fun x hx ↦ hpeq x ?_⟩
    have hm := (mem_powellSabinSplit_closedSimplex_iff T τ).mp hx
    rw [psChamber_def] at hm
    rw [mem_cloughTocherSplit_closedSimplex_iff]
    fin_cases τ <;> dsimp only [m] at hm ⊢ <;>
      simp only [Nat.reduceDiv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, zero_add] <;>
      exact ⟨hm.1, by linarith, by linarith⟩
  refine eq_of_mem_splineSpace_of_eq_on_openSimplex hcov (powellSabinSplit_subset_closedSimplex T)
    (hsub_ps hsL) (hsub_ps hsR) fun τ x hx ↦ ?_
  have hσx_ps :
      ∃ τ' : Fin 6, Quadrature.triPermEquiv T σ x ∈ (powellSabinSplit T τ').openSimplex := by
    have hm := (mem_powellSabinSplit_openSimplex_iff T τ).mp hx
    let a := (psChamber τ).1; let b := (psChamber τ).2.1; let c := (psChamber τ).2.2
    have hch : ∀ t : Fin 6, (psChamber t).1 ≠ (psChamber t).2.1 ∧
        (psChamber t).2.1 ≠ (psChamber t).2.2 ∧ (psChamber t).1 ≠ (psChamber t).2.2 := by
      intro t; rw [psChamber_def]; fin_cases t <;> decide
    obtain ⟨hab, hbc, hac⟩ := hch τ
    have hex : ∃ t' : Fin 6, psChamber t' = (σ a, σ b, σ c) := by
      have h1 := σ.injective.ne hab; have h2 := σ.injective.ne hbc; have h3 := σ.injective.ne hac
      revert h1 h2 h3; generalize σ a = u, σ b = v, σ c = w
      fin_cases u <;> fin_cases v <;> fin_cases w <;> intro h1 h2 h3
      all_goals try exact absurd rfl h1
      all_goals try exact absurd rfl h2
      all_goals try exact absurd rfl h3
      exacts [⟨0, by simp [psChamber_def]⟩, ⟨5, by simp [psChamber_def]⟩,
        ⟨1, by simp [psChamber_def]⟩, ⟨2, by simp [psChamber_def]⟩,
        ⟨4, by simp [psChamber_def]⟩, ⟨3, by simp [psChamber_def]⟩]
    obtain ⟨t', ht'⟩ := hex
    refine ⟨t', (mem_powellSabinSplit_openSimplex_iff T t').mpr ?_⟩
    rw [ht', baryCoord_triPermEquiv, baryCoord_triPermEquiv, baryCoord_triPermEquiv,
      σ.symm_apply_apply, σ.symm_apply_apply, σ.symm_apply_apply]
    exact hm
  have hps_sub_ct : ∀ (t : Fin 6) {y : EuclideanSpace ℝ (Fin 2)},
      y ∈ (powellSabinSplit T t).openSimplex →
      y ∈ (cloughTocherSplit T ⟨t.val / 2, by omega⟩).openSimplex := fun t {y} hy ↦ by
    have hm := (mem_powellSabinSplit_openSimplex_iff T t).mp hy
    rw [psChamber_def] at hm
    rw [mem_cloughTocherSplit_openSimplex_iff]
    fin_cases t <;> dsimp only at hm ⊢ <;>
      simp only [Nat.reduceDiv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, zero_add] <;>
      exact ⟨hm.1, by linarith, by linarith⟩
  obtain ⟨τ', hτ'⟩ := hσx_ps
  have hx_ct := hps_sub_ct τ hx
  have hσx_ct := hps_sub_ct τ' hτ'
  have hxT := powellSabinSplit_subset_closedSimplex T τ
    ((powellSabinSplit T τ).openSimplex_subset_closedSimplex hx)
  have hσxT := (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr hxT
  have eL := ctSplineFun_eq_ctRawSpline_on_openSimplex T (i := mult 0) (j := mult 1) (k := mult 2)
    (ℓ := ℓ) (by omega) ⟨τ'.val / 2, by omega⟩ hσx_ct
  have eR := ctSplineFun_eq_ctRawSpline_on_openSimplex T (i := mult (σ 0)) (j := mult (σ 1))
    (k := mult (σ 2)) (ℓ := ℓ) (by omega) ⟨τ.val / 2, by omega⟩ hx_ct
  rw [ctSplineFun_def, extendZeroLinear_apply_of_mem T _ hσxT] at eL
  rw [ctSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT] at eR
  rw [permOnTriangle_apply, eL, eR, ctRawSpline_def, ctRawSpline_def,
    ← normAreaSpline_triPermEquiv T σ _
      (isOffKnotLines_ctKnots_psOpenSimplex T (mult (σ 0)) (mult (σ 1)) (mult (σ 2)) ℓ τ hx)]
  have hd_eq : mult 0 + mult 1 + mult 2 + ℓ - 3 =
      mult (σ 0) + mult (σ 1) + mult (σ 2) + ℓ - 3 := by omega
  let e : Fin ((mult 0 + mult 1 + mult 2 + ℓ - 3) + 3) ≃
      Fin ((mult (σ 0) + mult (σ 1) + mult (σ 2) + ℓ - 3) + 3) :=
    finCongr (congrArg (· + 3) hd_eq)
  rw [← congrFun (normAreaSpline_congr_deg T hd_eq _) (Quadrature.triPermEquiv T σ x)]
  refine (normAreaSpline_eq_of_card_filter_eq T _ _ (fun q ↦ ?_) _).symm
  obtain ⟨c0, c1, c2, cℓ, co⟩ := card_filter_ctKnots T (i := mult 0) (j := mult 1) (k := mult 2)
    (ℓ := ℓ) (by omega)
  obtain ⟨d0, d1, d2, dℓ, do_⟩ := card_filter_ctKnots T (i := mult (σ 0)) (j := mult (σ 1))
    (k := mult (σ 2)) (ℓ := ℓ) (by omega)
  have he_bij : (Finset.univ.filter fun s ↦
      ((Quadrature.triPermEquiv T σ ∘
        ctKnots T (mult (σ 0)) (mult (σ 1)) (mult (σ 2)) ℓ) ∘ e) s = q).card =
      (Finset.univ.filter fun s ↦
        ctKnots T (mult (σ 0)) (mult (σ 1)) (mult (σ 2)) ℓ s =
          Quadrature.triPermEquiv T σ⁻¹ q).card := by
    refine Finset.card_bij (fun s _ ↦ e s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, ?_, e.apply_symm_apply s⟩)
    · have h := (Finset.mem_filter.mp hs).2; simp only [Function.comp_apply] at h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← h, ← Quadrature.triPermEquiv_mul_apply, inv_mul_cancel, Quadrature.triPermEquiv_one]
      rfl
    · have h := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Function.comp_apply, e.apply_symm_apply, h, ← Quadrature.triPermEquiv_mul_apply,
        mul_inv_cancel, Quadrature.triPermEquiv_one]
      rfl
  rw [he_bij]
  have hv_case : ∀ a : Fin 3,
      (Finset.univ.filter fun s ↦
        ctKnots T (mult (σ 0)) (mult (σ 1)) (mult (σ 2)) ℓ s = T.points (σ⁻¹ a)).card =
        mult a := fun a ↦ by
    rcases (by generalize σ⁻¹ a = u; fin_cases u <;> tauto :
        σ⁻¹ a = 0 ∨ σ⁻¹ a = 1 ∨ σ⁻¹ a = 2) with h | h | h
    · have ha : a = σ 0 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h, d0, ha]
    · have ha : a = σ 1 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h, d1, ha]
    · have ha : a = σ 2 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h, d2, ha]
  by_cases hq0 : q = T.points 0
  · subst hq0; rw [Quadrature.triPermEquiv_points, c0, hv_case 0]
  · by_cases hq1 : q = T.points 1
    · subst hq1; rw [Quadrature.triPermEquiv_points, c1, hv_case 1]
    · by_cases hq2 : q = T.points 2
      · subst hq2; rw [Quadrature.triPermEquiv_points, c2, hv_case 2]
      · by_cases hqc : q = Quadrature.type0Point T
        · subst hqc; rw [Quadrature.triPermEquiv_type0Point, cℓ, dℓ]
        · have hne_p : ∀ a : Fin 3, Quadrature.triPermEquiv T σ⁻¹ q ≠ T.points a := fun a e' ↦ by
            have h := congrArg (Quadrature.triPermEquiv T σ) e'
            simp only [← Quadrature.triPermEquiv_mul_apply, mul_inv_cancel,
              Quadrature.triPermEquiv_one, AffineEquiv.refl_apply,
              Quadrature.triPermEquiv_points] at h
            generalize σ a = b at h; fin_cases b <;> tauto
          have hnec : Quadrature.triPermEquiv T σ⁻¹ q ≠ Quadrature.type0Point T := fun e' ↦ hqc (by
            have h := congrArg (Quadrature.triPermEquiv T σ) e'
            simpa [← Quadrature.triPermEquiv_mul_apply] using h)
          rw [co q hq0 hq1 hq2 hqc, do_ _ (hne_p 0) (hne_p 1) (hne_p 2) hnec]

/-- Exact integral of each of the three central Clough--Tocher simplex splines:
$\int_T \mathcal{N}(r, r+1, r+1, 1) = \int_T \mathcal{N}(r+1, r, r+1, 1) =
\int_T \mathcal{N}(r+1, r+1, r, 1) = \frac{|T|}{\binom{3r+2}{2}}$. -/
theorem setIntegral_ctCentralSplines (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    (∫ x in T.closedSimplex, ctSplineFun T r (r + 1) (r + 1) 1 x) =
      triAreaOf T / ((3 * r + 2).choose 2 : ℝ) ∧
    (∫ x in T.closedSimplex, ctSplineFun T (r + 1) r (r + 1) 1 x) =
      triAreaOf T / ((3 * r + 2).choose 2 : ℝ) ∧
    (∫ x in T.closedSimplex, ctSplineFun T (r + 1) (r + 1) r 1 x) =
      triAreaOf T / ((3 * r + 2).choose 2 : ℝ) := by
  have hp1 : permOnTriangle T (Equiv.swap 0 1) (ctSplineOnTriangle T r (r + 1) (r + 1) 1) =
      ctSplineOnTriangle T (r + 1) r (r + 1) 1 :=
    permOnTriangle_ctSplineOnTriangle T (Equiv.swap 0 1) ![r, r + 1, r + 1] (d := 3 * r)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  have hp2 : permOnTriangle T (Equiv.swap 0 2) (ctSplineOnTriangle T r (r + 1) (r + 1) 1) =
      ctSplineOnTriangle T (r + 1) (r + 1) r 1 :=
    permOnTriangle_ctSplineOnTriangle T (Equiv.swap 0 2) ![r, r + 1, r + 1] (d := 3 * r)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  have hi1 : (∫ x in T.closedSimplex, ctSplineFun T (r + 1) r (r + 1) 1 x) =
      ∫ x in T.closedSimplex, ctSplineFun T r (r + 1) (r + 1) 1 x := by
    rw [ctSplineFun_def, ← hp1, extendZeroLinear_permOnTriangle]
    simp only [Function.comp_apply]
    rw [Quadrature.setIntegral_comp_triPermEquiv]; rfl
  have hi2 : (∫ x in T.closedSimplex, ctSplineFun T (r + 1) (r + 1) r 1 x) =
      ∫ x in T.closedSimplex, ctSplineFun T r (r + 1) (r + 1) 1 x := by
    rw [ctSplineFun_def, ← hp2, extendZeroLinear_permOnTriangle]
    simp only [Function.comp_apply]
    rw [Quadrature.setIntegral_comp_triPermEquiv]; rfl
  have hbt : (r + 1, r + 1, r + 1) ∈ bernsteinTriples (3 * r) :=
    mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have hB_int : (∫ x in T.closedSimplex, ctSplineFun T (r + 1) (r + 1) (r + 1) 0 x) =
      triAreaOf T / ((3 * r + 2).choose 2 : ℝ) := by
    rw [ctSplineFun_def, ctSplineOnTriangle_bernstein T hbt, bernsteinOnTriangle_def,
      setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt]
  have hs0 := (ctSplineOnTriangle_mem_ctSplineSpace T (i := r) (j := r + 1) (k := r + 1) (ℓ := 1)
    (ρ := 2 * r - 1) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)).1
  have hs1 := (ctSplineOnTriangle_mem_ctSplineSpace T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1)
    (ρ := 2 * r - 1) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)).1
  have hs2 := (ctSplineOnTriangle_mem_ctSplineSpace T (i := r + 1) (j := r + 1) (k := r) (ℓ := 1)
    (ρ := 2 * r - 1) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)).1
  rw [ctSplineSpace_def] at hs0 hs1 hs2
  have hint0 := integrableOn_extendZero_of_mem_splineSpace hs0
  have hint1 := integrableOn_extendZero_of_mem_splineSpace hs1
  have hint2 := integrableOn_extendZero_of_mem_splineSpace hs2
  rw [← ctSplineFun_def] at hint0 hint1 hint2
  have hcen := congrArg (fun s ↦ ∫ x in T.closedSimplex, extendZeroLinear T s x)
    (ctSplineOnTriangle_bernstein_central T hr)
  simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← ctSplineFun_def]
    at hcen
  have hi012 : (∫ a in T.closedSimplex,
      ctSplineFun T r (r + 1) (r + 1) 1 a + ctSplineFun T (r + 1) r (r + 1) 1 a +
        ctSplineFun T (r + 1) (r + 1) r 1 a) =
      (∫ a in T.closedSimplex, ctSplineFun T r (r + 1) (r + 1) 1 a) +
      (∫ a in T.closedSimplex, ctSplineFun T (r + 1) r (r + 1) 1 a) +
      (∫ a in T.closedSimplex, ctSplineFun T (r + 1) (r + 1) r 1 a) :=
    (integral_add (hint0.add hint1) hint2).trans (congrArg (· + _) (integral_add hint0 hint1))
  rw [integral_const_mul, hi012, hB_int, hi1, hi2] at hcen
  exact ⟨by linarith, by linarith, by linarith⟩

end CloughTocherSplines

end Papers.arxiv_2412_06678
