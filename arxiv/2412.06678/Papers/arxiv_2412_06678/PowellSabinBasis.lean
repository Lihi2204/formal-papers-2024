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

public import Papers.arxiv_2412_06678.PowellSabinDimension
public import Papers.arxiv_2412_06678.PowellSabinSplines

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Powell--Sabin Edge-Spline Independence and Normalized Simplex Spline Basis

This module formalizes the symmetry, exact integration, edge-spline jump lemma, and normalized
simplex spline basis for $\mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}})$ from Section 4
(`\label{sec:PS-split}`, lines 709--742 and 759) of Eddargani, Manni, and Speleers
(`arXiv:2412.06678`) under standard Lean axioms:

1. **$\mathfrak{S}_3$ permutation equivariance and exact integrals of Powell--Sabin edge splines**:
   `permOnTriangle_psSplineOnTriangle` and `setIntegral_psEdgeSplines` (line 759).
2. **Polynomial characterization of edge-spline linear combinations**:
   `not_mem_polyOnTriangle_psEdgeSpline` and `ps_linear_comb_mem_polyOnTriangle_iff` (Lemma 4.2,
   lines 710--721).
3. **Normalized simplex spline basis for $\mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}})$**:
   `psBasisIndices`, `card_psBasisIndices`, `psBasisOnTriangle`,
   `psBasisOnTriangle_mem_psSplineSpace`, `linearIndependent_psBasisOnTriangle`, bundled
   `Module.Basis` `psSplineBasis`, and set-level `psBasisSet` / `psBasisSet_isBasis`
   (`\label{eq:PS-basis}`, Proposition 4.3, lines 724--742).

## Main declarations

- `Papers.arxiv_2412_06678.permOnTriangle_psSplineOnTriangle`,
  `Papers.arxiv_2412_06678.setIntegral_psEdgeSplines`.
- `Papers.arxiv_2412_06678.not_mem_polyOnTriangle_psEdgeSpline`,
  `Papers.arxiv_2412_06678.ps_linear_comb_mem_polyOnTriangle_iff`.
- `Papers.arxiv_2412_06678.psBasisIndices`, `Papers.arxiv_2412_06678.psBasisOnTriangle`,
  `Papers.arxiv_2412_06678.linearIndependent_psBasisOnTriangle`,
  `Papers.arxiv_2412_06678.psSplineBasis`, `Papers.arxiv_2412_06678.psBasisSet`,
  `Papers.arxiv_2412_06678.psBasisSet_isBasis`.

## Source correspondence

- `EMS_MCOM_final.tex`, Lemma 4.2 (`\label{lem:PS-jump}`, lines 710--721), Proposition 4.3
  (`\label{prop:PS-basis}`, lines 724--742), and edge-spline integral
  formula (line 759).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset MeasureTheory Set

/-! ### 1. $\mathfrak{S}_3$ Symmetry and Exact Integrals of Powell--Sabin Splines -/

section SymmetryAndIntegrals

/-- The three edge-adjacent degree-`2r` Bernstein triples `(1, r+1, r+1)`, `(r+1, 1, r+1)`, and
`(r+1, r+1, 1)` belong to `bernsteinTriples (2 * r)` for every `r : ℕ`. -/
theorem psEdgeBernsteinTriples_mem (r : ℕ) :
    (1, r + 1, r + 1) ∈ bernsteinTriples (2 * r) ∧
    (r + 1, 1, r + 1) ∈ bernsteinTriples (2 * r) ∧
    (r + 1, r + 1, 1) ∈ bernsteinTriples (2 * r) :=
  ⟨mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
   mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
   mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩

private lemma triPermEquiv_edgeMidpoint_opp (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    Quadrature.triPermEquiv T σ (edgeMidpoint T (a + 1)) = edgeMidpoint T (σ a + 1) := by
  have hlin : ∀ u v : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = AffineMap.lineMap u v (1 / 2 : ℝ) := fun u v ↦ by
    rw [AffineMap.lineMap_apply_module]; norm_num
  rw [edgeMidpoint_def, show a + 1 + 1 = a + 2 from add_assoc a 1 1, hlin]
  change (Quadrature.triPermEquiv T σ).toAffineMap
    (AffineMap.lineMap (T.points (a + 1)) (T.points (a + 2)) (1 / 2 : ℝ)) = _
  rw [AffineMap.apply_lineMap]
  simp only [AffineEquiv.coe_toAffineMap, Quadrature.triPermEquiv_points, ← hlin, edgeMidpoint_def,
    show σ a + 1 + 1 = σ a + 2 from add_assoc (σ a) 1 1]
  have h1 : σ (a + 1) ≠ σ a := σ.injective.ne (by fin_cases a <;> decide)
  have h2 : σ (a + 2) ≠ σ a := σ.injective.ne (by fin_cases a <;> decide)
  have h12 : σ (a + 1) ≠ σ (a + 2) := σ.injective.ne (by fin_cases a <;> decide)
  rcases (by generalize σ a = x; fin_cases x <;> tauto : σ a = 0 ∨ σ a = 1 ∨ σ a = 2)
    with hu | hu | hu <;>
  rcases (by generalize σ (a + 1) = x; fin_cases x <;> tauto :
      σ (a + 1) = 0 ∨ σ (a + 1) = 1 ∨ σ (a + 1) = 2) with hv | hv | hv <;>
  rcases (by generalize σ (a + 2) = x; fin_cases x <;> tauto :
      σ (a + 2) = 0 ∨ σ (a + 2) = 1 ∨ σ (a + 2) = 2) with hw | hw | hw <;>
  (rw [hu] at h1 h2 ⊢; rw [hv] at h1 h12 ⊢; rw [hw] at h2 h12 ⊢)
  all_goals try exact absurd rfl h1
  all_goals try exact absurd rfl h2
  all_goals try exact absurd rfl h12
  all_goals first | rfl | exact add_comm _ _

private lemma exists_powellSabinSplit_openSimplex_triPermEquiv
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (σ : Equiv.Perm (Fin 3))
    {τ : Fin 6} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (powellSabinSplit T τ).openSimplex) :
    ∃ τ' : Fin 6, Quadrature.triPermEquiv T σ x ∈ (powellSabinSplit T τ').openSimplex := by
  have hm := (mem_powellSabinSplit_openSimplex_iff T τ).mp hx
  let a := (psChamber τ).1; let b := (psChamber τ).2.1; let c := (psChamber τ).2.2
  have hch : ∀ t : Fin 6, (psChamber t).1 ≠ (psChamber t).2.1 ∧
      (psChamber t).2.1 ≠ (psChamber t).2.2 ∧ (psChamber t).1 ≠ (psChamber t).2.2 := by
    intro t; rw [psChamber_def]; fin_cases t <;> decide
  obtain ⟨hab, hbc, hac⟩ := hch τ
  have hex : ∃ t' : Fin 6, psChamber t' = (σ a, σ b, σ c) := by
    have h1 := σ.injective.ne hab; have h2 := σ.injective.ne hbc; have h3 := σ.injective.ne hac
    revert h1 h2 h3; generalize σ a = p, σ b = q, σ c = r
    fin_cases p <;> fin_cases q <;> fin_cases r <;> intro h1 h2 h3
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

private lemma psKnots_card_filter_triPermEquiv
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (v u : Fin 3 → ℕ)
    (h3L : 3 ≤ v 0 + v 1 + v 2 + u 2 + u 0 + u 1)
    (h3R : 3 ≤ v (σ 0) + v (σ 1) + v (σ 2) + u (σ 2) + u (σ 0) + u (σ 1))
    (hd_eq : v 0 + v 1 + v 2 + u 2 + u 0 + u 1 - 3 =
      v (σ 0) + v (σ 1) + v (σ 2) + u (σ 2) + u (σ 0) + u (σ 1) - 3)
    (q : EuclideanSpace ℝ (Fin 2)) :
    by classical exact
      (Finset.univ.filter fun s ↦
        ((Quadrature.triPermEquiv T σ ∘
          psKnots T (v (σ 0)) (v (σ 1)) (v (σ 2)) (u (σ 2)) (u (σ 0)) (u (σ 1))) ∘
            finCongr (congrArg (· + 3) hd_eq)) s = q).card =
      (Finset.univ.filter fun s ↦ psKnots T (v 0) (v 1) (v 2) (u 2) (u 0) (u 1) s = q).card := by
  classical
  let ec := finCongr (congrArg (· + 3) hd_eq)
  obtain ⟨cv0, cv1, cv2, cu2, cu0, cu1, co⟩ := card_filter_psKnots T h3L
  obtain ⟨dv0, dv1, dv2, du2, du0, du1, do_⟩ := card_filter_psKnots T h3R
  have he_bij : (Finset.univ.filter fun s ↦
      ((Quadrature.triPermEquiv T σ ∘
        psKnots T (v (σ 0)) (v (σ 1)) (v (σ 2)) (u (σ 2)) (u (σ 0)) (u (σ 1))) ∘ ec) s = q).card =
      (Finset.univ.filter fun s ↦
        psKnots T (v (σ 0)) (v (σ 1)) (v (σ 2)) (u (σ 2)) (u (σ 0)) (u (σ 1)) s =
          Quadrature.triPermEquiv T σ⁻¹ q).card := by
    refine Finset.card_bij (fun s _ ↦ ec s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ ec.injective h)
      (fun s hs ↦ ⟨ec.symm s, ?_, ec.apply_symm_apply s⟩)
    · have h := (Finset.mem_filter.mp hs).2; simp only [Function.comp_apply] at h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← h, ← Quadrature.triPermEquiv_mul_apply, inv_mul_cancel, Quadrature.triPermEquiv_one]
      rfl
    · have h := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Function.comp_apply, ec.apply_symm_apply, h, ← Quadrature.triPermEquiv_mul_apply,
        mul_inv_cancel, Quadrature.triPermEquiv_one]
      rfl
  rw [he_bij]
  have hv_case : ∀ a : Fin 3,
      (Finset.univ.filter fun s ↦
        psKnots T (v (σ 0)) (v (σ 1)) (v (σ 2)) (u (σ 2)) (u (σ 0)) (u (σ 1)) s =
          T.points (σ⁻¹ a)).card = v a := fun a ↦ by
    rcases (by generalize σ⁻¹ a = z; fin_cases z <;> tauto :
        σ⁻¹ a = 0 ∨ σ⁻¹ a = 1 ∨ σ⁻¹ a = 2) with h | h | h
    · have ha : a = σ 0 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h, dv0, ha]
    · have ha : a = σ 1 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h, dv1, ha]
    · have ha : a = σ 2 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h, dv2, ha]
  have hu_case : ∀ a : Fin 3,
      (Finset.univ.filter fun s ↦
        psKnots T (v (σ 0)) (v (σ 1)) (v (σ 2)) (u (σ 2)) (u (σ 0)) (u (σ 1)) s =
          edgeMidpoint T (σ⁻¹ a + 1)).card = u a := fun a ↦ by
    rcases (by generalize σ⁻¹ a = z; fin_cases z <;> tauto :
        σ⁻¹ a = 0 ∨ σ⁻¹ a = 1 ∨ σ⁻¹ a = 2) with h | h | h
    · have ha : a = σ 0 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h]; simp only [Fin.isValue, zero_add, du0, ha]
    · have ha : a = σ 1 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h]; simp only [Fin.isValue, Fin.reduceAdd, du1, ha]
    · have ha : a = σ 2 := by rw [← h]; exact (σ.apply_symm_apply a).symm
      rw [h]; simp only [Fin.isValue, Fin.reduceAdd, du2, ha]
  by_cases hq0 : q = T.points 0
  · subst hq0; rw [Quadrature.triPermEquiv_points, cv0, hv_case 0]
  · by_cases hq1 : q = T.points 1
    · subst hq1; rw [Quadrature.triPermEquiv_points, cv1, hv_case 1]
    · by_cases hq2 : q = T.points 2
      · subst hq2; rw [Quadrature.triPermEquiv_points, cv2, hv_case 2]
      · by_cases hm0 : q = edgeMidpoint T 0
        · subst hm0
          have hm0_eq : edgeMidpoint T 0 = edgeMidpoint T (2 + 1) := rfl
          rw [hm0_eq, triPermEquiv_edgeMidpoint_opp, ← hm0_eq, cu2, hu_case 2]
        · by_cases hm1 : q = edgeMidpoint T 1
          · subst hm1
            have hm1_eq : edgeMidpoint T 1 = edgeMidpoint T (0 + 1) := rfl
            rw [hm1_eq, triPermEquiv_edgeMidpoint_opp, ← hm1_eq, cu0, hu_case 0]
          · by_cases hm2 : q = edgeMidpoint T 2
            · subst hm2
              have hm2_eq : edgeMidpoint T 2 = edgeMidpoint T (1 + 1) := rfl
              rw [hm2_eq, triPermEquiv_edgeMidpoint_opp, ← hm2_eq, cu1, hu_case 1]
            · have hne_p : ∀ a : Fin 3, Quadrature.triPermEquiv T σ⁻¹ q ≠ T.points a :=
                fun a e ↦ by
                  have h := congrArg (Quadrature.triPermEquiv T σ) e
                  simp only [← Quadrature.triPermEquiv_mul_apply, mul_inv_cancel,
                    Quadrature.triPermEquiv_one, AffineEquiv.refl_apply,
                    Quadrature.triPermEquiv_points] at h
                  generalize σ a = b at h; fin_cases b <;> tauto
              have hne_m : ∀ a : Fin 3, Quadrature.triPermEquiv T σ⁻¹ q ≠ edgeMidpoint T a :=
                fun a e ↦ by
                  have ha : a = (a - 1) + 1 := (sub_add_cancel a 1).symm
                  rw [ha] at e
                  have h := congrArg (Quadrature.triPermEquiv T σ) e
                  rw [← Quadrature.triPermEquiv_mul_apply, mul_inv_cancel,
                    Quadrature.triPermEquiv_one, AffineEquiv.refl_apply,
                    triPermEquiv_edgeMidpoint_opp] at h
                  generalize σ (a - 1) + 1 = b at h; fin_cases b <;> tauto
              rw [co q hq0 hq1 hq2 hm0 hm1 hm2,
                do_ _ (hne_p 0) (hne_p 1) (hne_p 2) (hne_m 0) (hne_m 1) (hne_m 2)]

/-- $\mathfrak{S}_3$ permutation equivariance of single-midpoint Powell--Sabin simplex splines:
writing `v : Fin 3 → ℕ` for the vertex multiplicities `(i, j, k)` and `u : Fin 3 → ℕ` for the
opposite-midpoint multiplicities `(m, n, ℓ)` (`u 0 = m`, `u 1 = n`, `u 2 = ℓ`), `permOnTriangle T σ`
permutes both `v` and `u` simultaneously by `σ`. -/
theorem permOnTriangle_psSplineOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (v u : Fin 3 → ℕ) {d : ℕ}
    (hd : v 0 + v 1 + v 2 + u 2 + u 0 + u 1 = d + 3)
    (e : Fin 3) (he : ∀ a : Fin 3, a ≠ e + 2 → u a = 0)
    (hmult : v (e + 2) + u (e + 2) ≤ d + 1) :
    permOnTriangle T σ (psSplineOnTriangle T (v 0) (v 1) (v 2) (u 2) (u 0) (u 1)) =
      psSplineOnTriangle T (v (σ 0)) (v (σ 1)) (v (σ 2)) (u (σ 2)) (u (σ 0)) (u (σ 1)) := by
  have hsum_v : v (σ 0) + v (σ 1) + v (σ 2) = v 0 + v 1 + v 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ v
  have hsum_u : u (σ 0) + u (σ 1) + u (σ 2) = u 0 + u 1 + u 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ u
  let e' : Fin 3 := σ⁻¹ (e + 2) - 2
  have he'2 : e' + 2 = σ⁻¹ (e + 2) := sub_add_cancel _ 2
  have hσe' : σ (e' + 2) = e + 2 := by rw [he'2]; exact σ.apply_symm_apply (e + 2)
  have hsL : permOnTriangle T σ (psSplineOnTriangle T (v 0) (v 1) (v 2) (u 2) (u 0) (u 1)) ∈
      psSplineSpace T 0 d := permOnTriangle_mem_psSplineSpace T σ <|
    psSplineOnTriangle_mem_psSplineSpace T hd e
      (by
        rcases (by fin_cases e <;> decide : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
          exact ⟨he _ (by decide), he _ (by decide)⟩)
      (by fin_cases e <;> simpa using hmult)
  have hsR : psSplineOnTriangle T (v (σ 0)) (v (σ 1)) (v (σ 2)) (u (σ 2)) (u (σ 0)) (u (σ 1)) ∈
      psSplineSpace T 0 d :=
    psSplineOnTriangle_mem_psSplineSpace T (by omega) e'
      (by
        have hu' : ∀ b : Fin 3, b ≠ e' + 2 → u (σ b) = 0 := fun b hb ↦
          he (σ b) fun h ↦ hb (by rw [← hσe'] at h; exact σ.injective h)
        rcases (by generalize e' = b; fin_cases b <;> tauto : e' = 0 ∨ e' = 1 ∨ e' = 2)
            with h | h | h <;> rw [h] at hu' ⊢ <;>
          exact ⟨hu' _ (by decide), hu' _ (by decide)⟩)
      (by
        have hve' : v (σ (e' + 2)) + u (σ (e' + 2)) ≤ d + 1 := by rwa [hσe']
        revert hve'; generalize e' = b; fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, psMedCount_zero, psMedCount_one,
            psMedCount_two, Fin.isValue, Fin.reduceAdd, zero_add, add_zero] <;> exact id)
  have hsingleL : IsSingleMidpoint (u 2) (u 0) (u 1) := by
    rcases (by fin_cases e <;> decide : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · exact Or.inl ⟨he 0 (by decide), he 1 (by decide)⟩
    · exact Or.inr (Or.inl ⟨he 2 (by decide), he 1 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨he 2 (by decide), he 0 (by decide)⟩)
  have hsingleR : IsSingleMidpoint (u (σ 2)) (u (σ 0)) (u (σ 1)) := by
    have hu' : ∀ b : Fin 3, b ≠ e' + 2 → u (σ b) = 0 := fun b hb ↦
      he (σ b) fun h ↦ hb (by rw [← hσe'] at h; exact σ.injective h)
    rcases (by generalize e' = b; fin_cases b <;> tauto : e' = 0 ∨ e' = 1 ∨ e' = 2)
        with h | h | h <;> rw [h] at hu'
    · exact Or.inl ⟨hu' 0 (by decide), hu' 1 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hu' 2 (by decide), hu' 1 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hu' 2 (by decide), hu' 0 (by decide)⟩)
  rw [psSplineSpace_def] at hsL hsR
  have hcov : ⋃ τ, (powellSabinSplit T τ).closedSimplex = T.closedSimplex := by
    rw [← triDomain_powellSabinSplit T]; ext y; simp [SimplexSpline.mem_triDomain_iff]
  refine eq_of_mem_splineSpace_of_eq_on_openSimplex hcov (powellSabinSplit_subset_closedSimplex T)
    hsL hsR fun τ x hx ↦ ?_
  obtain ⟨τ', hτ'⟩ := exists_powellSabinSplit_openSimplex_triPermEquiv T σ hx
  have hxT := powellSabinSplit_subset_closedSimplex T τ
    ((powellSabinSplit T τ).openSimplex_subset_closedSimplex hx)
  have hσxT := (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr hxT
  have eL := psSplineFun_eq_psRawSpline_on_openSimplex T (i := v 0) (j := v 1) (k := v 2)
    (ℓ := u 2) (m := u 0) (n := u 1) (by omega) hsingleL τ' hτ'
  have eR := psSplineFun_eq_psRawSpline_on_openSimplex T (i := v (σ 0)) (j := v (σ 1))
    (k := v (σ 2)) (ℓ := u (σ 2)) (m := u (σ 0)) (n := u (σ 1)) (by omega) hsingleR τ hx
  rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hσxT] at eL
  rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT] at eR
  rw [permOnTriangle_apply, eL, eR, psRawSpline_def, psRawSpline_def,
    ← normAreaSpline_triPermEquiv T σ _
      (isOffKnotLines_psKnots_openSimplex T (by omega) hsingleR τ hx)]
  have hd_eq : v 0 + v 1 + v 2 + u 2 + u 0 + u 1 - 3 =
      v (σ 0) + v (σ 1) + v (σ 2) + u (σ 2) + u (σ 0) + u (σ 1) - 3 := by omega
  have hcongr_deg : ∀ {d₁ d₂ : ℕ} (hd' : d₁ = d₂) (K : Fin (d₂ + 3) → EuclideanSpace ℝ (Fin 2)),
      normAreaSpline T (K ∘ finCongr (congrArg (· + 3) hd')) = normAreaSpline T K := by
    intro d₁ d₂ hd' K; subst hd'; rfl
  rw [← congrFun (hcongr_deg hd_eq _) (Quadrature.triPermEquiv T σ x)]
  classical
  exact (normAreaSpline_eq_of_card_filter_eq T _ _
    (psKnots_card_filter_triPermEquiv T σ v u (by omega) (by omega) hd_eq) _).symm

/-- Exact integral $\frac{|T|}{\binom{2r+2}{2}}$ of all six Powell--Sabin edge basis splines in
`\label{eq:PS-basis}` (line 759) for `r ≥ 1`. -/
theorem setIntegral_psEdgeSplines (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    let I := triAreaOf T / ((2 * r + 2).choose 2 : ℝ)
    (∫ x in T.closedSimplex, psSplineFun T 1 r (r + 1) 0 1 0 x) = I ∧
    (∫ x in T.closedSimplex, psSplineFun T 1 (r + 1) r 0 1 0 x) = I ∧
    (∫ x in T.closedSimplex, psSplineFun T (r + 1) 1 r 0 0 1 x) = I ∧
    (∫ x in T.closedSimplex, psSplineFun T r 1 (r + 1) 0 0 1 x) = I ∧
    (∫ x in T.closedSimplex, psSplineFun T r (r + 1) 1 1 0 0 x) = I ∧
    (∫ x in T.closedSimplex, psSplineFun T (r + 1) r 1 1 0 0 x) = I := by
  intro I
  have hint_pair : ∀ (s₁ s₂ b : T.closedSimplex → ℝ),
      s₁ ∈ psSplineSpace T 0 (2 * r) → s₂ ∈ psSplineSpace T 0 (2 * r) →
      permOnTriangle T (Equiv.swap 0 1) s₁ = s₂ ∨
        permOnTriangle T (Equiv.swap 1 2) s₁ = s₂ ∨
        permOnTriangle T (Equiv.swap 0 2) s₁ = s₂ →
      b = (1 / 2 : ℝ) • (s₁ + s₂) →
      (∫ x in T.closedSimplex, extendZeroLinear T b x) = I →
      (∫ x in T.closedSimplex, extendZeroLinear T s₁ x) = I ∧
      (∫ x in T.closedSimplex, extendZeroLinear T s₂ x) = I := by
    intro s₁ s₂ b hs1 hs2 hperm hhalf hbI
    have heq_int : (∫ x in T.closedSimplex, extendZeroLinear T s₂ x) =
        ∫ x in T.closedSimplex, extendZeroLinear T s₁ x := by
      rcases hperm with hp | hp | hp <;>
        (rw [← hp, extendZeroLinear_permOnTriangle]; simp only [Function.comp_apply];
         rw [Quadrature.setIntegral_comp_triPermEquiv])
    rw [psSplineSpace_def] at hs1 hs2
    have hi1 := integrableOn_extendZero_of_mem_splineSpace hs1
    have hi2 := integrableOn_extendZero_of_mem_splineSpace hs2
    have hc := congrArg (fun s ↦ ∫ x in T.closedSimplex, extendZeroLinear T s x) hhalf
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hc
    rw [integral_const_mul, integral_add hi1 hi2, hbI, heq_int] at hc
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hbt1, hbt2, hbt0⟩ := psEdgeBernsteinTriples_mem r
  obtain ⟨he1, he2, he0⟩ := psSplineOnTriangle_bernstein_edge T hr
  have hsw12 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  have hsw02 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  have hsw01 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
  obtain ⟨i1, i2⟩ := hint_pair _ _ _
    (psSplineOnTriangle_mem_psSplineSpace T (by omega) 1 ⟨rfl, rfl⟩
      (by simp only [psMedCount_one]; omega))
    (psSplineOnTriangle_mem_psSplineSpace T (by omega) 1 ⟨rfl, rfl⟩
      (by simp only [psMedCount_one]; omega))
    (Or.inr (Or.inl <| by
      have h := permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2)
        ![1, r, r + 1] ![1, 0, 0] (d := 2 * r) (by simp; omega) 1
        (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
      simpa [hsw12.1, hsw12.2.1, hsw12.2.2] using h))
    he1
    (by rw [psSplineOnTriangle_bernstein T hbt1, bernsteinOnTriangle_def,
          setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt1])
  obtain ⟨i3, i4⟩ := hint_pair _ _ _
    (psSplineOnTriangle_mem_psSplineSpace T (by omega) 2 ⟨rfl, rfl⟩
      (by simp only [psMedCount_two]; omega))
    (psSplineOnTriangle_mem_psSplineSpace T (by omega) 2 ⟨rfl, rfl⟩
      (by simp only [psMedCount_two]; omega))
    (Or.inr (Or.inr <| by
      have h := permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2)
        ![r + 1, 1, r] ![0, 1, 0] (d := 2 * r) (by simp; omega) 2
        (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
      simpa [hsw02.1, hsw02.2.1, hsw02.2.2] using h))
    he2
    (by rw [psSplineOnTriangle_bernstein T hbt2, bernsteinOnTriangle_def,
          setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt2])
  obtain ⟨i5, i6⟩ := hint_pair _ _ _
    (psSplineOnTriangle_mem_psSplineSpace T (by omega) 0 ⟨rfl, rfl⟩
      (by simp only [psMedCount_zero]; omega))
    (psSplineOnTriangle_mem_psSplineSpace T (by omega) 0 ⟨rfl, rfl⟩
      (by simp only [psMedCount_zero]; omega))
    (Or.inl <| by
      have h := permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 1)
        ![r, r + 1, 1] ![0, 0, 1] (d := 2 * r) (by simp; omega) 0
        (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
      simpa [hsw01.1, hsw01.2.1, hsw01.2.2] using h)
    he0
    (by rw [psSplineOnTriangle_bernstein T hbt0, bernsteinOnTriangle_def,
          setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt0])
  simp only [psSplineFun_def]
  exact ⟨i1, i2, i3, i4, i5, i6⟩

end SymmetryAndIntegrals

/-! ### 2. Polynomial Characterization of Edge-Spline Linear Combinations -/

section EdgeSplineIndependence

private lemma knotCountOnLine_psEdge0_baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    SimplexSpline.knotCountOnLine (psKnots T r (r + 1) 1 1 0 0) (baryCoord T 0) = r + 2 ∧
    SimplexSpline.knotCountOnLine (psKnots T r (r + 1) 1 1 0 0) (baryCoord T 1) = r + 1 := by
  classical
  have hinj := T.independent.injective
  have hp01 : T.points 0 ≠ T.points 1 := hinj.ne (by decide)
  have hp02 : T.points 0 ≠ T.points 2 := hinj.ne (by decide)
  have hp12 : T.points 1 ≠ T.points 2 := hinj.ne (by decide)
  have hpm : ∀ a : Fin 3, T.points a ≠ edgeMidpoint T 0 := fun a h ↦ by
    have hb := congrArg (baryCoord T a) h
    simp only [baryCoord_points, ↓reduceIte, baryCoord_edgeMidpoint] at hb
    split_ifs at hb <;> norm_num at hb
  obtain ⟨ci, cj, ck, _, _, _, _⟩ := card_filter_psKnots T
    (i := r) (j := r + 1) (k := 1) (ℓ := 1) (m := 0) (n := 0) (by omega)
  have hmem : ∀ s, psKnots T r (r + 1) 1 1 0 0 s = T.points 0 ∨
      psKnots T r (r + 1) 1 1 0 0 s = T.points 1 ∨
      psKnots T r (r + 1) 1 1 0 0 s = T.points 2 ∨
      psKnots T r (r + 1) 1 1 0 0 s = edgeMidpoint T 0 := by
    intro s; rw [psKnots_def]; have := s.2
    split_ifs <;> tauto
  refine ⟨?_, ?_⟩
  · rw [SimplexSpline.knotCountOnLine_def]; dsimp only
    rw [Finset.filter_congr_decidable Finset.univ
      (fun s ↦ baryCoord T 0 (psKnots T r (r + 1) 1 1 0 0 s) = 0) _]
    have hdisj : Disjoint
        (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 1)
        (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 2) :=
      Finset.disjoint_filter.mpr fun _ _ a b ↦ hp12 (a ▸ b)
    have hfilt : (Finset.univ.filter fun s ↦ baryCoord T 0 (psKnots T r (r + 1) 1 1 0 0 s) = 0) =
        (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 1) ∪
          (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 2) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hmem s with hs | hs | hs | hs <;> rw [hs] <;>
        simp [hp01, hp02, hp12, hp12.symm, (hpm 1).symm, (hpm 2).symm]
    rw [hfilt, Finset.card_union_of_disjoint hdisj, cj, ck]
  · rw [SimplexSpline.knotCountOnLine_def]; dsimp only
    rw [Finset.filter_congr_decidable Finset.univ
      (fun s ↦ baryCoord T 1 (psKnots T r (r + 1) 1 1 0 0 s) = 0) _]
    have hdisj : Disjoint
        (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 0)
        (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 2) :=
      Finset.disjoint_filter.mpr fun _ _ a b ↦ hp02 (a ▸ b)
    have hfilt : (Finset.univ.filter fun s ↦ baryCoord T 1 (psKnots T r (r + 1) 1 1 0 0 s) = 0) =
        (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 0) ∪
          (Finset.univ.filter fun s ↦ psKnots T r (r + 1) 1 1 0 0 s = T.points 2) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hmem s with hs | hs | hs | hs <;> rw [hs] <;>
        simp [hp01.symm, hp02, hp02.symm, hp12, (hpm 0).symm, (hpm 2).symm]
    rw [hfilt, Finset.card_union_of_disjoint hdisj, ci, ck]

/-- The edge Powell--Sabin simplex spline $\mathcal{N}_{\mathrm{PS}}(r, r+1, 1, 1, 0, 0)$ is not a
global polynomial of degree `≤ 2 * r` on `T` for any `r ≥ 1`. -/
theorem not_mem_polyOnTriangle_psEdgeSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    psSplineOnTriangle T r (r + 1) 1 1 0 0 ∉ polyOnTriangle T (2 * r) := by
  intro hpoly
  obtain ⟨p, hp, hps⟩ := (mem_polyOnTriangle_iff T).mp hpoly
  obtain ⟨P, hPdeg, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp
  obtain ⟨kc0, kc1⟩ := knotCountOnLine_psEdge0_baryCoord T hr
  obtain ⟨Ppos, Pneg, _, _, hPpos_raw, hPneg_raw, _, _, hPpos_cl, hPneg_cl, _⟩ :=
    psSplineOnTriangle_twoPiece_and_mem T (i := r) (j := r + 1) (k := 1)
      (ℓ := 1) (m := 0) (n := 0) (ρ := 0) (d := 2 * r) (by omega) 0 ⟨rfl, rfl⟩
      (by simp only [psMedCount_zero]; omega)
  have hPpos_eq : Ppos = P := sub_eq_zero.mp <|
    SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (psHalfTrianglePos T 0))
      (openSimplex_nonempty_triangle (psHalfTrianglePos T 0)) fun x hx ↦ by
        have hxc := (psHalfTrianglePos T 0).openSimplex_subset_closedSimplex hx
        have e1 := hPpos_cl x hxc
        have e2 : psSplineOnTriangle T r (r + 1) 1 1 0 0
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hxc⟩ =
            SimplexSpline.polyEval2 P x := by
          simpa using
            (congrFun hps ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hxc⟩).symm
        rw [map_sub, Pi.sub_apply, ← e1, e2, sub_self]
  have hPneg_eq : Pneg = P := sub_eq_zero.mp <|
    SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (psHalfTriangleNeg T 0))
      (openSimplex_nonempty_triangle (psHalfTriangleNeg T 0)) fun x hx ↦ by
        have hxc := (psHalfTriangleNeg T 0).openSimplex_subset_closedSimplex hx
        have e1 := hPneg_cl x hxc
        have e2 : psSplineOnTriangle T r (r + 1) 1 1 0 0
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inr hxc⟩ =
            SimplexSpline.polyEval2 P x := by
          simpa using
            (congrFun hps ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inr hxc⟩).symm
        rw [map_sub, Pi.sub_apply, ← e1, e2, sub_self]
  have hD := signedArea_points_ne_zero T
  have ep0 : T.points 0 = Quadrature.triPoint T ![1, 0, 0] := by
    simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  have ep1 : T.points 1 = Quadrature.triPoint T ![0, 1, 0] := by
    simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  have ep2 : T.points 2 = Quadrature.triPoint T ![0, 0, 1] := by
    simp [Quadrature.triPoint_def, Fin.sum_univ_three]
  have em0 : edgeMidpoint T 0 = Quadrature.triPoint T ![1 / 2, 1 / 2, 0] := by
    rw [edgeMidpoint_def, Quadrature.triPoint_def, Fin.sum_univ_three]
    simp only [Fin.isValue, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hs100 : ∑ s : Fin 3, (![1, 0, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs010 : ∑ s : Fin 3, (![0, 1, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hs001 : ∑ s : Fin 3, (![0, 0, (1 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hsm0 : ∑ s : Fin 3, (![1 / 2, 1 / 2, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
  have hmem : ∀ s, psKnots T r (r + 1) 1 1 0 0 s = T.points 0 ∨
      psKnots T r (r + 1) 1 1 0 0 s = T.points 1 ∨
      psKnots T r (r + 1) 1 1 0 0 s = T.points 2 ∨
      psKnots T r (r + 1) 1 1 0 0 s = edgeMidpoint T 0 := by
    intro s; rw [psKnots_def]; have := s.2
    split_ifs <;> tauto
  have hdvd0 : (SimplexSpline.affineToMvPoly (baryCoord T 0)) ^ r ∣ P := by
    let W0 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | baryCoord T 0 x < baryCoord T 1 x ∧ 0 < baryCoord T 2 x}
    have hW0 : IsOpen W0 :=
      (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
        (SimplexSpline.contDiff_affineMap _).continuous).inter
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous)
    let w0 : Fin 3 → ℝ := ![0, 3 / 4, 1 / 4]
    have hw0 : ∑ s : Fin 3, w0 s = 1 := by norm_num [w0, Fin.sum_univ_three]
    let x₀ := Quadrature.triPoint T w0
    have hx₀W : x₀ ∈ W0 := by
      change baryCoord T 0 x₀ < baryCoord T 1 x₀ ∧ 0 < baryCoord T 2 x₀
      simp only [x₀, baryCoord_triPoint T hw0]; norm_num [w0]
    have hx₀_zero : baryCoord T 0 x₀ = 0 := by
      simp only [x₀, baryCoord_triPoint T hw0]; norm_num [w0]
    have hother0 : ∀ s₁ s₂,
        psKnots T r (r + 1) 1 1 0 0 s₁ ≠ psKnots T r (r + 1) 1 1 0 0 s₂ →
        ¬ (baryCoord T 0 (psKnots T r (r + 1) 1 1 0 0 s₁) = 0 ∧
          baryCoord T 0 (psKnots T r (r + 1) 1 1 0 0 s₂) = 0) →
        SimplexSpline.signedArea (psKnots T r (r + 1) 1 1 0 0 s₁)
          (psKnots T r (r + 1) 1 1 0 0 s₂) x₀ ≠ 0 := by
      intro s₁ s₂ hne hnot
      have hsa : ∀ u v : EuclideanSpace ℝ (Fin 2),
          (u = T.points 0 ∨ u = T.points 1 ∨ u = T.points 2 ∨ u = edgeMidpoint T 0) →
          (v = T.points 0 ∨ v = T.points 1 ∨ v = T.points 2 ∨ v = edgeMidpoint T 0) →
          u ≠ v → ¬ (baryCoord T 0 u = 0 ∧ baryCoord T 0 v = 0) →
          SimplexSpline.signedArea u v x₀ ≠ 0 := by
        intro u v hu hv huv hnv
        rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv
        all_goals
          first
          | exact absurd (hu.trans hv.symm) huv
          | (exfalso; apply hnv; rw [hu, hv]; simp; done)
          | (have eu := hu.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact em0);
             have ev := hv.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact em0);
             rw [show x₀ = Quadrature.triPoint T w0 from rfl, eu, ev,
               signedArea_triPoint T _ _ _ (by assumption) (by assumption) hw0];
             exact mul_ne_zero (by norm_num [w0]) hD)
      exact hsa _ _ (hmem s₁) (hmem s₂) hne hnot
    have hd := dvd_pow_of_normAreaSpline_across_line T (psKnots T r (r + 1) 1 1 0 0)
      (baryCoord_linear_ne_zero T 0) hW0 hx₀W hx₀_zero hother0
      (ρ := r - 1) (by rw [kc0]; omega)
      (Ppos := P) (Pneg := 0)
      (fun x ⟨h01, h2⟩ hpos ↦ by
        rw [← psRawSpline_def, ← hPneg_eq]
        exact hPneg_raw x ((mem_psHalfTriangleNeg_openSimplex_iff T 0).mpr ⟨hpos, h2, h01⟩))
      (fun x _ hneg ↦ by
        rw [map_zero, Pi.zero_apply]
        exact normAreaSpline_eq_zero_of_range_subset_closedSimplex T T
          (by rintro _ ⟨s, rfl⟩; exact psKnots_mem_closedSimplex T _ _ _ _ _ _ s)
          fun hxT ↦ hneg.not_ge ((mem_closedSimplex_iff_baryCoord_nonneg T).mp hxT 0))
    rwa [show r - 1 + 1 = r by omega, sub_zero] at hd
  have hdvd1 : (SimplexSpline.affineToMvPoly (baryCoord T 1)) ^ (r + 1) ∣ P := by
    let W1 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | baryCoord T 1 x < baryCoord T 0 x ∧ 0 < baryCoord T 2 x}
    have hW1 : IsOpen W1 :=
      (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
        (SimplexSpline.contDiff_affineMap _).continuous).inter
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous)
    let w1 : Fin 3 → ℝ := ![3 / 4, 0, 1 / 4]
    have hw1 : ∑ s : Fin 3, w1 s = 1 := by norm_num [w1, Fin.sum_univ_three]
    let x₁ := Quadrature.triPoint T w1
    have hx₁W : x₁ ∈ W1 := by
      change baryCoord T 1 x₁ < baryCoord T 0 x₁ ∧ 0 < baryCoord T 2 x₁
      simp only [x₁, baryCoord_triPoint T hw1]; norm_num [w1]
    have hx₁_zero : baryCoord T 1 x₁ = 0 := by
      simp only [x₁, baryCoord_triPoint T hw1]; norm_num [w1]
    have hother1 : ∀ s₁ s₂,
        psKnots T r (r + 1) 1 1 0 0 s₁ ≠ psKnots T r (r + 1) 1 1 0 0 s₂ →
        ¬ (baryCoord T 1 (psKnots T r (r + 1) 1 1 0 0 s₁) = 0 ∧
          baryCoord T 1 (psKnots T r (r + 1) 1 1 0 0 s₂) = 0) →
        SimplexSpline.signedArea (psKnots T r (r + 1) 1 1 0 0 s₁)
          (psKnots T r (r + 1) 1 1 0 0 s₂) x₁ ≠ 0 := by
      intro s₁ s₂ hne hnot
      have hsa : ∀ u v : EuclideanSpace ℝ (Fin 2),
          (u = T.points 0 ∨ u = T.points 1 ∨ u = T.points 2 ∨ u = edgeMidpoint T 0) →
          (v = T.points 0 ∨ v = T.points 1 ∨ v = T.points 2 ∨ v = edgeMidpoint T 0) →
          u ≠ v → ¬ (baryCoord T 1 u = 0 ∧ baryCoord T 1 v = 0) →
          SimplexSpline.signedArea u v x₁ ≠ 0 := by
        intro u v hu hv huv hnv
        rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv
        all_goals
          first
          | exact absurd (hu.trans hv.symm) huv
          | (exfalso; apply hnv; rw [hu, hv]; simp; done)
          | (have eu := hu.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact em0);
             have ev := hv.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact em0);
             rw [show x₁ = Quadrature.triPoint T w1 from rfl, eu, ev,
               signedArea_triPoint T _ _ _ (by assumption) (by assumption) hw1];
             exact mul_ne_zero (by norm_num [w1]) hD)
      exact hsa _ _ (hmem s₁) (hmem s₂) hne hnot
    have hd := dvd_pow_of_normAreaSpline_across_line T (psKnots T r (r + 1) 1 1 0 0)
      (baryCoord_linear_ne_zero T 1) hW1 hx₁W hx₁_zero hother1
      (ρ := r) (by rw [kc1]; omega)
      (Ppos := P) (Pneg := 0)
      (fun x ⟨h10, h2⟩ hpos ↦ by
        rw [← psRawSpline_def, ← hPpos_eq]
        exact hPpos_raw x ((mem_psHalfTrianglePos_openSimplex_iff T 0).mpr ⟨hpos, h2, h10⟩))
      (fun x _ hneg ↦ by
        rw [map_zero, Pi.zero_apply]
        exact normAreaSpline_eq_zero_of_range_subset_closedSimplex T T
          (by rintro _ ⟨s, rfl⟩; exact psKnots_mem_closedSimplex T _ _ _ _ _ _ s)
          fun hxT ↦ hneg.not_ge ((mem_closedSimplex_iff_baryCoord_nonneg T).mp hxT 1))
    rwa [sub_zero] at hd
  have hP0 : P = 0 :=
    eq_zero_of_baryCoord_pow_dvd T (a := r) (b := r + 1) (c := 0) (by omega) hPdeg
      hdvd0 hdvd1 (by simp)
  have hs0 : psSplineOnTriangle T r (r + 1) 1 1 0 0 = 0 := by
    rw [← hps, hP0, map_zero]; ext x; simp
  have hint := (setIntegral_psEdgeSplines T hr).2.2.2.2.1
  rw [psSplineFun_def, hs0, map_zero] at hint
  simp only [Pi.zero_apply, MeasureTheory.integral_zero] at hint
  have hpos : (0 : ℝ) < triAreaOf T / ((2 * r + 2).choose 2 : ℝ) :=
    div_pos (triAreaOf_pos T) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  linarith

/-- **Lemma 4.2 (`\label{lem:PS-jump}`, lines 710--721)**: for any integer `r ≥ 1` and
`c₁, c₂, c₃, c₄, c₅, c₆ ∈ ℝ`, the linear combination
$$p = c_1 \mathcal{N}_{\mathrm{PS}}(1, r, r+1, 0, 1, 0) +
  c_2 \mathcal{N}_{\mathrm{PS}}(1, r+1, r, 0, 1, 0) +
  c_3 \mathcal{N}_{\mathrm{PS}}(r+1, 1, r, 0, 0, 1) +
  c_4 \mathcal{N}_{\mathrm{PS}}(r, 1, r+1, 0, 0, 1) +
  c_5 \mathcal{N}_{\mathrm{PS}}(r, r+1, 1, 1, 0, 0) +
  c_6 \mathcal{N}_{\mathrm{PS}}(r+1, r, 1, 1, 0, 0)$$
belongs to $\mathbb{P}_{2r}(T)$ if and only if $c_1 = c_2$, $c_3 = c_4$, and $c_5 = c_6$. -/
theorem ps_linear_comb_mem_polyOnTriangle_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (c₁ • psSplineOnTriangle T 1 r (r + 1) 0 1 0 +
      c₂ • psSplineOnTriangle T 1 (r + 1) r 0 1 0 +
      c₃ • psSplineOnTriangle T (r + 1) 1 r 0 0 1 +
      c₄ • psSplineOnTriangle T r 1 (r + 1) 0 0 1 +
      c₅ • psSplineOnTriangle T r (r + 1) 1 1 0 0 +
      c₆ • psSplineOnTriangle T (r + 1) r 1 1 0 0) ∈ polyOnTriangle T (2 * r) ↔
      c₁ = c₂ ∧ c₃ = c₄ ∧ c₅ = c₆ := by
  let e₁ := psSplineOnTriangle T 1 r (r + 1) 0 1 0
  let e₂ := psSplineOnTriangle T 1 (r + 1) r 0 1 0
  let e₃ := psSplineOnTriangle T (r + 1) 1 r 0 0 1
  let e₄ := psSplineOnTriangle T r 1 (r + 1) 0 0 1
  let e₅ := psSplineOnTriangle T r (r + 1) 1 1 0 0
  let e₆ := psSplineOnTriangle T (r + 1) r 1 1 0 0
  refine ⟨fun hp ↦ ?_, fun ⟨h12, h34, h56⟩ ↦ ?_⟩
  · have h56_of_poly : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ,
        (a₁ • e₁ + a₂ • e₂ + a₃ • e₃ + a₄ • e₄ + a₅ • e₅ + a₆ • e₆) ∈
          polyOnTriangle T (2 * r) → a₅ = a₆ := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ ha
      let P := piecePolyMap T (powellSabinSplit T) (powellSabinSplit_subset_closedSimplex T)
        0 (2 * r)
      let Δ₀₁ : splineSpace T (powellSabinSplit T) 0 (2 * r) →ₗ[ℝ]
          MvPolynomial.restrictTotalDegree (Fin 2) ℝ (2 * r) := P 0 - P 1
      have hΔ_poly : ∀ {s : T.closedSimplex → ℝ} (hs : s ∈ polyOnTriangle T (2 * r)),
          Δ₀₁ ⟨s, polyOnTriangle_le_splineSpace T (powellSabinSplit T) 0 (2 * r) hs⟩ = 0 := by
        intro s hs
        obtain ⟨q, hq, hqs⟩ := (mem_polyOnTriangle_iff T).mp hs
        obtain ⟨Q, hQd, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hq
        let s' : splineSpace T (powellSabinSplit T) 0 (2 * r) :=
          ⟨s, polyOnTriangle_le_splineSpace T (powellSabinSplit T) 0 (2 * r) hs⟩
        have hPτ : ∀ τ : Fin 6, (P τ s').1 = Q := fun τ ↦ sub_eq_zero.mp <|
          SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
            (isOpen_openSimplex_triangle (powellSabinSplit T τ))
            (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun x hx ↦ by
              have hxc := (powellSabinSplit T τ).openSimplex_subset_closedSimplex hx
              have ev1 := piecePolyMap_eval T (powellSabinSplit T)
                (powellSabinSplit_subset_closedSimplex T) s' τ hxc
              have ev2 : s'.1 ⟨x, powellSabinSplit_subset_closedSimplex T τ hxc⟩ =
                  SimplexSpline.polyEval2 Q x := by
                simpa [s'] using
                  (congrFun hqs ⟨x, powellSabinSplit_subset_closedSimplex T τ hxc⟩).symm
              rw [map_sub, Pi.sub_apply, ← ev1, ev2, sub_self]
        ext1; change (P 0 s').1 - (P 1 s').1 = 0; rw [hPτ 0, hPτ 1, sub_self]
      have hps01_in_pos1 : ∀ τ ∈ ({0, 1} : Finset (Fin 6)),
          (powellSabinSplit T τ).closedSimplex ⊆ (psHalfTrianglePos T 1).closedSimplex := by
        intro τ hτ x hx
        have hm := (mem_powellSabinSplit_closedSimplex_iff T τ).mp hx
        rw [psChamber_def] at hm; rw [mem_psHalfTrianglePos_closedSimplex_iff]
        fin_cases τ <;> simp at hτ <;>
          simp only [Fin.isValue, Fin.reduceAdd] at hm ⊢ <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      have hps01_in_neg2 : ∀ τ ∈ ({0, 1} : Finset (Fin 6)),
          (powellSabinSplit T τ).closedSimplex ⊆ (psHalfTriangleNeg T 2).closedSimplex := by
        intro τ hτ x hx
        have hm := (mem_powellSabinSplit_closedSimplex_iff T τ).mp hx
        rw [psChamber_def] at hm; rw [mem_psHalfTriangleNeg_closedSimplex_iff]
        fin_cases τ <;> simp at hτ <;>
          simp only [Fin.isValue, Fin.reduceAdd] at hm ⊢ <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      have hΔ_zero_e1 : ∀ i j k : ℕ, i + j + k + 0 + 1 + 0 = 2 * r + 3 → i + 1 ≤ 2 * r + 1 →
          ∃ hs : psSplineOnTriangle T i j k 0 1 0 ∈ splineSpace T (powellSabinSplit T) 0 (2 * r),
            Δ₀₁ ⟨psSplineOnTriangle T i j k 0 1 0, hs⟩ = 0 := by
        intro i j k hd hm
        obtain ⟨Ppos, _, _, _, _, _, _, hmem, hcl_pos, _, _⟩ :=
          psSplineOnTriangle_twoPiece_and_mem T (ρ := 0) hd 1 ⟨rfl, rfl⟩ (by simpa using hm)
        rw [psSplineSpace_def] at hmem
        refine ⟨hmem, ?_⟩
        let s' : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨_, hmem⟩
        have hPτ : ∀ τ ∈ ({0, 1} : Finset (Fin 6)), (P τ s').1 = Ppos := fun τ hτ ↦
          sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
            (isOpen_openSimplex_triangle (powellSabinSplit T τ))
            (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun x hx ↦ by
              have hxc := (powellSabinSplit T τ).openSimplex_subset_closedSimplex hx
              have ev1 := piecePolyMap_eval T (powellSabinSplit T)
                (powellSabinSplit_subset_closedSimplex T) s' τ hxc
              dsimp only [s'] at ev1
              have ev2 := hcl_pos x (hps01_in_pos1 τ hτ hxc)
              rw [map_sub, Pi.sub_apply, ← ev1, ev2, sub_self]
        ext1; change (P 0 s').1 - (P 1 s').1 = 0
        rw [hPτ 0 (by simp), hPτ 1 (by simp), sub_self]
      have hΔ_zero_e2 : ∀ i j k : ℕ, i + j + k + 0 + 0 + 1 = 2 * r + 3 → j + 1 ≤ 2 * r + 1 →
          ∃ hs : psSplineOnTriangle T i j k 0 0 1 ∈ splineSpace T (powellSabinSplit T) 0 (2 * r),
            Δ₀₁ ⟨psSplineOnTriangle T i j k 0 0 1, hs⟩ = 0 := by
        intro i j k hd hm
        obtain ⟨_, Pneg, _, _, _, _, _, hmem, _, hcl_neg, _⟩ :=
          psSplineOnTriangle_twoPiece_and_mem T (ρ := 0) hd 2 ⟨rfl, rfl⟩ (by simpa using hm)
        rw [psSplineSpace_def] at hmem
        refine ⟨hmem, ?_⟩
        let s' : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨_, hmem⟩
        have hPτ : ∀ τ ∈ ({0, 1} : Finset (Fin 6)), (P τ s').1 = Pneg := fun τ hτ ↦
          sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
            (isOpen_openSimplex_triangle (powellSabinSplit T τ))
            (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun x hx ↦ by
              have hxc := (powellSabinSplit T τ).openSimplex_subset_closedSimplex hx
              have ev1 := piecePolyMap_eval T (powellSabinSplit T)
                (powellSabinSplit_subset_closedSimplex T) s' τ hxc
              dsimp only [s'] at ev1
              have ev2 := hcl_neg x (hps01_in_neg2 τ hτ hxc)
              rw [map_sub, Pi.sub_apply, ← ev1, ev2, sub_self]
        ext1; change (P 0 s').1 - (P 1 s').1 = 0
        rw [hPτ 0 (by simp), hPτ 1 (by simp), sub_self]
      obtain ⟨hs₁, hz₁⟩ := hΔ_zero_e1 1 r (r + 1) (by omega) (by omega)
      obtain ⟨hs₂, hz₂⟩ := hΔ_zero_e1 1 (r + 1) r (by omega) (by omega)
      obtain ⟨hs₃, hz₃⟩ := hΔ_zero_e2 (r + 1) 1 r (by omega) (by omega)
      obtain ⟨hs₄, hz₄⟩ := hΔ_zero_e2 r 1 (r + 1) (by omega) (by omega)
      obtain ⟨Ppos5, Pneg5, hPpos5_d, _, _, _, _, hs₅', hcl5_pos, hcl5_neg, _⟩ :=
        psSplineOnTriangle_twoPiece_and_mem T (i := r) (j := r + 1) (k := 1)
          (ℓ := 1) (m := 0) (n := 0) (ρ := 0) (d := 2 * r) (by omega) 0 ⟨rfl, rfl⟩
          (by simp only [psMedCount_zero]; omega)
      have hs₆' := psSplineOnTriangle_mem_psSplineSpace T (i := r + 1) (j := r) (k := 1)
        (ℓ := 1) (m := 0) (n := 0) (ρ := 0) (d := 2 * r) (by omega) 0 ⟨rfl, rfl⟩
        (by simp only [psMedCount_zero]; omega)
      rw [psSplineSpace_def] at hs₅' hs₆'
      let u₁ : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨e₁, hs₁⟩
      let u₂ : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨e₂, hs₂⟩
      let u₃ : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨e₃, hs₃⟩
      let u₄ : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨e₄, hs₄⟩
      let u₅ : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨e₅, hs₅'⟩
      let u₆ : splineSpace T (powellSabinSplit T) 0 (2 * r) := ⟨e₆, hs₆'⟩
      have hΔ5_ne : Δ₀₁ u₅ ≠ 0 := fun h0 ↦ not_mem_polyOnTriangle_psEdgeSpline T hr <| by
        have hP0_5 : (P 0 u₅).1 = Ppos5 := sub_eq_zero.mp <|
          SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
            (isOpen_openSimplex_triangle (powellSabinSplit T 0))
            (openSimplex_nonempty_triangle (powellSabinSplit T 0)) fun x hx ↦ by
              have hxc := (powellSabinSplit T 0).openSimplex_subset_closedSimplex hx
              have hx_pos : x ∈ (psHalfTrianglePos T 0).closedSimplex := by
                have hm := (mem_powellSabinSplit_closedSimplex_iff T 0).mp hxc
                rw [psChamber_def] at hm; rw [mem_psHalfTrianglePos_closedSimplex_iff]
                simp only [Fin.isValue, zero_add] at hm ⊢
                exact ⟨by linarith, hm.1, hm.2.2⟩
              have ev1 := piecePolyMap_eval T (powellSabinSplit T)
                (powellSabinSplit_subset_closedSimplex T) u₅ 0 hxc
              dsimp only [u₅, e₅] at ev1
              rw [map_sub, Pi.sub_apply, ← ev1, hcl5_pos x hx_pos, sub_self]
        have hP1_5 : (P 1 u₅).1 = Pneg5 := sub_eq_zero.mp <|
          SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
            (isOpen_openSimplex_triangle (powellSabinSplit T 1))
            (openSimplex_nonempty_triangle (powellSabinSplit T 1)) fun x hx ↦ by
              have hxc := (powellSabinSplit T 1).openSimplex_subset_closedSimplex hx
              have hx_neg : x ∈ (psHalfTriangleNeg T 0).closedSimplex := by
                have hm := (mem_powellSabinSplit_closedSimplex_iff T 1).mp hxc
                rw [psChamber_def] at hm; rw [mem_psHalfTriangleNeg_closedSimplex_iff]
                simp only [Fin.isValue, zero_add] at hm ⊢
                exact ⟨by linarith, hm.1, hm.2.2⟩
              have ev1 := piecePolyMap_eval T (powellSabinSplit T)
                (powellSabinSplit_subset_closedSimplex T) u₅ 1 hxc
              dsimp only [u₅, e₅] at ev1
              rw [map_sub, Pi.sub_apply, ← ev1, hcl5_neg x hx_neg, sub_self]
        have heq_pn : Ppos5 = Pneg5 := sub_eq_zero.mp <| by
          have hv := congrArg Subtype.val h0
          change (P 0 u₅).1 - (P 1 u₅).1 = 0 at hv
          rwa [hP0_5, hP1_5] at hv
        refine (mem_polyOnTriangle_iff T).mpr
          ⟨SimplexSpline.polyEval2 Ppos5,
            SimplexSpline.mem_polyFun2_iff.mpr ⟨Ppos5, hPpos5_d, rfl⟩, ?_⟩
        ext ⟨x, hxT⟩
        have hxU : x ∈ (psHalfTrianglePos T 0).closedSimplex ∪
            (psHalfTriangleNeg T 0).closedSimplex :=
          (psHalfTriangle_union_and_disjoint T 0).1.symm ▸ hxT
        rw [restrictTriangle_apply]
        rcases hxU with hp5 | hn5
        · exact (hcl5_pos x hp5).symm
        · rw [heq_pn]; exact (hcl5_neg x hn5).symm
      have hΔ56 : Δ₀₁ u₅ + Δ₀₁ u₆ = 0 := by
        have hbt0 := (psEdgeBernsteinTriples_mem r).2.2
        have he0 := (psSplineOnTriangle_bernstein_edge T hr).2.2
        have hsum_poly : e₅ + e₆ ∈ polyOnTriangle T (2 * r) := by
          have h2 : e₅ + e₆ = (2 : ℝ) • bernsteinOnTriangle T (r + 1) (r + 1) 1 := by
            dsimp only [e₅, e₆]
            rw [← psSplineOnTriangle_bernstein T hbt0, he0, smul_smul,
              show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
          rw [h2]; exact Submodule.smul_mem _ _ (bernsteinOnTriangle_mem_polyOnTriangle T hbt0)
        have hsub_eq : u₅ + u₆ =
            ⟨e₅ + e₆, polyOnTriangle_le_splineSpace T (powellSabinSplit T) 0 (2 * r) hsum_poly⟩ :=
          rfl
        rw [← map_add, hsub_eq, hΔ_poly hsum_poly]
      have hcomb_eq : a₁ • u₁ + a₂ • u₂ + a₃ • u₃ + a₄ • u₄ + a₅ • u₅ + a₆ • u₆ =
          ⟨a₁ • e₁ + a₂ • e₂ + a₃ • e₃ + a₄ • e₄ + a₅ • e₅ + a₆ • e₆,
            polyOnTriangle_le_splineSpace T (powellSabinSplit T) 0 (2 * r) ha⟩ := rfl
      have hΔ_comb := hΔ_poly ha
      rw [← hcomb_eq, map_add, map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        hz₁, hz₂, hz₃, hz₄, smul_zero, smul_zero, smul_zero, smul_zero,
        add_zero, zero_add, zero_add, zero_add,
        eq_neg_of_add_eq_zero_right hΔ56, smul_neg, ← sub_eq_add_neg, ← sub_smul] at hΔ_comb
      exact sub_eq_zero.mp ((smul_eq_zero.mp hΔ_comb).resolve_right hΔ5_ne)
    have h56 := h56_of_poly c₁ c₂ c₃ c₄ c₅ c₆ hp
    have hpoly_perm : ∀ σ : Equiv.Perm (Fin 3),
        ∀ {s : T.closedSimplex → ℝ}, s ∈ polyOnTriangle T (2 * r) →
          permOnTriangle T σ s ∈ polyOnTriangle T (2 * r) := by
      intro σ s hs
      obtain ⟨q, hq, hqs⟩ := (mem_polyOnTriangle_iff T).mp hs
      refine (mem_polyOnTriangle_iff T).mpr ⟨q ∘ (Quadrature.triPermEquiv T σ).toAffineMap,
        comp_affineMap_mem_polyFun2 (Quadrature.triPermEquiv T σ).toAffineMap hq, ?_⟩
      ext ⟨x, hx⟩; rw [restrictTriangle_apply, permOnTriangle_apply, ← hqs, restrictTriangle_apply]
      rfl
    have hperm_lin : ∀ (σ : Equiv.Perm (Fin 3)) (g₁ g₂ g₃ g₄ g₅ g₆ : T.closedSimplex → ℝ),
        permOnTriangle T σ (c₁ • g₁ + c₂ • g₂ + c₃ • g₃ + c₄ • g₄ + c₅ • g₅ + c₆ • g₆) =
          c₁ • permOnTriangle T σ g₁ + c₂ • permOnTriangle T σ g₂ +
          c₃ • permOnTriangle T σ g₃ + c₄ • permOnTriangle T σ g₄ +
          c₅ • permOnTriangle T σ g₅ + c₆ • permOnTriangle T σ g₆ := by
      intro σ _ _ _ _ _ _; ext x; simp [permOnTriangle_apply]
    have hsw02 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
        (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 ∧
        (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
    have hsw12 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 ∧
        (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
        (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
    have hp02 := hpoly_perm (Equiv.swap 0 2) hp
    rw [hperm_lin] at hp02
    have q1 : permOnTriangle T (Equiv.swap 0 2) e₁ = e₆ := by
      simpa [e₁, e₆, hsw02.1, hsw02.2.1, hsw02.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2) ![1, r, r + 1] ![1, 0, 0] (d := 2 * r)
          (by simp; omega) 1 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have q2 : permOnTriangle T (Equiv.swap 0 2) e₂ = e₅ := by
      simpa [e₂, e₅, hsw02.1, hsw02.2.1, hsw02.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2) ![1, r + 1, r] ![1, 0, 0] (d := 2 * r)
          (by simp; omega) 1 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have q3 : permOnTriangle T (Equiv.swap 0 2) e₃ = e₄ := by
      simpa [e₃, e₄, hsw02.1, hsw02.2.1, hsw02.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2) ![r + 1, 1, r] ![0, 1, 0] (d := 2 * r)
          (by simp; omega) 2 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have q4 : permOnTriangle T (Equiv.swap 0 2) e₄ = e₃ := by
      simpa [e₄, e₃, hsw02.1, hsw02.2.1, hsw02.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2) ![r, 1, r + 1] ![0, 1, 0] (d := 2 * r)
          (by simp; omega) 2 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have q5 : permOnTriangle T (Equiv.swap 0 2) e₅ = e₂ := by
      simpa [e₅, e₂, hsw02.1, hsw02.2.1, hsw02.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2) ![r, r + 1, 1] ![0, 0, 1] (d := 2 * r)
          (by simp; omega) 0 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have q6 : permOnTriangle T (Equiv.swap 0 2) e₆ = e₁ := by
      simpa [e₆, e₁, hsw02.1, hsw02.2.1, hsw02.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2) ![r + 1, r, 1] ![0, 0, 1] (d := 2 * r)
          (by simp; omega) 0 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    rw [q1, q2, q3, q4, q5, q6,
      show c₁ • e₆ + c₂ • e₅ + c₃ • e₄ + c₄ • e₃ + c₅ • e₂ + c₆ • e₁ =
        c₆ • e₁ + c₅ • e₂ + c₄ • e₃ + c₃ • e₄ + c₂ • e₅ + c₁ • e₆ by abel] at hp02
    have h21 := h56_of_poly c₆ c₅ c₄ c₃ c₂ c₁ hp02
    have hp12 := hpoly_perm (Equiv.swap 1 2) hp
    rw [hperm_lin] at hp12
    have r1 : permOnTriangle T (Equiv.swap 1 2) e₁ = e₂ := by
      simpa [e₁, e₂, hsw12.1, hsw12.2.1, hsw12.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2) ![1, r, r + 1] ![1, 0, 0] (d := 2 * r)
          (by simp; omega) 1 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have r2 : permOnTriangle T (Equiv.swap 1 2) e₂ = e₁ := by
      simpa [e₂, e₁, hsw12.1, hsw12.2.1, hsw12.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2) ![1, r + 1, r] ![1, 0, 0] (d := 2 * r)
          (by simp; omega) 1 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have r3 : permOnTriangle T (Equiv.swap 1 2) e₃ = e₆ := by
      simpa [e₃, e₆, hsw12.1, hsw12.2.1, hsw12.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2) ![r + 1, 1, r] ![0, 1, 0] (d := 2 * r)
          (by simp; omega) 2 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have r4 : permOnTriangle T (Equiv.swap 1 2) e₄ = e₅ := by
      simpa [e₄, e₅, hsw12.1, hsw12.2.1, hsw12.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2) ![r, 1, r + 1] ![0, 1, 0] (d := 2 * r)
          (by simp; omega) 2 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have r5 : permOnTriangle T (Equiv.swap 1 2) e₅ = e₄ := by
      simpa [e₅, e₄, hsw12.1, hsw12.2.1, hsw12.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2) ![r, r + 1, 1] ![0, 0, 1] (d := 2 * r)
          (by simp; omega) 0 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    have r6 : permOnTriangle T (Equiv.swap 1 2) e₆ = e₃ := by
      simpa [e₆, e₃, hsw12.1, hsw12.2.1, hsw12.2.2] using
        permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2) ![r + 1, r, 1] ![0, 0, 1] (d := 2 * r)
          (by simp; omega) 0 (by intro a ha; fin_cases a <;> simp at ha ⊢) (by simp; omega)
    rw [r1, r2, r3, r4, r5, r6,
      show c₁ • e₂ + c₂ • e₁ + c₃ • e₆ + c₄ • e₅ + c₅ • e₄ + c₆ • e₃ =
        c₂ • e₁ + c₁ • e₂ + c₆ • e₃ + c₅ • e₄ + c₄ • e₅ + c₃ • e₆ by abel] at hp12
    have h43 := h56_of_poly c₂ c₁ c₆ c₅ c₄ c₃ hp12
    exact ⟨h21.symm, h43.symm, h56⟩
  · subst h12; subst h34; subst h56
    obtain ⟨he1, he2, he0⟩ := psSplineOnTriangle_bernstein_edge T hr
    obtain ⟨hbt1, hbt2, hbt0⟩ := psEdgeBernsteinTriples_mem r
    have hsum : c₁ • e₁ + c₁ • e₂ + c₃ • e₃ + c₃ • e₄ + c₅ • e₅ + c₅ • e₆ =
        (2 * c₁) • bernsteinOnTriangle T 1 (r + 1) (r + 1) +
        (2 * c₃) • bernsteinOnTriangle T (r + 1) 1 (r + 1) +
        (2 * c₅) • bernsteinOnTriangle T (r + 1) (r + 1) 1 := by
      rw [← psSplineOnTriangle_bernstein T hbt1, ← psSplineOnTriangle_bernstein T hbt2,
        ← psSplineOnTriangle_bernstein T hbt0, he1, he2, he0]
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (bernsteinOnTriangle_mem_polyOnTriangle T hbt1))
        (Submodule.smul_mem _ _ (bernsteinOnTriangle_mem_polyOnTriangle T hbt2)))
      (Submodule.smul_mem _ _ (bernsteinOnTriangle_mem_polyOnTriangle T hbt0))

end EdgeSplineIndependence

/-! ### 3. Normalized Simplex Spline Basis for $\mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}})$ -/

section PowellSabinBasis

/-- Embedding $(i, j, k) \mapsto (i, j, k, 0, 0, 0)$ of pure-vertex Bernstein triples into
Powell--Sabin 6-tuples. -/
def psEmbedTriple : (ℕ × ℕ × ℕ) ↪ (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ⟨fun p ↦ (p.1, p.2.1, p.2.2, 0, 0, 0),
   fun a b h ↦ by
     simp only [Prod.mk.injEq] at h
     ext <;> [exact h.1; exact h.2.1; exact h.2.2.1]⟩

@[simp]
theorem psEmbedTriple_apply (p : ℕ × ℕ × ℕ) :
    psEmbedTriple p = (p.1, p.2.1, p.2.2, 0, 0, 0) := by rfl

/-- Multiplicity index set $\mathcal{M}_r^{\mathrm{PS}} \subset \mathbb{N}^6$ of the Powell--Sabin
basis splines (`\label{eq:PS-basis}`, lines 726--736): degree-$2r$ Bernstein 6-tuples minus the
three edge-adjacent triples $(1, r+1, r+1, 0, 0, 0)$, $(r+1, 1, r+1, 0, 0, 0)$, and
$(r+1, r+1, 1, 0, 0, 0)$, union the six edge-midpoint simplex splines. -/
def psBasisIndices (r : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (((((bernsteinTriples (2 * r)).erase (1, r + 1, r + 1)).erase
      (r + 1, 1, r + 1)).erase (r + 1, r + 1, 1)).map psEmbedTriple) ∪
    {(1, r, r + 1, 0, 1, 0), (1, r + 1, r, 0, 1, 0),
     (r + 1, 1, r, 0, 0, 1), (r, 1, r + 1, 0, 0, 1),
     (r, r + 1, 1, 1, 0, 0), (r + 1, r, 1, 1, 0, 0)}

theorem psBasisIndices_def (r : ℕ) :
    psBasisIndices r =
      (((((bernsteinTriples (2 * r)).erase (1, r + 1, r + 1)).erase
          (r + 1, 1, r + 1)).erase (r + 1, r + 1, 1)).map psEmbedTriple) ∪
        {(1, r, r + 1, 0, 1, 0), (1, r + 1, r, 0, 1, 0),
         (r + 1, 1, r, 0, 0, 1), (r, 1, r + 1, 0, 0, 1),
         (r, r + 1, 1, 1, 0, 0), (r + 1, r, 1, 1, 0, 0)} := by rfl

instance instDecidableEqPsBasisIndices (r : ℕ) : DecidableEq (psBasisIndices r) :=
  Subtype.instDecidableEq

/-- Exact cardinality `|psBasisIndices r| = (2 * r + 2).choose 2 + 3` for `r ≥ 1` (line 740). -/
theorem card_psBasisIndices {r : ℕ} (hr : 1 ≤ r) :
    (psBasisIndices r).card = (2 * r + 2).choose 2 + 3 := by
  rw [psBasisIndices_def]
  set E := ({(1, r, r + 1, 0, 1, 0), (1, r + 1, r, 0, 1, 0),
    (r + 1, 1, r, 0, 0, 1), (r, 1, r + 1, 0, 0, 1),
    (r, r + 1, 1, 1, 0, 0), (r + 1, r, 1, 1, 0, 0)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
  have hdisj : Disjoint
      (((((bernsteinTriples (2 * r)).erase (1, r + 1, r + 1)).erase
          (r + 1, 1, r + 1)).erase (r + 1, r + 1, 1)).map psEmbedTriple) E := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hq1
    simp [E] at hq2
  obtain ⟨hbt1, hbt2_raw, hbt0_raw⟩ := psEdgeBernsteinTriples_mem r
  have hbt2 : (r + 1, 1, r + 1) ∈ (bernsteinTriples (2 * r)).erase (1, r + 1, r + 1) :=
    Finset.mem_erase.mpr ⟨by simp; omega, hbt2_raw⟩
  have hbt0 : (r + 1, r + 1, 1) ∈
      ((bernsteinTriples (2 * r)).erase (1, r + 1, r + 1)).erase (r + 1, 1, r + 1) :=
    Finset.mem_erase.mpr ⟨by simp; omega, Finset.mem_erase.mpr ⟨by simp; omega, hbt0_raw⟩⟩
  have he1 := Finset.card_erase_add_one hbt1
  have he2 := Finset.card_erase_add_one hbt2
  have he0 := Finset.card_erase_add_one hbt0
  rw [card_bernsteinTriples] at he1
  have hcard6 : E.card = 6 := by
    dsimp [E]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hge3 : 3 ≤ (2 * r + 2).choose 2 := by
    have hmono := Nat.choose_le_choose 2 (by omega : 4 ≤ 2 * r + 2)
    have hc4 : (4 : ℕ).choose 2 = 6 := by decide
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard6]
  omega

/-- Basis spline family indexed by `psBasisIndices r` on `T.closedSimplex`. -/
noncomputable def psBasisOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (q : psBasisIndices r) : T.closedSimplex → ℝ :=
  psSplineOnTriangle T q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2

theorem psBasisOnTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (q : psBasisIndices r) :
    psBasisOnTriangle T q =
      psSplineOnTriangle T q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2 := by
  rfl

/-- Every element of `psBasisOnTriangle T` belongs to `psSplineSpace T (2 * r - 1) (2 * r)` for
`r ≥ 1`. -/
theorem psBasisOnTriangle_mem_psSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) (q : psBasisIndices r) :
    psBasisOnTriangle T q ∈ psSplineSpace T (2 * r - 1) (2 * r) := by
  rcases q with ⟨⟨i, j, k, ℓ, m, n⟩, hq⟩
  rw [psBasisIndices_def, Finset.mem_union] at hq
  rw [psBasisOnTriangle_def]; dsimp only
  rcases hq with hq0 | hq1
  · obtain ⟨⟨a, b, c⟩, habc, heq⟩ := Finset.mem_map.mp hq0
    simp only [psEmbedTriple_apply, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hbt := Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase habc))
    rw [psSplineOnTriangle_bernstein T hbt, psSplineSpace_def]
    exact polyOnTriangle_le_splineSpace T (powellSabinSplit T) (2 * r - 1) (2 * r)
      (bernsteinOnTriangle_mem_polyOnTriangle T hbt)
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq1
    rcases hq1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact psSplineOnTriangle_mem_psSplineSpace T (by omega) 1 ⟨rfl, rfl⟩
        (by simp only [psMedCount_one]; omega)
    · exact psSplineOnTriangle_mem_psSplineSpace T (by omega) 1 ⟨rfl, rfl⟩
        (by simp only [psMedCount_one]; omega)
    · exact psSplineOnTriangle_mem_psSplineSpace T (by omega) 2 ⟨rfl, rfl⟩
        (by simp only [psMedCount_two]; omega)
    · exact psSplineOnTriangle_mem_psSplineSpace T (by omega) 2 ⟨rfl, rfl⟩
        (by simp only [psMedCount_two]; omega)
    · exact psSplineOnTriangle_mem_psSplineSpace T (by omega) 0 ⟨rfl, rfl⟩
        (by simp only [psMedCount_zero]; omega)
    · exact psSplineOnTriangle_mem_psSplineSpace T (by omega) 0 ⟨rfl, rfl⟩
        (by simp only [psMedCount_zero]; omega)

private def psPureIndices (r : ℕ) : Finset (psBasisIndices r) :=
  Finset.univ.filter fun q ↦ q.1.2.2.2.1 + q.1.2.2.2.2.1 + q.1.2.2.2.2.2 = 0

private def psEdgeIndices (r : ℕ) : Finset (psBasisIndices r) :=
  Finset.univ.filter fun q ↦ q.1.2.2.2.1 + q.1.2.2.2.2.1 + q.1.2.2.2.2.2 ≠ 0

private lemma psPureIndices_erase_sum_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (r : ℕ) (w : psBasisIndices r → ℝ)
    (p₁ p₂ p₀ : bernsteinTriples (2 * r))
    (hp₁ : p₁.1 = (1, r + 1, r + 1)) (hp₂ : p₂.1 = (r + 1, 1, r + 1))
    (hp₀ : p₀.1 = (r + 1, r + 1, 1))
    (coeffB : bernsteinTriples (2 * r) → ℝ)
    (hcoeffB : ∀ (p : bernsteinTriples (2 * r)) (n1 : p.1 ≠ (1, r + 1, r + 1))
        (n2 : p.1 ≠ (r + 1, 1, r + 1)) (n0 : p.1 ≠ (r + 1, r + 1, 1)),
      coeffB p = w ⟨psEmbedTriple p.1, by
        rw [psBasisIndices_def, Finset.mem_union]
        exact Or.inl (Finset.mem_map.mpr ⟨p.1, Finset.mem_erase.mpr ⟨n0,
          Finset.mem_erase.mpr ⟨n2, Finset.mem_erase.mpr ⟨n1, p.2⟩⟩⟩, rfl⟩)⟩) :
    ∑ p ∈ ((Finset.univ.erase p₁).erase p₂).erase p₀,
      coeffB p • bernsteinOnTriangle T p.1.1 p.1.2.1 p.1.2.2 =
    ∑ q ∈ psPureIndices r, w q • psBasisOnTriangle T q := by
  refine Finset.sum_bij
    (fun p hp ↦ ⟨psEmbedTriple p.1, by
      have n0 : p.1 ≠ (r + 1, r + 1, 1) := fun h ↦
        (Finset.mem_erase.mp hp).1 (Subtype.ext (h.trans hp₀.symm))
      have n2 : p.1 ≠ (r + 1, 1, r + 1) := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1 (Subtype.ext (h.trans hp₂.symm))
      have n1 : p.1 ≠ (1, r + 1, r + 1) := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).1
          (Subtype.ext (h.trans hp₁.symm))
      rw [psBasisIndices_def, Finset.mem_union]
      exact Or.inl (Finset.mem_map.mpr ⟨p.1, Finset.mem_erase.mpr ⟨n0,
        Finset.mem_erase.mpr ⟨n2, Finset.mem_erase.mpr ⟨n1, p.2⟩⟩⟩, rfl⟩)⟩)
    (fun p _ ↦ by simp [psPureIndices])
    (fun a _ b _ h ↦ Subtype.ext (psEmbedTriple.injective (congrArg Subtype.val h)))
    (fun q hq ↦ ?_)
    (fun p hp ↦ ?_)
  · rcases q with ⟨⟨i, j, k, ℓ, m, n⟩, hqm⟩
    have hz : ℓ + m + n = 0 := (Finset.mem_filter.mp hq).2
    clear hq
    rw [psBasisIndices_def, Finset.mem_union] at hqm
    rcases hqm with hm0 | hm1
    · obtain ⟨p', hp', heq⟩ := Finset.mem_map.mp hm0
      clear hz
      have heq' := heq; simp only [psEmbedTriple_apply, Prod.mk.injEq] at heq'
      rcases heq' with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have n0 := (Finset.mem_erase.mp hp').1
      have hp2 := Finset.mem_of_mem_erase hp'
      have n2 := (Finset.mem_erase.mp hp2).1
      have hp1 := Finset.mem_of_mem_erase hp2
      have n1 := (Finset.mem_erase.mp hp1).1
      have hbt := Finset.mem_of_mem_erase hp1
      refine ⟨⟨p', hbt⟩, Finset.mem_erase.mpr ⟨fun h ↦ n0 ((congrArg Subtype.val h).trans hp₀),
        Finset.mem_erase.mpr ⟨fun h ↦ n2 ((congrArg Subtype.val h).trans hp₂),
          Finset.mem_erase.mpr ⟨fun h ↦ n1 ((congrArg Subtype.val h).trans hp₁),
            Finset.mem_univ _⟩⟩⟩, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ <;>
        (rw [h1, h2, h3] at hz; exact absurd hz (by decide))
  · have n0 : p.1 ≠ (r + 1, r + 1, 1) := fun h ↦
      (Finset.mem_erase.mp hp).1 (Subtype.ext (h.trans hp₀.symm))
    have n2 : p.1 ≠ (r + 1, 1, r + 1) := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1 (Subtype.ext (h.trans hp₂.symm))
    have n1 : p.1 ≠ (1, r + 1, r + 1) := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).1
        (Subtype.ext (h.trans hp₁.symm))
    simp only [hcoeffB p n1 n2 n0, psBasisOnTriangle_def, psEmbedTriple_apply,
      psSplineOnTriangle_bernstein T p.2]

/-- **Linear independence of the Powell--Sabin simplex spline basis**
(proof of Proposition 4.3, lines 739--742). -/
theorem linearIndependent_psBasisOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent ℝ (psBasisOnTriangle T (r := r)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  obtain ⟨hbt1, hbt2, hbt0⟩ := psEdgeBernsteinTriples_mem r
  let q₁ : psBasisIndices r := ⟨(1, r, r + 1, 0, 1, 0), by rw [psBasisIndices_def]; simp⟩
  let q₂ : psBasisIndices r := ⟨(1, r + 1, r, 0, 1, 0), by rw [psBasisIndices_def]; simp⟩
  let q₃ : psBasisIndices r := ⟨(r + 1, 1, r, 0, 0, 1), by rw [psBasisIndices_def]; simp⟩
  let q₄ : psBasisIndices r := ⟨(r, 1, r + 1, 0, 0, 1), by rw [psBasisIndices_def]; simp⟩
  let q₅ : psBasisIndices r := ⟨(r, r + 1, 1, 1, 0, 0), by rw [psBasisIndices_def]; simp⟩
  let q₆ : psBasisIndices r := ⟨(r + 1, r, 1, 1, 0, 0), by rw [psBasisIndices_def]; simp⟩
  have hdisj : Disjoint (psPureIndices r) (psEdgeIndices r) :=
    Finset.disjoint_filter.mpr fun _ _ a b ↦ b a
  have huniv : psPureIndices r ∪ psEdgeIndices r = Finset.univ := by
    ext q
    simp only [psPureIndices, psEdgeIndices, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hS₁_eq : psEdgeIndices r = {q₁, q₂, q₃, q₄, q₅, q₆} := by
    ext ⟨⟨i, j, k, ℓ, m, n⟩, hq⟩
    simp only [psEdgeIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    dsimp only [q₁, q₂, q₃, q₄, q₅, q₆]
    simp only [Prod.mk.injEq]
    refine ⟨fun hne ↦ ?_, fun h ↦ by
      clear hq
      rcases h with ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ <;> (rw [h1, h2, h3]; decide)⟩
    rw [psBasisIndices_def, Finset.mem_union] at hq
    rcases hq with h0 | h1
    · obtain ⟨p, _, heq⟩ := Finset.mem_map.mp h0
      simp only [psEmbedTriple_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨_, _, _, h1, h2, h3⟩
      exact (hne (by rw [← h1, ← h2, ← h3])).elim
    · simpa [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using h1
  have hnot1 : q₁ ∉ ({q₂, q₃, q₄, q₅, q₆} : Finset (psBasisIndices r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    dsimp [q₁, q₂, q₃, q₄, q₅, q₆]; simp
  have hnot2 : q₂ ∉ ({q₃, q₄, q₅, q₆} : Finset (psBasisIndices r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    dsimp [q₂, q₃, q₄, q₅, q₆]; simp
  have hnot3 : q₃ ∉ ({q₄, q₅, q₆} : Finset (psBasisIndices r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    dsimp [q₃, q₄, q₅, q₆]; simp
  have hnot4 : q₄ ∉ ({q₅, q₆} : Finset (psBasisIndices r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]; dsimp [q₄, q₅, q₆]; simp
  have hnot5 : q₅ ∉ ({q₆} : Finset (psBasisIndices r)) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff]; dsimp [q₅, q₆]; simp
  rw [← huniv, Finset.sum_union hdisj, hS₁_eq,
    Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
    Finset.sum_insert hnot4, Finset.sum_insert hnot5, Finset.sum_singleton] at hw
  have hpoly_lhs : ∑ q ∈ psPureIndices r, w q • psBasisOnTriangle T q ∈
      polyOnTriangle T (2 * r) := by
    refine Submodule.sum_mem _ fun ⟨⟨i, j, k, ℓ, m, n⟩, hqm⟩ hq ↦ Submodule.smul_mem _ _ ?_
    have hz : ℓ + m + n = 0 := (Finset.mem_filter.mp hq).2
    clear hq
    rw [psBasisIndices_def, Finset.mem_union] at hqm
    rcases hqm with hm0 | hm1
    · obtain ⟨p, hp, heq⟩ := Finset.mem_map.mp hm0
      clear hz
      simp only [psEmbedTriple_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hbt := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      rw [psBasisOnTriangle_def, psSplineOnTriangle_bernstein T hbt]
      exact bernsteinOnTriangle_mem_polyOnTriangle T hbt
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ <;>
        (rw [h1, h2, h3] at hz; exact absurd hz (by decide))
  have hneg_eq : (-w q₁) • psSplineOnTriangle T 1 r (r + 1) 0 1 0 +
      (-w q₂) • psSplineOnTriangle T 1 (r + 1) r 0 1 0 +
      (-w q₃) • psSplineOnTriangle T (r + 1) 1 r 0 0 1 +
      (-w q₄) • psSplineOnTriangle T r 1 (r + 1) 0 0 1 +
      (-w q₅) • psSplineOnTriangle T r (r + 1) 1 1 0 0 +
      (-w q₆) • psSplineOnTriangle T (r + 1) r 1 1 0 0 =
      ∑ q ∈ psPureIndices r, w q • psBasisOnTriangle T q := by
    ext x
    have hx := congrFun hw x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, psBasisOnTriangle_def,
      q₁, q₂, q₃, q₄, q₅, q₆, smul_eq_mul] at hx ⊢
    linarith
  obtain ⟨he12, he34, he56⟩ := (ps_linear_comb_mem_polyOnTriangle_iff T hr
    (-w q₁) (-w q₂) (-w q₃) (-w q₄) (-w q₅) (-w q₆)).mp (hneg_eq ▸ hpoly_lhs)
  have hw12 : w q₁ = w q₂ := neg_inj.mp he12
  have hw34 : w q₃ = w q₄ := neg_inj.mp he34
  have hw56 : w q₅ = w q₆ := neg_inj.mp he56
  let p₁ : bernsteinTriples (2 * r) := ⟨(1, r + 1, r + 1), hbt1⟩
  let p₂ : bernsteinTriples (2 * r) := ⟨(r + 1, 1, r + 1), hbt2⟩
  let p₀ : bernsteinTriples (2 * r) := ⟨(r + 1, r + 1, 1), hbt0⟩
  let coeffB : bernsteinTriples (2 * r) → ℝ := fun p ↦
    if hp1 : p.1 = (1, r + 1, r + 1) then 2 * w q₁
    else if hp2 : p.1 = (r + 1, 1, r + 1) then 2 * w q₃
    else if hp0 : p.1 = (r + 1, r + 1, 1) then 2 * w q₅
    else w ⟨psEmbedTriple p.1, by
      rw [psBasisIndices_def, Finset.mem_union]
      exact Or.inl (Finset.mem_map.mpr ⟨p.1, Finset.mem_erase.mpr ⟨hp0,
        Finset.mem_erase.mpr ⟨hp2, Finset.mem_erase.mpr ⟨hp1, p.2⟩⟩⟩, rfl⟩)⟩
  have hne_p21 : p₂.1 ≠ (1, r + 1, r + 1) := by simp [p₂, hr0]
  have hne_p01 : p₀.1 ≠ (1, r + 1, r + 1) := by simp [p₀, hr0]
  have hne_p02 : p₀.1 ≠ (r + 1, 1, r + 1) := by simp [p₀, hr0]
  have hB_sum : ∑ p : bernsteinTriples (2 * r),
      coeffB p • bernsteinOnTriangle T p.1.1 p.1.2.1 p.1.2.2 = 0 := by
    have hp2_mem : p₂ ∈ (Finset.univ : Finset (bernsteinTriples (2 * r))).erase p₁ :=
      Finset.mem_erase.mpr ⟨Subtype.ext_iff.not.mpr hne_p21, Finset.mem_univ _⟩
    have hp0_mem : p₀ ∈ ((Finset.univ : Finset (bernsteinTriples (2 * r))).erase p₁).erase p₂ :=
      Finset.mem_erase.mpr ⟨Subtype.ext_iff.not.mpr hne_p02,
        Finset.mem_erase.mpr ⟨Subtype.ext_iff.not.mpr hne_p01, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₁),
      ← Finset.add_sum_erase _ _ hp2_mem,
      ← Finset.add_sum_erase _ _ hp0_mem]
    obtain ⟨be1, be2, be0⟩ := psSplineOnTriangle_bernstein_edge T hr
    have hv1 : coeffB p₁ • bernsteinOnTriangle T p₁.1.1 p₁.1.2.1 p₁.1.2.2 =
        w q₁ • psBasisOnTriangle T q₁ + w q₂ • psBasisOnTriangle T q₂ := by
      have hc : coeffB p₁ = 2 * w q₁ := by simp [coeffB, p₁]
      rw [hc, hw12, psBasisOnTriangle_def, psBasisOnTriangle_def]; dsimp only [p₁, q₁, q₂]
      rw [← psSplineOnTriangle_bernstein T hbt1, be1]
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv2 : coeffB p₂ • bernsteinOnTriangle T p₂.1.1 p₂.1.2.1 p₂.1.2.2 =
        w q₃ • psBasisOnTriangle T q₃ + w q₄ • psBasisOnTriangle T q₄ := by
      have hc : coeffB p₂ = 2 * w q₃ := by simp [coeffB, p₂, hne_p21]
      rw [hc, hw34, psBasisOnTriangle_def, psBasisOnTriangle_def]; dsimp only [p₂, q₃, q₄]
      rw [← psSplineOnTriangle_bernstein T hbt2, be2]
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv0 : coeffB p₀ • bernsteinOnTriangle T p₀.1.1 p₀.1.2.1 p₀.1.2.2 =
        w q₅ • psBasisOnTriangle T q₅ + w q₆ • psBasisOnTriangle T q₆ := by
      have hc : coeffB p₀ = 2 * w q₅ := by simp [coeffB, p₀, hne_p01, hne_p02]
      rw [hc, hw56, psBasisOnTriangle_def, psBasisOnTriangle_def]; dsimp only [p₀, q₅, q₆]
      rw [← psSplineOnTriangle_bernstein T hbt0, be0]
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hv1, hv2, hv0,
      psPureIndices_erase_sum_eq T r w p₁ p₂ p₀ rfl rfl rfl coeffB
        (fun p n1 n2 n0 ↦ by simp only [coeffB, n1, n2, n0, ↓reduceDIte]),
      ← hw]
    abel
  have hB_zero := Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinOnTriangle T (2 * r))
    coeffB hB_sum
  have hw_q1 : w q₁ = 0 := by
    have hc := hB_zero p₁; simp only [coeffB, p₁, ↓reduceDIte] at hc; linarith
  have hw_q3 : w q₃ = 0 := by
    have hc := hB_zero p₂; simp only [coeffB, hne_p21, p₂, ↓reduceDIte] at hc; linarith
  have hw_q5 : w q₅ = 0 := by
    have hc := hB_zero p₀; simp only [coeffB, hne_p01, hne_p02, p₀, ↓reduceDIte] at hc; linarith
  clear hw hpoly_lhs hneg_eq hB_sum he12 he34 he56
  intro q
  by_cases hq0 : q ∈ psPureIndices r
  · rcases q with ⟨⟨i, j, k, ℓ, m, n⟩, hqm⟩
    have hz : ℓ + m + n = 0 := (Finset.mem_filter.mp hq0).2
    clear hq0
    rw [psBasisIndices_def, Finset.mem_union] at hqm
    rcases hqm with hm0 | hm1
    · obtain ⟨p, hp, heq⟩ := Finset.mem_map.mp hm0
      clear hz
      have heq' := heq; simp only [psEmbedTriple_apply, Prod.mk.injEq] at heq'
      rcases heq' with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have n0 := (Finset.mem_erase.mp hp).1
      have hp2 := Finset.mem_of_mem_erase hp
      have n2 := (Finset.mem_erase.mp hp2).1
      have hp1 := Finset.mem_of_mem_erase hp2
      have n1 := (Finset.mem_erase.mp hp1).1
      have hc := hB_zero ⟨p, Finset.mem_of_mem_erase hp1⟩
      simpa [coeffB, n1, n2, n0] using hc
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ |
          ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩ <;>
        (rw [h1, h2, h3] at hz; exact absurd hz (by decide))
  · have hq1_mem : q ∈ psEdgeIndices r :=
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ q)).resolve_left hq0
    rw [hS₁_eq] at hq1_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_mem
    rcases hq1_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw_q1
    · linarith [hw_q1, hw12]
    · exact hw_q3
    · linarith [hw_q3, hw34]
    · exact hw_q5
    · linarith [hw_q5, hw56]

/-- `psBasisOnTriangle T` is injective on `psBasisIndices r` (`r ≥ 1`). -/
theorem psBasisOnTriangle_injective (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (psBasisOnTriangle T (r := r)) :=
  (linearIndependent_psBasisOnTriangle T hr).injective

/-- **Proposition 4.3**: bundled `Module.Basis` of
`psSplineSpace T (2 * r - 1) (2 * r)` (`r ≥ 1`) formed by the normalized Powell--Sabin simplex
splines indexed by `psBasisIndices r`. -/
noncomputable def psSplineBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Module.Basis (psBasisIndices r) ℝ (psSplineSpace T (2 * r - 1) (2 * r)) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (Set.codRestrict (psBasisOnTriangle T (r := r)) (psSplineSpace T (2 * r - 1) (2 * r))
      (psBasisOnTriangle_mem_psSplineSpace T hr))
    ((linearIndependent_psBasisOnTriangle T hr).codRestrict
      (psSplineSpace T (2 * r - 1) (2 * r)) (psBasisOnTriangle_mem_psSplineSpace T hr))
    (by rw [Fintype.card_coe, card_psBasisIndices hr, finrank_psSplineSpace_maxSmooth T hr,
          finrank_polyOnTriangle])

/-- The Powell--Sabin basis splines span `psSplineSpace T (2 * r - 1) (2 * r)` (`r ≥ 1`). -/
theorem span_psBasisOnTriangle_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Submodule.span ℝ (Set.range (psBasisOnTriangle T (r := r))) =
      psSplineSpace T (2 * r - 1) (2 * r) := by
  refine le_antisymm
    (Submodule.span_le.mpr <| by
      rintro _ ⟨q, rfl⟩; exact psBasisOnTriangle_mem_psSplineSpace T hr q)
    fun s hs ↦ ?_
  have hmem := (psSplineBasis T hr).mem_span ⟨s, hs⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  have hval := congrArg Subtype.val hc
  simpa [psSplineBasis, Submodule.coe_sum, Submodule.coe_smul] using hval

/-- Finite set $\mathcal{B}_r^{\mathrm{PS}}$ of normalized Powell--Sabin
simplex splines on `T.closedSimplex`. -/
noncomputable def psBasisSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (r : ℕ) :
    Finset (T.closedSimplex → ℝ) := by
  classical
  exact Finset.univ.image (psBasisOnTriangle T (r := r))

/-- Set-level basis properties of `psBasisSet T r`: exact cardinality
`(2 * r + 2).choose 2 + 3`, linear independence, and span equal to
`psSplineSpace T (2 * r - 1) (2 * r)`. -/
theorem psBasisSet_isBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    (psBasisSet T r).card = (2 * r + 2).choose 2 + 3 ∧
    LinearIndependent ℝ (Subtype.val : ↥(psBasisSet T r : Set (T.closedSimplex → ℝ)) →
      T.closedSimplex → ℝ) ∧
    Submodule.span ℝ (psBasisSet T r : Set (T.closedSimplex → ℝ)) =
      psSplineSpace T (2 * r - 1) (2 * r) := by
  classical
  have hcoe : (psBasisSet T r : Set (T.closedSimplex → ℝ)) =
      Set.range (psBasisOnTriangle T (r := r)) := by
    simp [psBasisSet]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [psBasisSet]
    rw [Finset.card_image_of_injective _ (psBasisOnTriangle_injective T hr),
      Finset.card_univ, Fintype.card_coe, card_psBasisIndices hr]
  · rw [hcoe]
    let e := Equiv.ofInjective _ (psBasisOnTriangle_injective T hr)
    have hcomp : psBasisOnTriangle T (r := r) ∘ e.symm = Subtype.val :=
      funext fun x ↦ congrArg Subtype.val (e.apply_symm_apply x)
    exact hcomp ▸ (linearIndependent_psBasisOnTriangle T hr).comp e.symm e.symm.injective
  · rw [hcoe]
    exact span_psBasisOnTriangle_eq T hr

end PowellSabinBasis

end Papers.arxiv_2412_06678
