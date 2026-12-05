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

public import Papers.arxiv_2412_06678.PowellSabinBasis

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Symmetric Quadrature Exactness and Sharpness on Uniform Powell--Sabin Splits

This module completes Section 4 (`\label{sec:PS-split}`, lines 745--798) of Eddargani, Manni, and
Speleers (`arXiv:2412.06678`) under standard Lean axioms:

1. **Symmetric quadrature exactness on $\mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}})$**:
   - `isExactOn_psSplineFunSet_of_isSymmetric`: every $\mathfrak{S}_3$-symmetric quadrature rule
     exact on $\mathbb{P}_{2r}$ is exact on $\mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}})$ for all
     $r \ge 1$ (Theorem 4.4, lines 745--763).
   - `symOrbitQuadRule_isExactOn_psSplineFunSet`: specialization to orbit-decomposed rules
     $\mathcal{Q}_{[n_0, n_1, n_2], \mathbb{P}_{2r}}$.
2. **Hammer--Stroud quadratic rule and sharpness results**:
   - `hammerStroudQuadratic_isExactOn_psSplineFunSet`: Example 4.5 (`\label{eq:HS-quadratic}`,
     lines 765--771), proving exactness of the 3-node Hammer--Stroud quadratic rule on
     $\mathbb{S}^1_2(\Delta_{\mathrm{PS}})$.
   - `psQuadraticSharpness_properties` and
     `hammerStroudQuadratic_not_isExactOn_psSplineFunSet_zero`: Remark 4.6 (lines 773--784),
     proving smoothness sharpness via $\mathcal{N}_{\mathrm{PS}}(2, 0, 1, 2, 0, 0) \in
     \mathbb{S}^0_2(\Delta_{\mathrm{PS}})$ ($2|T|/9 \ne |T|/6$).
   - `psOddDegreeCounterexample_properties` and
     `hammerStroudCubic_not_isExactOn_psSplineFunSet_odd`: Remark 4.7 (lines 786--798), proving
     failure of the odd-degree counterpart via $\mathcal{N}_{\mathrm{PS}}(4, 0, 1, 1, 0, 0) \in
     \mathbb{S}^2_3(\Delta_{\mathrm{PS}})$ under the 4-node Hammer--Stroud cubic rule
     ($|T|/15 \ne |T|/10$).

## Main declarations

- `Papers.arxiv_2412_06678.isExactOn_psSplineFunSet_of_isSymmetric`,
  `Papers.arxiv_2412_06678.symOrbitQuadRule_isExactOn_psSplineFunSet`.
- `Papers.arxiv_2412_06678.hammerStroudQuadratic_isExactOn_psSplineFunSet`.
- `Papers.arxiv_2412_06678.psQuadraticSharpness_properties`,
  `Papers.arxiv_2412_06678.hammerStroudQuadratic_not_isExactOn_psSplineFunSet_zero`.
- `Papers.arxiv_2412_06678.psOddDegreeCounterexample_properties`,
  `Papers.arxiv_2412_06678.hammerStroudCubic_not_isExactOn_psSplineFunSet_odd`.

## Source correspondence

- `EMS_MCOM_final.tex`, Theorem 4.4 (`\label{thm:PS-quad}`, lines 745--763), Example 4.5
  (`\label{eq:HS-quadratic}`, lines 765--771), Remark 4.6 (lines 773--784), and Remark 4.7 (lines
  786--798).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset MeasureTheory Set

/-! ### 1. Symmetric Quadrature Exactness on $\Delta_{\mathrm{PS}}$ -/

section PowellSabinQuadrature

/-- **Theorem 4.4 (`\label{thm:PS-quad}` — general $\mathfrak{S}_3$-symmetric quadrature rules)**:
for every integer `r ≥ 1`, any $\mathfrak{S}_3$-symmetric quadrature rule `Q` on `T` that is exact
on `SimplexSpline.polyFun2 (2 * r)` remains exact on `psSplineFunSet T (2 * r - 1) (2 * r)`. -/
theorem isExactOn_psSplineFunSet_of_isSymmetric
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {r : ℕ} (hr : 1 ≤ r)
    (Q : Quadrature.TriangleQuadRule T) (hsym : Q.IsSymmetric)
    (hex : Q.IsExactOn (SimplexSpline.polyFun2 (2 * r) : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) :
    Q.IsExactOn (psSplineFunSet T (2 * r - 1) (2 * r)) := by
  rw [psSplineFunSet_def]
  refine isExactOn_splineFunSet_of_basis Q (psBasisOnTriangle T (r := r))
    (fun q ↦ by rw [← psSplineSpace_def]; exact psBasisOnTriangle_mem_psSplineSpace T hr q)
    (by rw [← psSplineSpace_def, span_psBasisOnTriangle_eq T hr])
    fun q ↦ ?_
  have hbern_exact : ∀ {i j k : ℕ}, (i, j, k) ∈ bernsteinTriples (2 * r) →
      Q.eval (psSplineFun T i j k 0 0 0) =
        ∫ x in T.closedSimplex, psSplineFun T i j k 0 0 0 x := fun {i j k} hbt ↦ by
    rw [psSplineFun_def, psSplineOnTriangle_bernstein T hbt, bernsteinOnTriangle_def,
      quad_eval_extendZero_restrict, setIntegral_extendZero_restrict]
    exact hex _ (bernsteinFun_mem_polyFun2 T hbt)
  obtain ⟨hbt1, hbt2, hbt0⟩ := psEdgeBernsteinTriples_mem r
  let I := triAreaOf T / ((2 * r + 2).choose 2 : ℝ)
  have hpair_Q : ∀ (s₁ s₂ b : T.closedSimplex → ℝ) (σ : Equiv.Perm (Fin 3)),
      permOnTriangle T σ s₁ = s₂ →
      b = (1 / 2 : ℝ) • (s₁ + s₂) →
      Q.eval (extendZeroLinear T b) = I →
      Q.eval (extendZeroLinear T s₁) = I ∧ Q.eval (extendZeroLinear T s₂) = I := by
    intro s₁ s₂ b σ hp hhalf hbI
    have hsym_eq : Q.eval (extendZeroLinear T s₂) = Q.eval (extendZeroLinear T s₁) := by
      rw [← hp, extendZeroLinear_permOnTriangle, (Q.isSymmetric_iff).mp hsym σ]
    have hc := congrArg (fun s ↦ Q.eval (extendZeroLinear T s)) hhalf
    simp only [map_smul, map_add, Q.eval_smul, Q.eval_add, hsym_eq, hbI] at hc
    exact ⟨by linarith, by linarith⟩
  obtain ⟨be1, be2, be0⟩ := psSplineOnTriangle_bernstein_edge T hr
  have hsw12 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  have hsw02 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  have hsw01 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
  obtain ⟨q1, q2⟩ := hpair_Q _ _ _ (Equiv.swap 1 2)
    (by
      have h := permOnTriangle_psSplineOnTriangle T (Equiv.swap 1 2) ![1, r, r + 1] ![1, 0, 0]
        (d := 2 * r) (by simp; omega) 1 (by intro a ha; fin_cases a <;> simp at ha ⊢)
        (by simp; omega)
      simpa [hsw12.1, hsw12.2.1, hsw12.2.2] using h)
    be1
    (by rw [← psSplineFun_def, hbern_exact hbt1, psSplineFun_def,
          psSplineOnTriangle_bernstein T hbt1, bernsteinOnTriangle_def,
          setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt1])
  obtain ⟨q3, q4⟩ := hpair_Q _ _ _ (Equiv.swap 0 2)
    (by
      have h := permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 2) ![r + 1, 1, r] ![0, 1, 0]
        (d := 2 * r) (by simp; omega) 2 (by intro a ha; fin_cases a <;> simp at ha ⊢)
        (by simp; omega)
      simpa [hsw02.1, hsw02.2.1, hsw02.2.2] using h)
    be2
    (by rw [← psSplineFun_def, hbern_exact hbt2, psSplineFun_def,
          psSplineOnTriangle_bernstein T hbt2, bernsteinOnTriangle_def,
          setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt2])
  obtain ⟨q5, q6⟩ := hpair_Q _ _ _ (Equiv.swap 0 1)
    (by
      have h := permOnTriangle_psSplineOnTriangle T (Equiv.swap 0 1) ![r, r + 1, 1] ![0, 0, 1]
        (d := 2 * r) (by simp; omega) 0 (by intro a ha; fin_cases a <;> simp at ha ⊢)
        (by simp; omega)
      simpa [hsw01.1, hsw01.2.1, hsw01.2.2] using h)
    be0
    (by rw [← psSplineFun_def, hbern_exact hbt0, psSplineFun_def,
          psSplineOnTriangle_bernstein T hbt0, bernsteinOnTriangle_def,
          setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt0])
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := setIntegral_psEdgeSplines T hr
  rcases q with ⟨⟨i, j, k, ℓ, m, n⟩, hq⟩
  rw [psBasisOnTriangle_def]; dsimp only; rw [← psSplineFun_def]
  rw [psBasisIndices_def, Finset.mem_union] at hq
  rcases hq with hq0 | hq1
  · obtain ⟨⟨a, b, c⟩, habc, heq⟩ := Finset.mem_map.mp hq0
    simp only [psEmbedTriple_apply, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact hbern_exact (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase habc)))
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq1
    rcases hq1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [psSplineFun_def, q1, ← psSplineFun_def, i1]
    · rw [psSplineFun_def, q2, ← psSplineFun_def, i2]
    · rw [psSplineFun_def, q3, ← psSplineFun_def, i3]
    · rw [psSplineFun_def, q4, ← psSplineFun_def, i4]
    · rw [psSplineFun_def, q5, ← psSplineFun_def, i5]
    · rw [psSplineFun_def, q6, ← psSplineFun_def, i6]

/-- **Theorem 4.4 (`\label{thm:PS-quad}` — orbit-decomposed rules $\mathcal{Q}_{[n_0, n_1, n_2],
\mathbb{P}_{2r}}$)**: for every integer `r ≥ 1`, any symmetric orbit quadrature rule `S` of type
`[n₀, n₁, n₂]` exact on `SimplexSpline.polyFun2 (2 * r)` is exact on
`psSplineFunSet T (2 * r - 1) (2 * r)`. -/
theorem symOrbitQuadRule_isExactOn_psSplineFunSet
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {r n₀ n₁ n₂ : ℕ} (hr : 1 ≤ r)
    (S : Quadrature.SymOrbitQuadRule T n₀ n₁ n₂)
    (hex : S.toTriangleQuadRule.IsExactOn
      (SimplexSpline.polyFun2 (2 * r) : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) :
    S.toTriangleQuadRule.IsExactOn (psSplineFunSet T (2 * r - 1) (2 * r)) :=
  isExactOn_psSplineFunSet_of_isSymmetric T hr S.toTriangleQuadRule
    S.toTriangleQuadRule_isSymmetric hex

/-- **Example 4.5 (`\label{eq:HS-quadratic}`, lines 765--771)**: the 3-node Hammer--Stroud
quadratic rule $\mathcal{Q}_{\mathbb{P}_2}^{\mathrm{HS}}$ of type $[0, 1, 0]$ is exact on the $C^1$
quadratic Powell--Sabin spline space $\mathbb{S}^1_2(\Delta_{\mathrm{PS}})$. -/
theorem hammerStroudQuadratic_isExactOn_psSplineFunSet
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (Quadrature.hammerStroudQuadratic T).toTriangleQuadRule.IsExactOn (psSplineFunSet T 1 2) :=
  symOrbitQuadRule_isExactOn_psSplineFunSet T (r := 1) le_rfl
    (Quadrature.hammerStroudQuadratic T) (Quadrature.hammerStroudQuadratic_isExactOn_polyFun2 T)

/-! ### 2. Smoothness Sharpness and Odd-Degree Counterexample (Remarks 4.6 and 4.7) -/

private lemma psHalfPos_bernstein_and_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i d : ℕ} (hi : 1 ≤ i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hd : i + ℓ + 1 = d + 3) :
    (∀ x ∈ (psHalfTrianglePos T 0).openSimplex,
      psRawSpline T i 0 1 ℓ 0 0 x = 2 * bernsteinFun (psHalfTrianglePos T 0) i ℓ 1 x) ∧
    (∀ x ∈ (psHalfTriangleNeg T 0).openSimplex,
      psRawSpline T i 0 1 ℓ 0 0 x = 0) := by
  classical
  have hbt : (i, ℓ, 1) ∈ bernsteinTriples d :=
    mem_bernsteinTriples_iff.mpr ⟨hi, hℓ, le_rfl, hd⟩
  obtain ⟨ci, _, ck, cℓ, _, _, _⟩ := card_filter_psKnots T
    (i := i) (j := 0) (k := 1) (ℓ := ℓ) (m := 0) (n := 0) (by omega)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hd' : d = i + 0 + 1 + ℓ + 0 + 0 - 3 := by omega
    let e := finCongr (congrArg (· + 3) hd')
    have hcongr : psRawSpline T i 0 1 ℓ 0 0 x =
        normAreaSpline T (psKnots T i 0 1 ℓ 0 0 ∘ e) x := by
      rw [psRawSpline_def]
      have hc : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (K : Fin (d₂ + 3) → EuclideanSpace ℝ (Fin 2)),
          normAreaSpline T (K ∘ finCongr (congrArg (· + 3) h)) = normAreaSpline T K := by
        intro d₁ d₂ h K; subst h; rfl
      exact (congrFun (hc hd' _) x).symm
    have hbij : ∀ q, (Finset.univ.filter fun s ↦ (psKnots T i 0 1 ℓ 0 0 ∘ e) s = q).card =
        (Finset.univ.filter fun s ↦ psKnots T i 0 1 ℓ 0 0 s = q).card := fun q ↦
      Finset.card_bij (fun s _ ↦ e s)
        (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun s hs ↦ ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Function.comp_apply, e] using (Finset.mem_filter.mp hs).2⟩, e.apply_symm_apply s⟩)
    rw [hcongr, normAreaSpline_vertexKnots_eq_bernsteinFun T (psHalfTrianglePos T 0) hbt
      (psKnots T i 0 1 ℓ 0 0 ∘ e)
      (by rw [psHalfTrianglePos_points_zero, hbij]; exact ci)
      (by rw [psHalfTrianglePos_points_one, hbij]; exact cℓ)
      (by rw [psHalfTrianglePos_points_two, hbij]; exact ck) hx,
      triAreaOf_psHalfTrianglePos, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (triAreaOf_pos T).ne']
  · rw [psRawSpline_def]
    refine normAreaSpline_eq_zero_of_range_subset_closedSimplex T (psHalfTrianglePos T 0) ?_
      (notMem_closedSimplex_of_mem_openSimplex_of_disjoint
        (psHalfTriangle_union_and_disjoint T 0).2.symm hx)
    rintro _ ⟨s, rfl⟩
    rw [psKnots_def]; have := s.2
    split_ifs with h1 h2 h3 h4
    · simpa using (psHalfTrianglePos T 0).point_mem_closedSimplex 0
    · omega
    · simpa using (psHalfTrianglePos T 0).point_mem_closedSimplex 2
    · simpa using (psHalfTrianglePos T 0).point_mem_closedSimplex 1
    · omega
    · omega

private lemma setIntegral_psHalfPos_of_neg_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hint : IntegrableOn f T.closedSimplex)
    (hneg : ∀ x ∈ (psHalfTriangleNeg T 0).openSimplex, f x = 0) :
    (∫ x in T.closedSimplex, f x) = ∫ x in (psHalfTrianglePos T 0).openSimplex, f x := by
  let Δ₂ : Fin 2 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ![psHalfTrianglePos T 0, psHalfTriangleNeg T 0]
  have hdom₂ : SimplexSpline.triDomain Δ₂ = T.closedSimplex := by
    rw [← (psHalfTriangle_union_and_disjoint T 0).1]
    ext y; simp [SimplexSpline.mem_triDomain_iff, Fin.exists_fin_two, Δ₂]
  have hae := iUnion_openSimplex_ae_eq_closedSimplex T hdom₂
  rw [← MeasureTheory.setIntegral_congr_set hae,
    show (⋃ j, (Δ₂ j).openSimplex) = ⋃ j ∈ (Finset.univ : Finset (Fin 2)), (Δ₂ j).openSimplex
      by simp,
    MeasureTheory.integral_biUnion_finset Finset.univ
      (fun j _ ↦ (Δ₂ j).measurableSet_openSimplex)
      (fun j₁ _ j₂ _ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · exact absurd rfl hne
        · exact (psHalfTriangle_union_and_disjoint T 0).2
        · exact (psHalfTriangle_union_and_disjoint T 0).2.symm
        · exact absurd rfl hne)
      (fun j _ ↦ hint.mono_set <| (Δ₂ j).openSimplex_subset_closedSimplex.trans <|
        hdom₂ ▸ Set.subset_iUnion (fun i ↦ (Δ₂ i).closedSimplex) j),
    Fin.sum_univ_two]
  dsimp only [Δ₂, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [MeasureTheory.setIntegral_congr_fun (psHalfTriangleNeg T 0).measurableSet_openSimplex hneg,
    MeasureTheory.integral_zero, add_zero]

private lemma psSplineFun_101100_pos_neg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hxT : x ∈ T.closedSimplex) :
    (baryCoord T 1 x < baryCoord T 0 x → psSplineFun T 1 0 1 1 0 0 x = 2) ∧
    (baryCoord T 0 x < baryCoord T 1 x → psSplineFun T 1 0 1 1 0 0 x = 0) := by
  obtain ⟨hraw_pos, hraw_neg⟩ := psHalfPos_bernstein_and_zero T (i := 1) (ℓ := 1) (d := 0)
    le_rfl le_rfl rfl
  have hsingle : IsSingleMidpoint 1 0 0 := Or.inl ⟨rfl, rfl⟩
  have hp_pos : ∀ τ ∈ ({0, 4, 5} : Finset (Fin 6)),
      (psPiecePoly T 1 0 1 1 0 0 τ).1 = MvPolynomial.C 2 := fun τ hτ ↦
    sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (powellSabinSplit T τ))
      (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun y hy ↦ by
        have hy_pos : y ∈ (psHalfTrianglePos T 0).openSimplex := by
          have hm := (mem_powellSabinSplit_openSimplex_iff T τ).mp hy
          rw [psChamber_def] at hm; rw [mem_psHalfTrianglePos_openSimplex_iff]
          rcases (by simpa using hτ : τ = 0 ∨ τ = 4 ∨ τ = 5) with rfl | rfl | rfl <;>
            (simp only [Fin.isValue, zero_add] at hm ⊢;
             exact ⟨by linarith, by linarith, by linarith⟩)
        rw [map_sub, Pi.sub_apply, ← psPiecePoly_eval T (by omega) hsingle τ hy,
          hraw_pos y hy_pos, bernsteinFun_apply, SimplexSpline.polyEval2_apply]
        simp
  have hp_neg : ∀ τ ∈ ({1, 2, 3} : Finset (Fin 6)),
      (psPiecePoly T 1 0 1 1 0 0 τ).1 = 0 := fun τ hτ ↦
    sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (powellSabinSplit T τ))
      (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun y hy ↦ by
        have hy_neg : y ∈ (psHalfTriangleNeg T 0).openSimplex := by
          have hm := (mem_powellSabinSplit_openSimplex_iff T τ).mp hy
          rw [psChamber_def] at hm; rw [mem_psHalfTriangleNeg_openSimplex_iff]
          rcases (by simpa using hτ : τ = 1 ∨ τ = 2 ∨ τ = 3) with rfl | rfl | rfl <;>
            (simp only [Fin.isValue, zero_add] at hm ⊢;
             exact ⟨by linarith, by linarith, by linarith⟩)
        rw [map_sub, Pi.sub_apply, map_zero, Pi.zero_apply,
          ← psPiecePoly_eval T (by omega) hsingle τ hy, hraw_neg y hy_neg, sub_self]
  have hp0 := hp_pos 0 (by simp); have hp4 := hp_pos 4 (by simp); have hp5 := hp_pos 5 (by simp)
  have hp1 := hp_neg 1 (by simp); have hp2 := hp_neg 2 (by simp); have hp3 := hp_neg 3 (by simp)
  rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT, psSplineOnTriangle_def]
  dsimp only
  rw [hp0, hp1, hp2, hp3, hp4, hp5]
  have hev2 : SimplexSpline.polyEval2 (MvPolynomial.C 2) x = 2 := by
    rw [SimplexSpline.polyEval2_apply]; simp
  have hev0 : SimplexSpline.polyEval2 0 x = 0 := by rw [map_zero, Pi.zero_apply]
  rw [hev2, hev0]
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have n1 : x ∉ (powellSabinSplit T 1).closedSimplex := fun h ↦ by
      have hm := (mem_powellSabinSplit_closedSimplex_iff T 1).mp h
      rw [psChamber_def] at hm; dsimp only at hm; linarith
    have n2 : x ∉ (powellSabinSplit T 2).closedSimplex := fun h ↦ by
      have hm := (mem_powellSabinSplit_closedSimplex_iff T 2).mp h
      rw [psChamber_def] at hm; dsimp only at hm; linarith
    have n3 : x ∉ (powellSabinSplit T 3).closedSimplex := fun h ↦ by
      have hm := (mem_powellSabinSplit_closedSimplex_iff T 3).mp h
      rw [psChamber_def] at hm; dsimp only at hm; linarith
    simp only [n1, n2, n3, ↓reduceIte]
    split_ifs <;> rfl
  · have n0 : x ∉ (powellSabinSplit T 0).closedSimplex := fun h ↦ by
      have hm := (mem_powellSabinSplit_closedSimplex_iff T 0).mp h
      rw [psChamber_def] at hm; dsimp only at hm; linarith
    have n4 : x ∉ (powellSabinSplit T 4).closedSimplex := fun h ↦ by
      have hm := (mem_powellSabinSplit_closedSimplex_iff T 4).mp h
      rw [psChamber_def] at hm; dsimp only at hm; linarith
    have n5 : x ∉ (powellSabinSplit T 5).closedSimplex := fun h ↦ by
      have hm := (mem_powellSabinSplit_closedSimplex_iff T 5).mp h
      rw [psChamber_def] at hm; dsimp only at hm; linarith
    have hxU := hxT
    rw [← triDomain_powellSabinSplit T, SimplexSpline.mem_triDomain_iff] at hxU
    obtain ⟨τ, hτ⟩ := hxU
    have h123 : x ∈ (powellSabinSplit T 1).closedSimplex ∨
        x ∈ (powellSabinSplit T 2).closedSimplex ∨
        x ∈ (powellSabinSplit T 3).closedSimplex := by
      rcases (by fin_cases τ <;> decide : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 ∨ τ = 4 ∨ τ = 5)
        with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    simp only [n0, ↓reduceIte]
    rcases h123 with h1 | h2 | h3
    · simp [h1]
    · by_cases h1 : x ∈ (powellSabinSplit T 1).closedSimplex <;> simp [h1, h2]
    · by_cases h1 : x ∈ (powellSabinSplit T 1).closedSimplex
      · simp [h1]
      · by_cases h2 : x ∈ (powellSabinSplit T 2).closedSimplex <;> simp [h1, h2, h3]

/-- **Remark 4.6 (lines 773--784) — properties of the $C^0$ quadratic Powell--Sabin spline
$\mathcal{N}_{\mathrm{PS}}(2, 0, 1, 2, 0, 0)$**:
1. Membership in `psSplineFunSet T 0 2`.
2. Global pointwise factorization
   $\mathcal{N}_{\mathrm{PS}}(2, 0, 1, 2, 0, 0)(x) = 2 (\alpha_0(x) - \alpha_1(x)) (2 \alpha_1(x))
   \mathcal{N}_{\mathrm{PS}}(1, 0, 1, 1, 0, 0)(x)$ on $\mathbb{R}^2$ (line 776).
3. Quadrature evaluation $\mathcal{Q}_{\mathbb{P}_2}^{\mathrm{HS}}(\mathcal{N}_{\mathrm{PS}}(2, 0,
   1, 2, 0, 0)) = 2 |T| / 9$ (line 780).
4. Exact integral $\int_T \mathcal{N}_{\mathrm{PS}}(2, 0, 1, 2, 0, 0) = |T| / 6$ (line 782). -/
theorem psQuadraticSharpness_properties (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    psSplineFun T 2 0 1 2 0 0 ∈ psSplineFunSet T 0 2 ∧
    (∀ x, psSplineFun T 2 0 1 2 0 0 x =
      2 * (baryCoord T 0 x - baryCoord T 1 x) * (2 * baryCoord T 1 x) *
        psSplineFun T 1 0 1 1 0 0 x) ∧
    (Quadrature.hammerStroudQuadratic T).eval (psSplineFun T 2 0 1 2 0 0) =
      2 * triAreaOf T / 9 ∧
    (∫ x in T.closedSimplex, psSplineFun T 2 0 1 2 0 0 x) = triAreaOf T / 6 := by
  obtain ⟨Ppos, Pneg, _, _, hPpos_raw, hPneg_raw, _, hmem, hcl_pos, hcl_neg, _⟩ :=
    psSplineOnTriangle_twoPiece_and_mem T (i := 2) (j := 0) (k := 1)
      (ℓ := 2) (m := 0) (n := 0) (ρ := 0) (d := 2) (by omega) 0 ⟨rfl, rfl⟩
      (by simp only [psMedCount_zero]; omega)
  obtain ⟨hraw_b, hraw_z⟩ := psHalfPos_bernstein_and_zero T (i := 2) (ℓ := 2) (d := 2)
    (by omega) (by omega) (by omega)
  have hbt221 : (2, 2, 1) ∈ bernsteinTriples 2 :=
    mem_bernsteinTriples_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨Q, _, hQev⟩ := SimplexSpline.mem_polyFun2_iff.mp
    (Submodule.smul_mem _ (2 : ℝ) (bernsteinFun_mem_polyFun2 (psHalfTrianglePos T 0) hbt221))
  have hPpos_Q : Ppos = Q := sub_eq_zero.mp <|
    SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (psHalfTrianglePos T 0))
      (openSimplex_nonempty_triangle (psHalfTrianglePos T 0)) fun y hy ↦ by
        have hQy := congrFun hQev y
        simp only [Pi.smul_apply, smul_eq_mul] at hQy
        rw [map_sub, Pi.sub_apply, ← hPpos_raw y hy, hraw_b y hy, ← hQy, sub_self]
  have hPneg_0 : Pneg = 0 := sub_eq_zero.mp <|
    SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (psHalfTriangleNeg T 0))
      (openSimplex_nonempty_triangle (psHalfTriangleNeg T 0)) fun y hy ↦ by
        rw [map_sub, Pi.sub_apply, map_zero, Pi.zero_apply, ← hPneg_raw y hy, hraw_z y hy, sub_self]
  have hp_pos_val : ∀ x, SimplexSpline.polyEval2 Ppos x =
      4 * (baryCoord T 0 x - baryCoord T 1 x) * (2 * baryCoord T 1 x) := fun x ↦ by
    have hQx := congrFun hQev x
    simp only [Pi.smul_apply, smul_eq_mul] at hQx
    obtain ⟨b0, b1, _⟩ := baryCoord_psHalfTrianglePos T 0 x
    simp only [Fin.isValue, zero_add] at b0 b1
    rw [hPpos_Q, hQx, bernsteinFun_apply, b0, b1]
    norm_num [Nat.factorial]; ring
  have hfac : ∀ x, psSplineFun T 2 0 1 2 0 0 x =
      2 * (baryCoord T 0 x - baryCoord T 1 x) * (2 * baryCoord T 1 x) *
        psSplineFun T 1 0 1 1 0 0 x := fun x ↦ by
    by_cases hxT : x ∈ T.closedSimplex
    · obtain ⟨hi_pos, hi_neg⟩ := psSplineFun_101100_pos_neg T hxT
      have hb := (mem_closedSimplex_iff_baryCoord_nonneg T).mp hxT
      rcases lt_trichotomy (baryCoord T 0 x) (baryCoord T 1 x) with hlt | heq | hgt
      · have hx_neg : x ∈ (psHalfTriangleNeg T 0).closedSimplex :=
          (mem_psHalfTriangleNeg_closedSimplex_iff T 0).mpr ⟨hb 0, hb 2, hlt.le⟩
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT,
          show (⟨x, hxT⟩ : T.closedSimplex) =
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inr hx_neg⟩ from rfl,
          hcl_neg x hx_neg, hPneg_0, map_zero, Pi.zero_apply, hi_neg hlt, mul_zero]
      · have hx_pos : x ∈ (psHalfTrianglePos T 0).closedSimplex :=
          (mem_psHalfTrianglePos_closedSimplex_iff T 0).mpr ⟨hb 1, hb 2, heq.symm.le⟩
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT,
          show (⟨x, hxT⟩ : T.closedSimplex) =
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hx_pos⟩ from rfl,
          hcl_pos x hx_pos, hp_pos_val x, heq, sub_self]; ring
      · have hx_pos : x ∈ (psHalfTrianglePos T 0).closedSimplex :=
          (mem_psHalfTrianglePos_closedSimplex_iff T 0).mpr ⟨hb 1, hb 2, hgt.le⟩
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT,
          show (⟨x, hxT⟩ : T.closedSimplex) =
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hx_pos⟩ from rfl,
          hcl_pos x hx_pos, hp_pos_val x, hi_pos hgt]; ring
    · rw [psSplineFun_def, extendZeroLinear_apply_of_notMem T _ hxT,
        psSplineFun_def, extendZeroLinear_apply_of_notMem T _ hxT, mul_zero]
  have hfun_mem : psSplineFun T 2 0 1 2 0 0 ∈ psSplineFunSet T 0 2 := by
    rw [psSplineFunSet_def, mem_splineFunSet_iff, psSplineFun_def,
      restrictTriangle_extendZeroLinear, ← psSplineSpace_def]
    exact hmem
  have hHS : (Quadrature.hammerStroudQuadratic T).eval (psSplineFun T 2 0 1 2 0 0) =
      2 * triAreaOf T / 9 := by
    rw [Quadrature.hammerStroudQuadratic_eval, ← triAreaOf_def]
    have hw1 : ∑ j : Fin 3, (![1 / 6, 1 / 6, (2 / 3 : ℝ)] j) = 1 := by
      norm_num [Fin.sum_univ_three]
    have hw2 : ∑ j : Fin 3, (![1 / 6, 2 / 3, (1 / 6 : ℝ)] j) = 1 := by
      norm_num [Fin.sum_univ_three]
    have hw3 : ∑ j : Fin 3, (![2 / 3, 1 / 6, (1 / 6 : ℝ)] j) = 1 := by
      norm_num [Fin.sum_univ_three]
    have ht2 : Quadrature.triPoint T ![1 / 6, 2 / 3, 1 / 6] ∈ T.closedSimplex := by
      rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
      rw [baryCoord_triPoint T hw2]
      rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> norm_num
    have ht3 : Quadrature.triPoint T ![2 / 3, 1 / 6, 1 / 6] ∈ T.closedSimplex := by
      rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
      rw [baryCoord_triPoint T hw3]
      rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> norm_num
    have v1 : psSplineFun T 2 0 1 2 0 0 (Quadrature.triPoint T ![1 / 6, 1 / 6, 2 / 3]) = 0 := by
      rw [hfac, baryCoord_triPoint T hw1, baryCoord_triPoint T hw1]; norm_num
    have v2 : psSplineFun T 2 0 1 2 0 0 (Quadrature.triPoint T ![1 / 6, 2 / 3, 1 / 6]) = 0 := by
      rw [hfac, (psSplineFun_101100_pos_neg T ht2).2
        (by rw [baryCoord_triPoint T hw2, baryCoord_triPoint T hw2]; norm_num), mul_zero]
    have v3 : psSplineFun T 2 0 1 2 0 0 (Quadrature.triPoint T ![2 / 3, 1 / 6, 1 / 6]) = 2 / 3 := by
      rw [hfac, (psSplineFun_101100_pos_neg T ht3).1
        (by rw [baryCoord_triPoint T hw3, baryCoord_triPoint T hw3]; norm_num),
        baryCoord_triPoint T hw3, baryCoord_triPoint T hw3]; norm_num
    rw [v1, v2, v3]; ring
  have hint : (∫ x in T.closedSimplex, psSplineFun T 2 0 1 2 0 0 x) = triAreaOf T / 6 := by
    have hint_on : IntegrableOn (psSplineFun T 2 0 1 2 0 0) T.closedSimplex := by
      rw [psSplineFun_def]; rw [psSplineSpace_def] at hmem
      exact integrableOn_extendZero_of_mem_splineSpace hmem
    rw [setIntegral_psHalfPos_of_neg_zero T hint_on fun x hx ↦ by
      have hxc := (psHalfTriangleNeg T 0).openSimplex_subset_closedSimplex hx
      rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _
        ((psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inr hxc),
        hcl_neg x hxc, hPneg_0, map_zero, Pi.zero_apply]]
    have hcongr : ∀ x ∈ (psHalfTrianglePos T 0).openSimplex,
        psSplineFun T 2 0 1 2 0 0 x = 2 * bernsteinFun (psHalfTrianglePos T 0) 2 2 1 x :=
      fun x hx ↦ by
        have hxc := (psHalfTrianglePos T 0).openSimplex_subset_closedSimplex hx
        have hQx := congrFun hQev x; simp only [Pi.smul_apply, smul_eq_mul] at hQx
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _
          ((psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hxc),
          hcl_pos x hxc, hPpos_Q, hQx]
    rw [MeasureTheory.setIntegral_congr_fun (psHalfTrianglePos T 0).measurableSet_openSimplex
      hcongr, setIntegral_openSimplex_eq_closedSimplex, integral_const_mul,
      setIntegral_bernsteinFun (psHalfTrianglePos T 0) hbt221, triAreaOf_psHalfTrianglePos,
      show Nat.choose (2 + 2) 2 = 6 by decide]
    push_cast; ring
  exact ⟨hfun_mem, hfac, hHS, hint⟩

/-- **Remark 4.6 (smoothness sharpness on $\Delta_{\mathrm{PS}}$, line 783)**: the 3-node
Hammer--Stroud quadratic rule fails to achieve exactness on $\mathbb{S}^0_2(\Delta_{\mathrm{PS}})$.
-/
theorem hammerStroudQuadratic_not_isExactOn_psSplineFunSet_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ (Quadrature.hammerStroudQuadratic T).toTriangleQuadRule.IsExactOn (psSplineFunSet T 0 2) := by
  intro hex
  obtain ⟨hmem, _, hHS, hint⟩ := psQuadraticSharpness_properties T
  have heq := hex _ hmem
  rw [(Quadrature.hammerStroudQuadratic T).toTriangleQuadRule_eval, hHS, hint] at heq
  linarith [triAreaOf_pos T]

/-- **Remark 4.7 (lines 786--798) — properties of the $C^2$ cubic Powell--Sabin spline
$\mathcal{N}_{\mathrm{PS}}(4, 0, 1, 1, 0, 0)$**:
1. Membership in `psSplineFunSet T 2 3`.
2. Global pointwise factorization
   $\mathcal{N}_{\mathrm{PS}}(4, 0, 1, 1, 0, 0)(x) = (\alpha_0(x) - \alpha_1(x))^3
   \mathcal{N}_{\mathrm{PS}}(1, 0, 1, 1, 0, 0)(x)$ on $\mathbb{R}^2$ (line 791).
3. Quadrature evaluation $\mathcal{Q}_{\mathbb{P}_3}^{\mathrm{HS}}(\mathcal{N}_{\mathrm{PS}}(4, 0,
   1, 1, 0, 0)) = |T| / 15$ (line 794).
4. Exact integral $\int_T \mathcal{N}_{\mathrm{PS}}(4, 0, 1, 1, 0, 0) = |T| / 10$ (line 796). -/
theorem psOddDegreeCounterexample_properties
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    psSplineFun T 4 0 1 1 0 0 ∈ psSplineFunSet T 2 3 ∧
    (∀ x, psSplineFun T 4 0 1 1 0 0 x =
      (baryCoord T 0 x - baryCoord T 1 x) ^ 3 * psSplineFun T 1 0 1 1 0 0 x) ∧
    (Quadrature.hammerStroudCubic T).eval (psSplineFun T 4 0 1 1 0 0) = triAreaOf T / 15 ∧
    (∫ x in T.closedSimplex, psSplineFun T 4 0 1 1 0 0 x) = triAreaOf T / 10 := by
  obtain ⟨Ppos, Pneg, _, _, hPpos_raw, hPneg_raw, _, hmem, hcl_pos, hcl_neg, _⟩ :=
    psSplineOnTriangle_twoPiece_and_mem T (i := 4) (j := 0) (k := 1)
      (ℓ := 1) (m := 0) (n := 0) (ρ := 2) (d := 3) (by omega) 0 ⟨rfl, rfl⟩
      (by simp only [psMedCount_zero]; omega)
  obtain ⟨hraw_b, hraw_z⟩ := psHalfPos_bernstein_and_zero T (i := 4) (ℓ := 1) (d := 3)
    (by omega) (by omega) (by omega)
  have hbt411 : (4, 1, 1) ∈ bernsteinTriples 3 :=
    mem_bernsteinTriples_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨Q, _, hQev⟩ := SimplexSpline.mem_polyFun2_iff.mp
    (Submodule.smul_mem _ (2 : ℝ) (bernsteinFun_mem_polyFun2 (psHalfTrianglePos T 0) hbt411))
  have hPpos_Q : Ppos = Q := sub_eq_zero.mp <|
    SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (psHalfTrianglePos T 0))
      (openSimplex_nonempty_triangle (psHalfTrianglePos T 0)) fun y hy ↦ by
        have hQy := congrFun hQev y
        simp only [Pi.smul_apply, smul_eq_mul] at hQy
        rw [map_sub, Pi.sub_apply, ← hPpos_raw y hy, hraw_b y hy, ← hQy, sub_self]
  have hPneg_0 : Pneg = 0 := sub_eq_zero.mp <|
    SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (psHalfTriangleNeg T 0))
      (openSimplex_nonempty_triangle (psHalfTriangleNeg T 0)) fun y hy ↦ by
        rw [map_sub, Pi.sub_apply, map_zero, Pi.zero_apply, ← hPneg_raw y hy, hraw_z y hy, sub_self]
  have hp_pos_val : ∀ x, SimplexSpline.polyEval2 Ppos x =
      2 * (baryCoord T 0 x - baryCoord T 1 x) ^ 3 := fun x ↦ by
    have hQx := congrFun hQev x
    simp only [Pi.smul_apply, smul_eq_mul] at hQx
    obtain ⟨b0, _, _⟩ := baryCoord_psHalfTrianglePos T 0 x
    simp only [Fin.isValue, zero_add] at b0
    rw [hPpos_Q, hQx, bernsteinFun_apply, b0]
    norm_num [Nat.factorial]
  have hfac : ∀ x, psSplineFun T 4 0 1 1 0 0 x =
      (baryCoord T 0 x - baryCoord T 1 x) ^ 3 * psSplineFun T 1 0 1 1 0 0 x := fun x ↦ by
    by_cases hxT : x ∈ T.closedSimplex
    · obtain ⟨hi_pos, hi_neg⟩ := psSplineFun_101100_pos_neg T hxT
      have hb := (mem_closedSimplex_iff_baryCoord_nonneg T).mp hxT
      rcases lt_trichotomy (baryCoord T 0 x) (baryCoord T 1 x) with hlt | heq | hgt
      · have hx_neg : x ∈ (psHalfTriangleNeg T 0).closedSimplex :=
          (mem_psHalfTriangleNeg_closedSimplex_iff T 0).mpr ⟨hb 0, hb 2, hlt.le⟩
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT,
          show (⟨x, hxT⟩ : T.closedSimplex) =
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inr hx_neg⟩ from rfl,
          hcl_neg x hx_neg, hPneg_0, map_zero, Pi.zero_apply, hi_neg hlt, mul_zero]
      · have hx_pos : x ∈ (psHalfTrianglePos T 0).closedSimplex :=
          (mem_psHalfTrianglePos_closedSimplex_iff T 0).mpr ⟨hb 1, hb 2, heq.symm.le⟩
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT,
          show (⟨x, hxT⟩ : T.closedSimplex) =
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hx_pos⟩ from rfl,
          hcl_pos x hx_pos, hp_pos_val x, heq, sub_self]; ring
      · have hx_pos : x ∈ (psHalfTrianglePos T 0).closedSimplex :=
          (mem_psHalfTrianglePos_closedSimplex_iff T 0).mpr ⟨hb 1, hb 2, hgt.le⟩
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT,
          show (⟨x, hxT⟩ : T.closedSimplex) =
            ⟨x, (psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hx_pos⟩ from rfl,
          hcl_pos x hx_pos, hp_pos_val x, hi_pos hgt]; ring
    · rw [psSplineFun_def, extendZeroLinear_apply_of_notMem T _ hxT,
        psSplineFun_def, extendZeroLinear_apply_of_notMem T _ hxT, mul_zero]
  have hfun_mem : psSplineFun T 4 0 1 1 0 0 ∈ psSplineFunSet T 2 3 := by
    rw [psSplineFunSet_def, mem_splineFunSet_iff, psSplineFun_def,
      restrictTriangle_extendZeroLinear, ← psSplineSpace_def]
    exact hmem
  have hHS : (Quadrature.hammerStroudCubic T).eval (psSplineFun T 4 0 1 1 0 0) =
      triAreaOf T / 15 := by
    rw [Quadrature.hammerStroudCubic_eval, ← triAreaOf_def]
    have hw1 : ∑ j : Fin 3, (![1 / 5, 1 / 5, (3 / 5 : ℝ)] j) = 1 := by
      norm_num [Fin.sum_univ_three]
    have hw2 : ∑ j : Fin 3, (![1 / 5, 3 / 5, (1 / 5 : ℝ)] j) = 1 := by
      norm_num [Fin.sum_univ_three]
    have hw3 : ∑ j : Fin 3, (![3 / 5, 1 / 5, (1 / 5 : ℝ)] j) = 1 := by
      norm_num [Fin.sum_univ_three]
    have ht2 : Quadrature.triPoint T ![1 / 5, 3 / 5, 1 / 5] ∈ T.closedSimplex := by
      rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
      rw [baryCoord_triPoint T hw2]
      rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> norm_num
    have ht3 : Quadrature.triPoint T ![3 / 5, 1 / 5, 1 / 5] ∈ T.closedSimplex := by
      rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
      rw [baryCoord_triPoint T hw3]
      rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> norm_num
    have vc : psSplineFun T 4 0 1 1 0 0 (Quadrature.type0Point T) = 0 := by
      rw [hfac, baryCoord_type0Point, baryCoord_type0Point]; norm_num
    have v1 : psSplineFun T 4 0 1 1 0 0 (Quadrature.triPoint T ![1 / 5, 1 / 5, 3 / 5]) = 0 := by
      rw [hfac, baryCoord_triPoint T hw1, baryCoord_triPoint T hw1]; norm_num
    have v2 : psSplineFun T 4 0 1 1 0 0 (Quadrature.triPoint T ![1 / 5, 3 / 5, 1 / 5]) = 0 := by
      rw [hfac, (psSplineFun_101100_pos_neg T ht2).2
        (by rw [baryCoord_triPoint T hw2, baryCoord_triPoint T hw2]; norm_num), mul_zero]
    have v3 : psSplineFun T 4 0 1 1 0 0 (Quadrature.triPoint T ![3 / 5, 1 / 5, 1 / 5]) =
        16 / 125 := by
      rw [hfac, (psSplineFun_101100_pos_neg T ht3).1
        (by rw [baryCoord_triPoint T hw3, baryCoord_triPoint T hw3]; norm_num),
        baryCoord_triPoint T hw3, baryCoord_triPoint T hw3]; norm_num
    rw [vc, v1, v2, v3]; ring
  have hint : (∫ x in T.closedSimplex, psSplineFun T 4 0 1 1 0 0 x) = triAreaOf T / 10 := by
    have hint_on : IntegrableOn (psSplineFun T 4 0 1 1 0 0) T.closedSimplex := by
      rw [psSplineFun_def]; rw [psSplineSpace_def] at hmem
      exact integrableOn_extendZero_of_mem_splineSpace hmem
    rw [setIntegral_psHalfPos_of_neg_zero T hint_on fun x hx ↦ by
      have hxc := (psHalfTriangleNeg T 0).openSimplex_subset_closedSimplex hx
      rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _
        ((psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inr hxc),
        hcl_neg x hxc, hPneg_0, map_zero, Pi.zero_apply]]
    have hcongr : ∀ x ∈ (psHalfTrianglePos T 0).openSimplex,
        psSplineFun T 4 0 1 1 0 0 x = 2 * bernsteinFun (psHalfTrianglePos T 0) 4 1 1 x :=
      fun x hx ↦ by
        have hxc := (psHalfTrianglePos T 0).openSimplex_subset_closedSimplex hx
        have hQx := congrFun hQev x; simp only [Pi.smul_apply, smul_eq_mul] at hQx
        rw [psSplineFun_def, extendZeroLinear_apply_of_mem T _
          ((psHalfTriangle_union_and_disjoint T 0).1 ▸ Or.inl hxc),
          hcl_pos x hxc, hPpos_Q, hQx]
    rw [MeasureTheory.setIntegral_congr_fun (psHalfTrianglePos T 0).measurableSet_openSimplex
      hcongr, setIntegral_openSimplex_eq_closedSimplex, integral_const_mul,
      setIntegral_bernsteinFun (psHalfTrianglePos T 0) hbt411, triAreaOf_psHalfTrianglePos,
      show Nat.choose (3 + 2) 2 = 10 by decide]
    push_cast; ring
  exact ⟨hfun_mem, hfac, hHS, hint⟩

/-- **Remark 4.7 (failure of odd-degree counterpart on $\Delta_{\mathrm{PS}}$, lines 789--798)**:
the 4-node Hammer--Stroud cubic rule fails to achieve exactness on
$\mathbb{S}^\rho_3(\Delta_{\mathrm{PS}})$ for every smoothness order $\rho \le 2$ (including
maximal nontrivial smoothness $\rho = 2$). -/
theorem hammerStroudCubic_not_isExactOn_psSplineFunSet_odd
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ : ℕ} (hρ : ρ ≤ 2) :
    ¬ (Quadrature.hammerStroudCubic T).toTriangleQuadRule.IsExactOn (psSplineFunSet T ρ 3) := by
  intro hex
  obtain ⟨hmem2, _, hHS, hint⟩ := psOddDegreeCounterexample_properties T
  have hmem_ρ : psSplineFun T 4 0 1 1 0 0 ∈ psSplineFunSet T ρ 3 := by
    rw [psSplineFunSet_def, mem_splineFunSet_iff] at hmem2 ⊢
    exact splineSpace_antitone T (powellSabinSplit T) (d := 3) hρ hmem2
  have heq := hex _ hmem_ρ
  rw [(Quadrature.hammerStroudCubic T).toTriangleQuadRule_eval, hHS, hint] at heq
  linarith [triAreaOf_pos T]

end PowellSabinQuadrature

end Papers.arxiv_2412_06678
