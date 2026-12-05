module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, "Kemeny's constant and the
   Lemoine point of a simplex", arXiv:2405.20300, https://arxiv.org/abs/2405.20300. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2405_20300.MarkovLaplacian
public import Papers.arxiv_2405_20300.SimplexCenters

/-!
# Kemeny's Constant, Facet Distances, and the Lemoine Point

This module formalizes the simplex geometry of special points and the main geometric identity for
Kemeny's constant from Karel Devriendt, *Kemeny's constant and the Lemoine point of a simplex*
(`arXiv:2405.20300`), together with the complete three-state geometric calculation and a
specialization to random walks on finite connected non-bipartite graphs, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2405_20300.inner_sub_basisCentroid_eq_laplacianPinv`,
  `Papers.arxiv_2405_20300.facetHeight_eq_inv_sqrt_stationaryDist`,
  `Papers.arxiv_2405_20300.infDist_facetHyperplane_eq_abs_div_sqrt_stationaryDist`,
  `Papers.arxiv_2405_20300.infDist_facetHull_eq_abs_div_sqrt_stationaryDist_of_mem_simplexHull`:
  centered Gram identification
  $\langle b_x - \overline{b}, b_y - \overline{b}\rangle = L^\dagger_{xy}$, explicit opposite-facet
  altitude $h_x = 1/\sqrt{\pi(x)}$, the exact point-to-facet-hyperplane distance
  $|\hat{p}(x)/\sqrt{\pi(x)}|$, and extension to the convex facet hull on `simplexHull b`.
* `Papers.arxiv_2405_20300.norm_sub_sq_eq_neg_half_sum_commuteTime`,
  `Papers.arxiv_2405_20300.dist_sq_eq_neg_half_sum_commuteTime`:
  squared distance as the commute-time quadratic form
  $-\frac{1}{2} \sum_{x, y} c_{xy} (\hat{a}_x - \hat{q}_x)(\hat{a}_y - \hat{q}_y)$.
* `Papers.arxiv_2405_20300.sum_commuteTime_mul_baryCoords_basisCircumcenter`,
  `Papers.arxiv_2405_20300.eq_baryCoords_basisCircumcenter_iff_sum_commuteTime`,
  `Papers.arxiv_2405_20300.baryCoords_basisLemoinePoint_eq_stationaryDist`,
  `Papers.arxiv_2405_20300.sum_infDist_facetHyperplane_sq_eq_one_iff`,
  `Papers.arxiv_2405_20300.existsUnique_min_sum_infDist_facetHull_sq`,
  `Papers.arxiv_2405_20300.basisLemoinePoint_mem_interior_markovSimplex`,
  `Papers.arxiv_2405_20300.basisCircumcenter_mem_simplexHull_iff`:
  circumcenter linear-system characterization $\sum_y c_{xy} \hat{\gamma}(y) = 2 R^2$, Lemoine
  point coordinates $\hat{\ell} = \pi$, unique global minimization of total squared distance to
  both facet hyperplanes and convex facet hulls (with minimum $1$), and simplex containment.
* `Papers.arxiv_2405_20300` geometric Kemeny identities
  (`kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq`,
  `kemenyConstant_eq_markovSimplexBasis`,
  `kemenyConstant_eq_simplex_circumradius_sq_sub_norm_sq`,
  `exists_commuteTime_simplex_and_kemenyConstant_eq`):
  $K = R^2 - \|\gamma - \ell\|_2^2$ for arbitrary commute-time affine bases, the canonical spectral
  realization `markovSimplexBasis`, and Mathlib's `Affine.Simplex`.
* `Papers.arxiv_2405_20300.exampleSimplex`,
  `Papers.arxiv_2405_20300.baryCoords_circumcenter_exampleSimplex`,
  `Papers.arxiv_2405_20300.circumradius_sq_exampleSimplex`,
  `Papers.arxiv_2405_20300.norm_circumcenter_sub_lemoinePoint_sq_exampleSimplex`,
  `Papers.arxiv_2405_20300.exists_point_infDist_facetHull_ne_abs_div_sqrt_stationaryDist`:
  exact rational values $\hat{\gamma} = (1/4, 3/8, 3/8)$, $\hat{\ell} = (4/10, 3/10, 3/10)$,
  $R^2 = 45/32$, $\|\gamma - \ell\|_2^2 = 9/160$, and $K = 27/20$ on the three-state chain,
  together with an exterior witness separating `facetHull` distance from `facetHyperplane`
  distance.
* `Papers.arxiv_2405_20300.simpleGraphWalkMatrix`,
  `Papers.arxiv_2405_20300.stationaryDist_simpleGraphWalkMatrix`,
  `Papers.arxiv_2405_20300.kemenyConstant_simpleGraphWalkMatrix`:
  simple random walks on finite connected non-bipartite undirected simple graphs.

## Source correspondence

* `main.tex` (`arXiv:2405.20300`):
  * Section 1, `\label{th: main theorem-intro}`:
    `kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq`,
    `kemenyConstant_eq_markovSimplexBasis`,
    `kemenyConstant_eq_simplex_circumradius_sq_sub_norm_sq`,
    `exists_commuteTime_simplex_and_kemenyConstant_eq`.
  * Section 1, Example 1.1 (`main.tex:116–123`):
    `exampleSimplex`, `dist_exampleSimplex_sq`, `baryCoords_circumcenter_exampleSimplex`,
    `baryCoords_lemoinePoint_exampleSimplex`, `circumradius_sq_exampleSimplex`,
    `abs_circumradius_exampleSimplex_sub_lt`,
    `norm_circumcenter_sub_lemoinePoint_sq_exampleSimplex`,
    `abs_norm_circumcenter_sub_lemoinePoint_exampleSimplex_sub_lt`,
    `circumcenter_mem_interior_exampleSimplex`, `kemenyConstant_exampleMatrix_geometric`.
  * Section 1, random-walk specialization (`main.tex:124`):
    `simpleGraphWalkMatrix`, `isStochasticMatrix_simpleGraphWalkMatrix`,
    `isLoopFree_simpleGraphWalkMatrix`, `isReversibleChain_simpleGraphWalkMatrix`,
    `stationaryDist_simpleGraphWalkMatrix`, `isIrreducible_simpleGraphWalkMatrix`,
    `isAperiodic_simpleGraphWalkMatrix`, `kemenyConstant_simpleGraphWalkMatrix`.
  * Section 4, `\label{lemma: distance from facets}`:
    `facetHeight_eq_inv_sqrt_stationaryDist`,
    `infDist_facetHyperplane_eq_abs_div_sqrt_stationaryDist`,
    `infDist_facetHull_eq_abs_div_sqrt_stationaryDist_of_mem_simplexHull`,
    `exists_point_infDist_facetHull_ne_abs_div_sqrt_stationaryDist`.
  * Section 4, `\label{lemma: distances as quadratic forms}`:
    `norm_sum_smul_sq_eq_neg_half_sum_commuteTime`,
    `norm_sub_sq_eq_neg_half_sum_commuteTime`, `dist_sq_eq_neg_half_sum_commuteTime`,
    `norm_sub_sq_markovSimplexBasis`, `dist_sq_markovSimplexBasis`,
    `norm_sub_sq_simplex_eq_neg_half_sum_commuteTime`,
    `dist_sq_simplex_eq_neg_half_sum_commuteTime`.
  * Section 4, `\label{proposition: circumcenter and Lemoine point coordinates}` and interior
    remarks (`main.tex:286`):
    `sum_commuteTime_mul_baryCoords_basisCircumcenter`,
    `eq_baryCoords_basisCircumcenter_iff_sum_commuteTime`,
    `baryCoords_basisLemoinePoint_eq_stationaryDist`,
    `sum_infDist_facetHyperplane_sq_ge_one`, `sum_infDist_facetHyperplane_sq_eq_one_iff`,
    `sum_infDist_facetHull_sq_ge_one`, `sum_infDist_facetHull_sq_eq_one_iff`,
    `existsUnique_min_sum_infDist_facetHull_sq`,
    `basisLemoinePoint_mem_interior_markovSimplex`, `basisCircumcenter_mem_simplexHull_iff`.
  * Section 4, `\label{th: main theorem}`:
    `kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq`,
    `kemenyConstant_eq_circumradius_sq_sub_dist_circumcenter_lemoine_sq`,
    `kemenyConstant_eq_markovSimplexBasis`,
    `kemenyConstant_eq_simplex_circumradius_sq_sub_norm_sq`.

## Formalization Notes

* At `\label{lemma: distance from facets}` (`main.tex:241–243`, `arXiv:2405.20300`), the distance
  formula $|\hat{p}(x)/\sqrt{\pi(x)}|$ holds on all of $\mathbb{R}^{|\mathcal{X}|-1}$ for the
  affine hyperplane `facetHyperplane b x` spanned by the vertices opposite $x$, and on the closed
  simplex `simplexHull b` for the convex hull `facetHull b x` (since the altitude foot
  $\sum_w P_{xw} b_w$ of each vertex lies in `facetHull b x`). For points $p$ outside
  `simplexHull b`, the distance to the compact convex hull `facetHull b x` can strictly exceed
  $|\hat{p}(x)/\sqrt{\pi(x)}|$; see `exists_point_infDist_facetHull_ne_abs_div_sqrt_stationaryDist`.
  Because `facetHull b x` is contained in `facetHyperplane b x` and the Lemoine point lies in the
  interior of `simplexHull b`, the global minimization characterization in Section 4 remains valid
  for both `facetHyperplane` and `facetHull`.
-/

@[expose] public section

open Filter ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2405_20300

/-! ### 1. Centered Gram bridge, facet altitudes, and point-to-facet distances -/

section FacetDistances

variable {X : Type*} [Fintype X] [DecidableEq X] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Matrix X X ℝ}

/-- For any commute-time affine basis $b$ of a finite irreducible aperiodic reversible loop-free
Markov chain $P$, the centered vertex inner product $\langle b_x - \overline{b}, b_y -
\overline{b} \rangle$ equals $L^\dagger_{xy}$. -/
theorem inner_sub_basisCentroid_eq_laplacianPinv
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x y : X) :
    ⟪b x - basisCentroid b, b y - basisCentroid b⟫ = laplacianPinv P x y := by
  let v := markovSimplexBasis hP hIrr hAp hRev hLoop
  have hv : ∑ z : X, v z = 0 := sum_markovSimplexBasis hP hIrr hAp hRev hLoop
  have hd : ∀ z w : X, dist (b z) (b w) ^ 2 = ‖v z - v w‖ ^ 2 := fun z w ↦ by
    rw [hb z w, ← dist_eq_norm, dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop z w]
  rw [inner_sub_basisCentroid_eq_of_dist_sq_eq b hv hd x y]
  exact inner_markovSimplexBasis hP hIrr hAp hRev hLoop x y

/-- Inner product of two zero-sum vertex combinations in a commute-time simplex expressed via
`laplacianPinv P`: $\langle \sum_x u_x b_x, \sum_y w_y b_y \rangle = u^T L^\dagger w$. -/
theorem inner_sum_smul_eq_dotProduct_laplacianPinv
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    {u w : X → ℝ} (hu : ∑ x : X, u x = 0) (hw : ∑ y : X, w y = 0) :
    ⟪∑ x : X, u x • b x, ∑ y : X, w y • b y⟫ = u ⬝ᵥ (laplacianPinv P *ᵥ w) := by
  have hu_shift : ∑ x : X, u x • (b x - basisCentroid b) = ∑ x : X, u x • b x := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hu, zero_smul, sub_zero]
  have hw_shift : ∑ y : X, w y • (b y - basisCentroid b) = ∑ y : X, w y • b y := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, zero_smul, sub_zero]
  rw [← hu_shift, ← hw_shift, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_sub_basisCentroid_eq_laplacianPinv hP hIrr hAp hRev hLoop b hb]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Squared Euclidean norm of a zero-sum vertex combination in a commute-time simplex expressed via
`laplacianPinv P`: $\|\sum_x u_x b_x\|_2^2 = u^T L^\dagger u$. -/
theorem norm_sum_smul_sq_eq_dotProduct_laplacianPinv
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    {u : X → ℝ} (hu : ∑ x : X, u x = 0) :
    ‖∑ x : X, u x • b x‖ ^ 2 = u ⬝ᵥ (laplacianPinv P *ᵥ u) := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_sum_smul_eq_dotProduct_laplacianPinv hP hIrr hAp hRev hLoop b hb hu hu

/-- Properties of the Markov altitude foot $q_x = \sum_{w} P_{xw} b(w)$: it belongs to
`facetHull b x`, the difference $b(x) - q_x$ is orthogonal to `(facetHyperplane b x).direction`,
and $\|b(x) - q_x\|_2^2 = \pi(x)^{-1}$. -/
private theorem altitudeFoot_props
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x : X) :
    let q : E := ∑ w : X, P x w • b w
    q ∈ facetHull b x ∧
      b x - q ∈ (facetHyperplane b x).directionᗮ ∧
      ‖b x - q‖ ^ 2 = (stationaryDist P x)⁻¹ := by
  let q : E := ∑ w : X, P x w • b w
  have hpi_pos : 0 < stationaryDist P x := stationaryDist_pos hP hIrr x
  have hq_mem : q ∈ facetHull b x := by
    rw [facetHull_def]
    have hq_erase : q = ∑ w ∈ Finset.univ.erase x, P x w • b w := by
      dsimp [q]
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ P x w • b w) (Finset.mem_univ x),
        hLoop x, zero_smul, zero_add]
    have hsum_erase : ∑ w ∈ Finset.univ.erase x, P x w = 1 := by
      have hrow := hP.row_sum x
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ P x w) (Finset.mem_univ x),
        hLoop x, zero_add] at hrow
      exact hrow
    rw [hq_erase]
    exact (convex_convexHull ℝ (b '' {x}ᶜ)).sum_mem
      (fun w _ ↦ hP.nonneg x w) hsum_erase
      fun w hw ↦ subset_convexHull ℝ _ ⟨w, Finset.ne_of_mem_erase hw, rfl⟩
  let a : X → ℝ := (stationaryDist P x)⁻¹ • (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ))
  have ha_entry : ∀ w : X, a w = (if w = x then (1 : ℝ) else 0) - P x w := fun w ↦ by
    simp only [a, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hwx : w = x
    · subst hwx
      rw [laplacianMatrix_apply_self, inv_mul_cancel₀ hpi_pos.ne']
      simp [hLoop w]
    · rw [(isSymm_laplacianMatrix hP hIrr hRev).apply x w,
        laplacianMatrix_apply_of_ne P (Ne.symm hwx)]
      simp [hwx, hpi_pos.ne']
  have ha_sum : ∑ w : X, a w = 0 := by
    simp_rw [ha_entry, Finset.sum_sub_distrib, Finset.sum_ite_eq', hP.row_sum x]
    simp
  have hdiff_eq : b x - q = ∑ w : X, a w • b w := by
    simp_rw [ha_entry, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq']
    simp [q]
  have horth : b x - q ∈ (facetHyperplane b x).directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [facetHyperplane_def, direction_affineSpan, vectorSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨p₁, ⟨y, hy, rfl⟩, p₂, ⟨z, hz, rfl⟩, rfl⟩ := Set.mem_vsub.mp hu
      have hyx : y ≠ x := hy
      have hzx : z ≠ x := hz
      let d : X → ℝ := Pi.single y 1 - Pi.single z 1
      have hd_sum : ∑ w : X, d w = 0 := by simp [d]
      have hd_vec : b y - b z = ∑ w : X, d w • b w := by
        simp [d, sub_smul, Finset.sum_sub_distrib]
      rw [vsub_eq_sub, real_inner_comm, hdiff_eq, hd_vec,
        inner_sum_smul_eq_dotProduct_laplacianPinv hP hIrr hAp hRev hLoop b hb ha_sum hd_sum]
      have hstep : a ⬝ᵥ (laplacianPinv P *ᵥ d) =
          (stationaryDist P x)⁻¹ *
            ((laplacianMatrix P *ᵥ Pi.single x 1) ⬝ᵥ (laplacianPinv P *ᵥ d)) := by
        change ((stationaryDist P x)⁻¹ • (laplacianMatrix P *ᵥ Pi.single x 1)) ⬝ᵥ
            (laplacianPinv P *ᵥ d) = _
        rw [smul_dotProduct, smul_eq_mul]
      have hinner0 :
          (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)) ⬝ᵥ (laplacianPinv P *ᵥ d) = 0 := by
        calc (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)) ⬝ᵥ (laplacianPinv P *ᵥ d)
            = (Pi.single x (1 : ℝ) ᵥ* laplacianMatrix P) ⬝ᵥ (laplacianPinv P *ᵥ d) := by
                rw [← Matrix.mulVec_transpose, (isSymm_laplacianMatrix hP hIrr hRev).eq]
          _ = Pi.single x (1 : ℝ) ⬝ᵥ (laplacianMatrix P *ᵥ (laplacianPinv P *ᵥ d)) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = Pi.single x (1 : ℝ) ⬝ᵥ d := by
                rw [laplacianMatrix_mulVec_laplacianPinv_of_sum_eq_zero hP hIrr hRev hLoop hd_sum]
          _ = d x := by simp
          _ = 0 := by simp [d, hyx.symm, hzx.symm]
      rw [hstep, hinner0, mul_zero]
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha₁ hb₁ => rw [inner_add_left, ha₁, hb₁, add_zero]
    | smul r _ _ ha₁ => rw [inner_smul_left, ha₁, mul_zero]
  have hnorm_sq : ‖b x - q‖ ^ 2 = (stationaryDist P x)⁻¹ := by
    rw [hdiff_eq, norm_sum_smul_sq_eq_dotProduct_laplacianPinv hP hIrr hAp hRev hLoop b hb ha_sum]
    have hLpinvL :
        (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)) ⬝ᵥ
            (laplacianPinv P *ᵥ (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ))) =
          stationaryDist P x := by
      calc (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)) ⬝ᵥ
              (laplacianPinv P *ᵥ (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)))
          = (Pi.single x (1 : ℝ) ᵥ* laplacianMatrix P) ⬝ᵥ
              (laplacianPinv P *ᵥ (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ))) := by
              rw [← Matrix.mulVec_transpose, (isSymm_laplacianMatrix hP hIrr hRev).eq]
        _ = Pi.single x (1 : ℝ) ⬝ᵥ
              (laplacianMatrix P *ᵥ
                (laplacianPinv P *ᵥ (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = Pi.single x (1 : ℝ) ⬝ᵥ
              ((laplacianMatrix P * laplacianPinv P * laplacianMatrix P) *ᵥ
                Pi.single x (1 : ℝ)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Pi.single x (1 : ℝ) ⬝ᵥ (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)) := by
              rw [(isMoorePenroseInverse_laplacianPinv P).1]
        _ = stationaryDist P x := by simp
    change ((stationaryDist P x)⁻¹ • (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ))) ⬝ᵥ
        (laplacianPinv P *ᵥ
          ((stationaryDist P x)⁻¹ • (laplacianMatrix P *ᵥ Pi.single x (1 : ℝ)))) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hLpinvL]
    field_simp [hpi_pos.ne']
  exact ⟨hq_mem, horth, hnorm_sq⟩

/-- The opposite-facet altitude $h_x$ of a commute-time simplex satisfies
$h_x = (\sqrt{\pi(x)})^{-1}$. -/
theorem facetHeight_eq_inv_sqrt_stationaryDist
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x : X) :
    facetHeight b x = (√(stationaryDist P x))⁻¹ := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let q : E := ∑ w : X, P x w • b w
  obtain ⟨hq_hull, horth, hnorm_sq⟩ := altitudeFoot_props hP hIrr hAp hRev hLoop b hb x
  have hq_mem : q ∈ (facetHyperplane b x : Set E) := facetHull_subset_facetHyperplane b x hq_hull
  have hnorm_eq : ‖b x - q‖ = (√(stationaryDist P x))⁻¹ := by
    have hpi_pos : 0 < stationaryDist P x := stationaryDist_pos hP hIrr x
    have hsq : ‖b x - q‖ ^ 2 = ((√(stationaryDist P x))⁻¹) ^ 2 := by
      rw [hnorm_sq, inv_pow, Real.sq_sqrt hpi_pos.le]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hle : facetHeight b x ≤ ‖b x - q‖ := by
    rw [facetHeight_def, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hq_mem
  have hge : ‖b x - q‖ ≤ facetHeight b x := by
    rw [facetHeight_def]
    refine (Metric.le_infDist (facetHyperplane_nonempty b x)).mpr fun y hy ↦ ?_
    have hdir : q - y ∈ (facetHyperplane b x).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hq_mem hy
    have hinner : ⟪b x - q, q - y⟫ = 0 :=
      (real_inner_comm _ _).trans ((Submodule.mem_orthogonal _ _).mp horth (q - y) hdir)
    have hpyth : ‖b x - y‖ ^ 2 = ‖b x - q‖ ^ 2 + ‖q - y‖ ^ 2 := by
      have hdecomp : b x - y = (b x - q) + (q - y) := by abel
      rw [hdecomp, norm_add_sq_real, hinner, mul_zero, add_zero]
    have hsq_le : ‖b x - q‖ ^ 2 ≤ ‖b x - y‖ ^ 2 := by linarith [sq_nonneg ‖q - y‖]
    rw [dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  exact (le_antisymm hle hge).trans hnorm_eq

/-- Squared facet altitude identity $h_x^2 = \pi(x)^{-1}$ in a commute-time simplex. -/
theorem facetHeight_sq_eq_inv_stationaryDist
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x : X) :
    facetHeight b x ^ 2 = (stationaryDist P x)⁻¹ := by
  rw [facetHeight_eq_inv_sqrt_stationaryDist hP hIrr hAp hRev hLoop b hb x, inv_pow,
    Real.sq_sqrt (stationaryDist_pos hP hIrr x).le]

/-- Point-to-facet-hyperplane distance formula: for every point $p \in E$ and every state
$x \in \mathcal{X}$, the distance from $p$ to the affine hyperplane spanned by the opposite facet
equals $|\hat{p}(x) / \sqrt{\pi(x)}|$. -/
theorem infDist_facetHyperplane_eq_abs_div_sqrt_stationaryDist
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x : X) (p : E) :
    Metric.infDist p (facetHyperplane b x : Set E) =
      |baryCoords b p x / √(stationaryDist P x)| := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsqrt_pos : 0 < √(stationaryDist P x) := Real.sqrt_pos.mpr (stationaryDist_pos hP hIrr x)
  rw [infDist_facetHyperplane_eq_abs_baryCoords_mul_facetHeight b x p,
    facetHeight_eq_inv_sqrt_stationaryDist hP hIrr hAp hRev hLoop b hb x,
    abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv]

/-- Point-to-facet-hull distance formula inside the closed simplex: for every $p \in
\mathrm{simplexHull}\,b$ and every state $x \in \mathcal{X}$, the distance from $p$ to the compact
convex opposite facet hull `facetHull b x` equals $|\hat{p}(x) / \sqrt{\pi(x)}|$. -/
theorem infDist_facetHull_eq_abs_div_sqrt_stationaryDist_of_mem_simplexHull
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x : X) {p : E} (hp : p ∈ simplexHull b) :
    Metric.infDist p (facetHull b x) = |baryCoords b p x / √(stationaryDist P x)| := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let q : E := ∑ w : X, P x w • b w
  obtain ⟨hq_hull, _, hnorm_sq⟩ := altitudeFoot_props hP hIrr hAp hRev hLoop b hb x
  have hnorm_eq : ‖b x - q‖ = (√(stationaryDist P x))⁻¹ := by
    have hsq : ‖b x - q‖ ^ 2 = ((√(stationaryDist P x))⁻¹) ^ 2 := by
      rw [hnorm_sq, inv_pow, Real.sq_sqrt (stationaryDist_pos hP hIrr x).le]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let proj : E := ∑ z : X, baryCoords b p z • (if z = x then q else b z)
  have hproj_mem : proj ∈ facetHull b x := by
    rw [facetHull_def]
    refine (convex_convexHull ℝ (b '' {x}ᶜ)).sum_mem
      (fun z _ ↦ (mem_simplexHull_iff_baryCoords_nonneg b).mp hp z) (sum_baryCoords b p)
      fun z _ ↦ ?_
    by_cases hzx : z = x
    · subst hzx; simpa [facetHull_def] using hq_hull
    · simpa [hzx] using subset_convexHull ℝ (b '' {x}ᶜ) ⟨z, hzx, rfl⟩
  have hdiff : p - proj = baryCoords b p x • (b x - q) := by
    calc p - proj
        = (∑ z : X, baryCoords b p z • b z) -
            ∑ z : X, baryCoords b p z • (if z = x then q else b z) := by
            rw [sum_baryCoords_smul b p]
      _ = ∑ z : X, baryCoords b p z • (b z - if z = x then q else b z) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun z _ ↦ (smul_sub _ _ _).symm
      _ = ∑ z : X, if z = x then baryCoords b p x • (b x - q) else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hzx : z = x <;> simp [hzx]
      _ = baryCoords b p x • (b x - q) := by simp
  have hle : Metric.infDist p (facetHull b x) ≤ |baryCoords b p x / √(stationaryDist P x)| := by
    have hsqrt_pos : 0 < √(stationaryDist P x) := Real.sqrt_pos.mpr (stationaryDist_pos hP hIrr x)
    have hdist : dist p proj = |baryCoords b p x / √(stationaryDist P x)| := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hnorm_eq,
        abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv]
    exact hdist ▸ Metric.infDist_le_dist_of_mem hproj_mem
  have hge : |baryCoords b p x / √(stationaryDist P x)| ≤ Metric.infDist p (facetHull b x) := by
    rw [← infDist_facetHyperplane_eq_abs_div_sqrt_stationaryDist
      hP hIrr hAp hRev hLoop b hb x p]
    exact infDist_facetHyperplane_le_infDist_facetHull b x p
  exact le_antisymm hle hge

end FacetDistances

/-! ### 2. Squared distances as commute-time quadratic forms -/

section DistanceQuadraticForms

variable {X : Type*} [Fintype X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Matrix X X ℝ}

/-- Squared Euclidean norm of any zero-sum combination $\sum_x u_x b_x$ in a commute-time
simplex equals $-\frac{1}{2} \sum_{x, y} c_{xy} u_x u_y$. -/
theorem norm_sum_smul_sq_eq_neg_half_sum_commuteTime
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    {u : X → ℝ} (hu : ∑ x : X, u x = 0) :
    ‖∑ x : X, u x • b x‖ ^ 2 =
      -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X, commuteTime P x y * u x * u y := by
  simpa [hb] using norm_sum_smul_sq_eq_neg_half_sum_dist_sq b hu

/-- Squared norm $\|a - q\|_2^2$ between two points $a, q \in E$ expressed in barycentric
coordinates via the commute-time quadratic form. -/
theorem norm_sub_sq_eq_neg_half_sum_commuteTime
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (a q : E) :
    ‖a - q‖ ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      commuteTime P x y * (baryCoords b a x - baryCoords b q x) *
        (baryCoords b a y - baryCoords b q y) := by
  simpa [hb] using norm_sub_sq_eq_neg_half_sum_dist_sq b a q

/-- Squared Euclidean distance $d(a, q)^2$ expressed in barycentric coordinates via the
commute-time quadratic form. -/
theorem dist_sq_eq_neg_half_sum_commuteTime
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (a q : E) :
    dist a q ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      commuteTime P x y * (baryCoords b a x - baryCoords b q x) *
        (baryCoords b a y - baryCoords b q y) := by
  simpa [hb] using dist_sq_eq_neg_half_sum_dist_sq b a q

/-- Commute-time quadratic form for squared norms on `markovSimplexBasis`. -/
theorem norm_sub_sq_markovSimplexBasis [DecidableEq X]
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (a q : EuclideanSpace ℝ (Fin (Fintype.card X - 1))) :
    let S := markovSimplexBasis hP hIrr hAp hRev hLoop
    ‖a - q‖ ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      commuteTime P x y * (baryCoords S a x - baryCoords S q x) *
        (baryCoords S a y - baryCoords S q y) :=
  norm_sub_sq_eq_neg_half_sum_commuteTime _ (dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop) a q

/-- Commute-time quadratic form for squared distances on `markovSimplexBasis`. -/
theorem dist_sq_markovSimplexBasis [DecidableEq X]
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (a q : EuclideanSpace ℝ (Fin (Fintype.card X - 1))) :
    let S := markovSimplexBasis hP hIrr hAp hRev hLoop
    dist a q ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      commuteTime P x y * (baryCoords S a x - baryCoords S q x) *
        (baryCoords S a y - baryCoords S q y) :=
  dist_sq_eq_neg_half_sum_commuteTime _ (dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop) a q

/-- Commute-time quadratic form for squared norms on any `Affine.Simplex` realizing the commute
times of $P$ along a vertex bijection $e \colon \mathcal{X} \simeq \mathrm{Fin}(d + 1)$. -/
theorem norm_sub_sq_simplex_eq_neg_half_sum_commuteTime
    {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : X ≃ Fin (d + 1))
    (hS : ∀ x y : X, dist (S.points (e x)) (S.points (e y)) ^ 2 = commuteTime P x y)
    (a q : EuclideanSpace ℝ (Fin d)) :
    let b : AffineBasis X ℝ (EuclideanSpace ℝ (Fin d)) := (simplexToAffineBasis S).reindex e.symm
    ‖a - q‖ ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      commuteTime P x y * (baryCoords b a x - baryCoords b q x) *
        (baryCoords b a y - baryCoords b q y) := by
  let b : AffineBasis X ℝ (EuclideanSpace ℝ (Fin d)) := (simplexToAffineBasis S).reindex e.symm
  have hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y := fun x y ↦ by
    change dist (simplexToAffineBasis S (e.symm.symm x))
      (simplexToAffineBasis S (e.symm.symm y)) ^ 2 = _
    simpa [simplexToAffineBasis_apply] using hS x y
  exact norm_sub_sq_eq_neg_half_sum_commuteTime b hb a q

/-- Commute-time quadratic form for squared distances on any `Affine.Simplex` realizing the
commute times of $P$. -/
theorem dist_sq_simplex_eq_neg_half_sum_commuteTime
    {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : X ≃ Fin (d + 1))
    (hS : ∀ x y : X, dist (S.points (e x)) (S.points (e y)) ^ 2 = commuteTime P x y)
    (a q : EuclideanSpace ℝ (Fin d)) :
    let b : AffineBasis X ℝ (EuclideanSpace ℝ (Fin d)) := (simplexToAffineBasis S).reindex e.symm
    dist a q ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      commuteTime P x y * (baryCoords b a x - baryCoords b q x) *
        (baryCoords b a y - baryCoords b q y) := by
  rw [dist_eq_norm]
  exact norm_sub_sq_simplex_eq_neg_half_sum_commuteTime S e hS a q

end DistanceQuadraticForms

/-! ### 3. Circumcenter, Lemoine point, and interiority characterizations -/

section CircumcenterAndLemoinePoint

variable {X : Type*} [Fintype X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Matrix X X ℝ}

/-- Uniqueness of the circumcenter and circumradius pair on `markovSimplexBasis`. -/
theorem existsUnique_circumcenter_circumradius_markovSimplexBasis [DecidableEq X]
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    ∃! pr : EuclideanSpace ℝ (Fin (Fintype.card X - 1)) × ℝ,
      ∀ x : X, dist (markovSimplexBasis hP hIrr hAp hRev hLoop x) pr.1 = pr.2 :=
  existsUnique_circumcenter_circumradius (markovSimplexBasis hP hIrr hAp hRev hLoop)

/-- Circumcenter coordinate equations in terms of commute times: for every state $x$,
$\sum_{y \in \mathcal{X}} c_{xy} \hat{\gamma}(y) = 2 R^2$. -/
theorem sum_commuteTime_mul_baryCoords_basisCircumcenter
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x : X) :
    ∑ y : X, commuteTime P x y * baryCoords b (basisCircumcenter b) y =
      2 * basisCircumradius b ^ 2 := by
  simpa [hb] using sum_dist_sq_mul_baryCoords_basisCircumcenter b x

/-- On a nontrivial commute-time simplex, the linear system
$\sum_y c_{xy} w_y = 2 R^2$ uniquely characterizes the barycentric coordinates of the
circumcenter. -/
theorem eq_baryCoords_basisCircumcenter_iff_sum_commuteTime [Nontrivial X]
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    {w : X → ℝ} :
    (∀ x : X, ∑ y : X, commuteTime P x y * w y = 2 * basisCircumradius b ^ 2) ↔
      w = baryCoords b (basisCircumcenter b) := by
  simpa [hb] using eq_baryCoords_basisCircumcenter_iff_sum_dist_sq b

/-- Under the standing Markov chain assumptions, the linear system
$\sum_y c_{xy} w_y = 2 R^2$ uniquely characterizes the circumcenter's barycentric coordinates. -/
theorem eq_baryCoords_basisCircumcenter_iff_sum_commuteTime_of_assumptions [DecidableEq X]
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    {w : X → ℝ} :
    (∀ x : X, ∑ y : X, commuteTime P x y * w y = 2 * basisCircumradius b ^ 2) ↔
      w = baryCoords b (basisCircumcenter b) := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact eq_baryCoords_basisCircumcenter_iff_sum_commuteTime b hb

/-- Circumcenter coordinate equations specialized to `markovSimplexBasis`. -/
theorem sum_commuteTime_mul_baryCoords_basisCircumcenter_markovSimplexBasis [DecidableEq X]
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x : X) :
    let S := markovSimplexBasis hP hIrr hAp hRev hLoop
    ∑ y : X, commuteTime P x y * baryCoords S (basisCircumcenter S) y =
      2 * basisCircumradius S ^ 2 :=
  sum_commuteTime_mul_baryCoords_basisCircumcenter _
    (dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop) x

section MarkovLemoine

variable [DecidableEq X]

/-- Barycentric coordinates of the Lemoine point of any commute-time simplex coincide with the
stationary distribution: $\hat{\ell} = \pi$. -/
theorem baryCoords_basisLemoinePoint_eq_stationaryDist
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y) :
    baryCoords b (basisLemoinePoint b) = stationaryDist P := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty X := nonempty_of_isReversibleChain hRev
  ext x
  rw [baryCoords_basisLemoinePoint b x]
  simp_rw [facetHeight_sq_eq_inv_stationaryDist hP hIrr hAp hRev hLoop b hb, inv_inv,
    sum_stationaryDist hP hIrr, div_one]

/-- Pointwise barycentric coordinate identity $\hat{\ell}(x) = \pi(x)$ for the Lemoine point. -/
theorem baryCoords_basisLemoinePoint_apply_eq_stationaryDist
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (x : X) :
    baryCoords b (basisLemoinePoint b) x = stationaryDist P x :=
  congrFun (baryCoords_basisLemoinePoint_eq_stationaryDist hP hIrr hAp hRev hLoop b hb) x

/-- Expresses the Lemoine point directly as the stationary convex combination
$\ell = \sum_{x \in \mathcal{X}} \pi(x) b(x)$. -/
theorem basisLemoinePoint_eq_sum_stationaryDist_smul
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y) :
    basisLemoinePoint b = ∑ x : X, stationaryDist P x • b x := by
  rw [← sum_baryCoords_smul b (basisLemoinePoint b)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [baryCoords_basisLemoinePoint_apply_eq_stationaryDist hP hIrr hAp hRev hLoop b hb x]

/-- Total squared distance from any point $p \in E$ to all opposite facet hyperplanes of a
commute-time simplex is at least $1$. -/
theorem sum_infDist_facetHyperplane_sq_ge_one
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (p : E) :
    1 ≤ ∑ x : X, Metric.infDist p (facetHyperplane b x : Set E) ^ 2 := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty X := nonempty_of_isReversibleChain hRev
  have hmin := sum_infDist_facetHyperplane_sq_basisLemoinePoint_le b p
  rw [sum_infDist_facetHyperplane_sq_basisLemoinePoint b] at hmin
  simp_rw [facetHeight_sq_eq_inv_stationaryDist hP hIrr hAp hRev hLoop b hb, inv_inv,
    sum_stationaryDist hP hIrr, inv_one] at hmin
  exact hmin

/-- The total squared distance from the Lemoine point to all opposite facet hyperplanes equals $1$.
-/
theorem sum_infDist_facetHyperplane_sq_basisLemoinePoint_eq_one
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y) :
    ∑ x : X, Metric.infDist (basisLemoinePoint b) (facetHyperplane b x : Set E) ^ 2 = 1 := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty X := nonempty_of_isReversibleChain hRev
  rw [sum_infDist_facetHyperplane_sq_basisLemoinePoint b]
  simp_rw [facetHeight_sq_eq_inv_stationaryDist hP hIrr hAp hRev hLoop b hb, inv_inv,
    sum_stationaryDist hP hIrr, inv_one]

/-- A point $p \in E$ achieves total squared distance $1$ to the opposite facet hyperplanes if and
only if $p = \mathrm{basisLemoinePoint}\,b$. -/
theorem sum_infDist_facetHyperplane_sq_eq_one_iff
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (p : E) :
    (∑ x : X, Metric.infDist p (facetHyperplane b x : Set E) ^ 2 = 1) ↔
      p = basisLemoinePoint b := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · refine eq_basisLemoinePoint_of_forall_sum_infDist_facetHyperplane_sq_le b fun q ↦ ?_
    rw [hp]
    exact sum_infDist_facetHyperplane_sq_ge_one hP hIrr hAp hRev hLoop b hb q
  · subst hp
    exact sum_infDist_facetHyperplane_sq_basisLemoinePoint_eq_one
      hP hIrr hAp hRev hLoop b hb

/-- Total squared distance from any point $p \in E$ to all compact convex opposite facet hulls
`facetHull b x` is at least $1$. -/
theorem sum_infDist_facetHull_sq_ge_one
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (p : E) :
    1 ≤ ∑ x : X, Metric.infDist p (facetHull b x) ^ 2 := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine (sum_infDist_facetHyperplane_sq_ge_one hP hIrr hAp hRev hLoop b hb p).trans ?_
  refine Finset.sum_le_sum fun x _ ↦ ?_
  exact pow_le_pow_left₀ Metric.infDist_nonneg
    (infDist_facetHyperplane_le_infDist_facetHull b x p) 2

/-- The total squared distance from the Lemoine point to all compact convex opposite facet hulls
equals $1$. -/
theorem sum_infDist_facetHull_sq_basisLemoinePoint_eq_one
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y) :
    ∑ x : X, Metric.infDist (basisLemoinePoint b) (facetHull b x) ^ 2 = 1 := by
  have hmem : basisLemoinePoint b ∈ simplexHull b := basisLemoinePoint_mem_simplexHull b
  have hterm : ∀ x : X,
      Metric.infDist (basisLemoinePoint b) (facetHull b x) =
        Metric.infDist (basisLemoinePoint b) (facetHyperplane b x : Set E) := fun x ↦ by
    rw [infDist_facetHull_eq_abs_div_sqrt_stationaryDist_of_mem_simplexHull
        hP hIrr hAp hRev hLoop b hb x hmem,
      infDist_facetHyperplane_eq_abs_div_sqrt_stationaryDist
        hP hIrr hAp hRev hLoop b hb x (basisLemoinePoint b)]
  simp_rw [hterm]
  exact sum_infDist_facetHyperplane_sq_basisLemoinePoint_eq_one hP hIrr hAp hRev hLoop b hb

/-- A point $p \in E$ achieves total squared distance $1$ to the compact convex opposite facet
hulls if and only if $p = \mathrm{basisLemoinePoint}\,b$. -/
theorem sum_infDist_facetHull_sq_eq_one_iff
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y)
    (p : E) :
    (∑ x : X, Metric.infDist p (facetHull b x) ^ 2 = 1) ↔ p = basisLemoinePoint b := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_assumptions hP hAp hRev hLoop
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hle : ∑ x : X, Metric.infDist p (facetHyperplane b x : Set E) ^ 2 ≤
        ∑ x : X, Metric.infDist p (facetHull b x) ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ Metric.infDist_nonneg
        (infDist_facetHyperplane_le_infDist_facetHull b x p) 2
    have hge := sum_infDist_facetHyperplane_sq_ge_one hP hIrr hAp hRev hLoop b hb p
    have heq : ∑ x : X, Metric.infDist p (facetHyperplane b x : Set E) ^ 2 = 1 := by linarith
    exact (sum_infDist_facetHyperplane_sq_eq_one_iff hP hIrr hAp hRev hLoop b hb p).mp heq
  · subst hp
    exact sum_infDist_facetHull_sq_basisLemoinePoint_eq_one hP hIrr hAp hRev hLoop b hb

/-- Global existence and uniqueness of the minimizer of total squared distance to the compact
convex opposite facet hulls `facetHull b x`, attained uniquely at `basisLemoinePoint b`. -/
theorem existsUnique_min_sum_infDist_facetHull_sq
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y) :
    ∃! ℓ : E, ∀ q : E,
      ∑ x : X, Metric.infDist ℓ (facetHull b x) ^ 2 ≤
        ∑ x : X, Metric.infDist q (facetHull b x) ^ 2 := by
  refine ⟨basisLemoinePoint b, fun q ↦ ?_, fun ℓ' hℓ' ↦ ?_⟩
  · rw [sum_infDist_facetHull_sq_basisLemoinePoint_eq_one hP hIrr hAp hRev hLoop b hb]
    exact sum_infDist_facetHull_sq_ge_one hP hIrr hAp hRev hLoop b hb q
  · have hle : ∑ x : X, Metric.infDist ℓ' (facetHull b x) ^ 2 ≤
        ∑ x : X, Metric.infDist (basisLemoinePoint b) (facetHull b x) ^ 2 :=
      hℓ' (basisLemoinePoint b)
    rw [sum_infDist_facetHull_sq_basisLemoinePoint_eq_one hP hIrr hAp hRev hLoop b hb] at hle
    have hge := sum_infDist_facetHull_sq_ge_one hP hIrr hAp hRev hLoop b hb ℓ'
    exact (sum_infDist_facetHull_sq_eq_one_iff hP hIrr hAp hRev hLoop b hb ℓ').mp
      (le_antisymm hle hge)

/-- The Lemoine point of `markovSimplexBasis` lies strictly in the interior of the Markov
simplex because $\pi(x) > 0$ for every state $x \in \mathcal{X}$. -/
theorem basisLemoinePoint_mem_interior_markovSimplex
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    let S := markovSimplexBasis hP hIrr hAp hRev hLoop
    basisLemoinePoint S ∈ interior (simplexHull S) := by
  intro S
  rw [mem_interior_simplexHull_iff_baryCoords_pos]
  intro x
  rw [baryCoords_basisLemoinePoint_apply_eq_stationaryDist hP hIrr hAp hRev hLoop S
    (dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop) x]
  exact stationaryDist_pos hP hIrr x

end MarkovLemoine

/-- The circumcenter of an affine basis belongs to its closed simplex hull if and only if all of
its barycentric coordinates are nonnegative. -/
theorem basisCircumcenter_mem_simplexHull_iff (b : AffineBasis X ℝ E) :
    basisCircumcenter b ∈ simplexHull b ↔
      ∀ x : X, 0 ≤ baryCoords b (basisCircumcenter b) x :=
  mem_simplexHull_iff_baryCoords_nonneg b

end CircumcenterAndLemoinePoint

/-! ### 4. Kemeny's constant via circumradius and Lemoine--circumcenter distance -/

section MainTheorem

variable {X : Type*} [Fintype X] [DecidableEq X] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Matrix X X ℝ}

/-- Geometric expression for Kemeny's constant: for any commute-time affine basis realization
$b$ of a finite irreducible aperiodic reversible loop-free Markov chain $P$,
$K(P) = R^2 - \|\gamma - \ell\|_2^2$. -/
theorem kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y) :
    kemenyConstant P =
      basisCircumradius b ^ 2 - ‖basisCircumcenter b - basisLemoinePoint b‖ ^ 2 := by
  have : Nonempty X := nonempty_of_isReversibleChain hRev
  rw [basisCircumradius_sq_sub_norm_basisCircumcenter_sub_sq b (basisLemoinePoint b)]
  simp_rw [hb, baryCoords_basisLemoinePoint_apply_eq_stationaryDist hP hIrr hAp hRev hLoop b hb]
  rw [kemenyConstant_eq_half_sum_commuteTime hP hIrr]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Metric distance variant of the geometric formula for Kemeny's constant:
$K(P) = R^2 - d(\gamma, \ell)^2$. -/
theorem kemenyConstant_eq_circumradius_sq_sub_dist_circumcenter_lemoine_sq
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    (b : AffineBasis X ℝ E) (hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y) :
    kemenyConstant P =
      basisCircumradius b ^ 2 - dist (basisCircumcenter b) (basisLemoinePoint b) ^ 2 := by
  rw [dist_eq_norm]
  exact kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq
    hP hIrr hAp hRev hLoop b hb

/-- Canonical constructed-simplex formulation of the geometric identity for Kemeny's constant on
`markovSimplexBasis`. -/
theorem kemenyConstant_eq_markovSimplexBasis
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    let S := markovSimplexBasis hP hIrr hAp hRev hLoop
    kemenyConstant P =
      basisCircumradius S ^ 2 - ‖basisCircumcenter S - basisLemoinePoint S‖ ^ 2 :=
  kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq
    hP hIrr hAp hRev hLoop (markovSimplexBasis hP hIrr hAp hRev hLoop)
    (dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop)

/-- Geometric identity for Kemeny's constant on any Mathlib `Affine.Simplex` in
$\mathbb{R}^d$ whose squared edge lengths match the commute times of $P$. -/
theorem kemenyConstant_eq_simplex_circumradius_sq_sub_norm_sq
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P)
    {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : X ≃ Fin (d + 1))
    (hS : ∀ x y : X, dist (S.points (e x)) (S.points (e y)) ^ 2 = commuteTime P x y) :
    kemenyConstant P = S.circumradius ^ 2 - ‖S.circumcenter - simplexLemoinePoint S‖ ^ 2 := by
  let b : AffineBasis X ℝ (EuclideanSpace ℝ (Fin d)) := (simplexToAffineBasis S).reindex e.symm
  have hb : ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y := fun x y ↦ by
    change dist (simplexToAffineBasis S (e.symm.symm x))
      (simplexToAffineBasis S (e.symm.symm y)) ^ 2 = _
    simpa [simplexToAffineBasis_apply] using hS x y
  have hmain := kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq
    hP hIrr hAp hRev hLoop b hb
  rwa [basisCircumradius_reindex, basisCircumradius_simplexToAffineBasis,
    basisCircumcenter_reindex, basisCircumcenter_simplexToAffineBasis,
    basisLemoinePoint_reindex, ← simplexLemoinePoint_def] at hmain

/-- Combined existence and geometric formula for Kemeny's constant: every finite irreducible
aperiodic reversible loop-free Markov chain admits a $(|\mathcal{X}| - 1)$-dimensional Euclidean
commute-time simplex satisfying $K(P) = R^2 - \|\gamma - \ell\|_2^2$. -/
theorem exists_commuteTime_simplex_and_kemenyConstant_eq
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    ∃ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card X - 1))) (Fintype.card X - 1))
      (e : X ≃ Fin (Fintype.card X - 1 + 1)),
      (∀ x y : X, dist (S.points (e x)) (S.points (e y)) ^ 2 = commuteTime P x y) ∧
      kemenyConstant P = S.circumradius ^ 2 - ‖S.circumcenter - simplexLemoinePoint S‖ ^ 2 := by
  obtain ⟨S, e, hS⟩ := exists_commuteTime_simplex hP hIrr hAp hRev hLoop
  exact ⟨S, e, hS, kemenyConstant_eq_simplex_circumradius_sq_sub_norm_sq
    hP hIrr hAp hRev hLoop S e hS⟩

end MainTheorem

/-! ### 5. Complete three-state example and exterior facet-hull sharpness -/

section ExampleAndSharpness

/-- Canonical planar commute-time triangle for `exampleMatrix`. -/
noncomputable def exampleSimplex :
    AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  markovSimplexBasis isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix
    isAperiodic_exampleMatrix isReversibleChain_exampleMatrix isLoopFree_exampleMatrix

/-- Definitional unfolding of `exampleSimplex`. -/
theorem exampleSimplex_def :
    exampleSimplex =
      markovSimplexBasis isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix
        isAperiodic_exampleMatrix isReversibleChain_exampleMatrix isLoopFree_exampleMatrix :=
  rfl

/-- Pairwise squared edge lengths of `exampleSimplex` equal the commute times of `exampleMatrix`.
-/
theorem dist_exampleSimplex_sq (i j : Fin 3) :
    dist (exampleSimplex i) (exampleSimplex j) ^ 2 = commuteTime exampleMatrix i j :=
  dist_markovSimplexBasis_sq isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix
    isAperiodic_exampleMatrix isReversibleChain_exampleMatrix isLoopFree_exampleMatrix i j

/-- Squared edge length between vertices $0$ and $1$ of `exampleSimplex` is $15 / 4 = 3.75$. -/
theorem dist_exampleSimplex_01_sq :
    dist (exampleSimplex 0) (exampleSimplex 1) ^ 2 = 15 / 4 := by
  rw [dist_exampleSimplex_sq, commuteTime_exampleMatrix_01]

/-- Squared edge length between vertices $0$ and $2$ of `exampleSimplex` is $15 / 4 = 3.75$. -/
theorem dist_exampleSimplex_02_sq :
    dist (exampleSimplex 0) (exampleSimplex 2) ^ 2 = 15 / 4 := by
  rw [dist_exampleSimplex_sq, commuteTime_exampleMatrix_02]

/-- Squared edge length between vertices $1$ and $2$ of `exampleSimplex` is $5$. -/
theorem dist_exampleSimplex_12_sq :
    dist (exampleSimplex 1) (exampleSimplex 2) ^ 2 = 5 := by
  rw [dist_exampleSimplex_sq, commuteTime_exampleMatrix_12]

private theorem circumcenter_exampleSimplex_specs :
    baryCoords exampleSimplex (basisCircumcenter exampleSimplex) = ![1 / 4, 3 / 8, 3 / 8] ∧
      basisCircumradius exampleSimplex = √(45 / 32) := by
  let w : Fin 3 → ℝ := ![1 / 4, 3 / 8, 3 / 8]
  let p : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin 3, w i • exampleSimplex i
  have hw_sum : ∑ i : Fin 3, w i = 1 := by norm_num [w, Fin.sum_univ_three]
  have hp_coords : baryCoords exampleSimplex p = w :=
    ((eq_baryCoords_iff exampleSimplex).mp ⟨hw_sum, rfl⟩).symm
  have hdist_sq : ∀ x : Fin 3, dist (exampleSimplex x) p ^ 2 = 45 / 32 := by
    intro x
    rw [dist_sq_eq_neg_half_sum_commuteTime exampleSimplex dist_exampleSimplex_sq]
    rw [hp_coords]
    have h01 := commuteTime_exampleMatrix_01
    have h02 := commuteTime_exampleMatrix_02
    have h12 := commuteTime_exampleMatrix_12
    have h10 : commuteTime exampleMatrix 1 0 = 15 / 4 := by
      rw [commuteTime_symm]; exact h01
    have h20 : commuteTime exampleMatrix 2 0 = 15 / 4 := by
      rw [commuteTime_symm]; exact h02
    have h21 : commuteTime exampleMatrix 2 1 = 5 := by
      rw [commuteTime_symm]; exact h12
    fin_cases x <;>
      simp [Fin.sum_univ_three, baryCoords_vertex, w, commuteTime_self, h01, h02, h12, h10,
        h20, h21] <;> norm_num
  have hdist : ∀ x : Fin 3, dist (exampleSimplex x) p = √(45 / 32) := fun x ↦ by
    have hsq : dist (exampleSimplex x) p ^ 2 = (√(45 / 32)) ^ 2 := by
      rw [hdist_sq x, Real.sq_sqrt (by norm_num)]
    exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp hsq
  have hp_eq : p = basisCircumcenter exampleSimplex :=
    eq_basisCircumcenter_of_dist_eq exampleSimplex hdist
  have hr_eq : √(45 / 32) = basisCircumradius exampleSimplex :=
    eq_basisCircumradius_of_dist_eq exampleSimplex hdist
  exact ⟨hp_eq ▸ hp_coords, hr_eq.symm⟩

/-- Exact barycentric coordinates $(1/4, 3/8, 3/8)$ of the circumcenter of `exampleSimplex`. -/
theorem baryCoords_circumcenter_exampleSimplex :
    baryCoords exampleSimplex (basisCircumcenter exampleSimplex) = ![1 / 4, 3 / 8, 3 / 8] :=
  circumcenter_exampleSimplex_specs.1

/-- Exact barycentric coordinates $(4/10, 3/10, 3/10)$ of the Lemoine point of `exampleSimplex`.
-/
theorem baryCoords_lemoinePoint_exampleSimplex :
    baryCoords exampleSimplex (basisLemoinePoint exampleSimplex) = ![4 / 10, 3 / 10, 3 / 10] := by
  rw [baryCoords_basisLemoinePoint_eq_stationaryDist isStochasticMatrix_exampleMatrix
    isIrreducible_exampleMatrix isAperiodic_exampleMatrix isReversibleChain_exampleMatrix
    isLoopFree_exampleMatrix exampleSimplex dist_exampleSimplex_sq,
    stationaryDist_exampleMatrix]

/-- Exact circumradius $\sqrt{45/32}$ of `exampleSimplex`. -/
theorem circumradius_exampleSimplex :
    basisCircumradius exampleSimplex = √(45 / 32) :=
  circumcenter_exampleSimplex_specs.2

/-- Exact squared circumradius $45 / 32 = 1.40625$ of `exampleSimplex`. -/
theorem circumradius_sq_exampleSimplex :
    basisCircumradius exampleSimplex ^ 2 = 45 / 32 := by
  rw [circumradius_exampleSimplex, Real.sq_sqrt (by norm_num)]

/-- Decimal approximation $R \approx 1.1859$ for the circumradius of `exampleSimplex`. -/
theorem abs_circumradius_exampleSimplex_sub_lt :
    |basisCircumradius exampleSimplex - 1.1859| < 1e-4 := by
  rw [circumradius_exampleSimplex, abs_sub_lt_iff]
  constructor
  · have h : √(45 / 32) < (1.1859 + 1e-4 : ℝ) :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  · have h : (1.1859 - 1e-4 : ℝ) < √(45 / 32) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- Exact squared distance $\|\gamma - \ell\|_2^2 = 9 / 160 = 0.05625$ between the circumcenter
and Lemoine point of `exampleSimplex`. -/
theorem norm_circumcenter_sub_lemoinePoint_sq_exampleSimplex :
    ‖basisCircumcenter exampleSimplex - basisLemoinePoint exampleSimplex‖ ^ 2 = 9 / 160 := by
  have hmain :
      kemenyConstant exampleMatrix =
        basisCircumradius exampleSimplex ^ 2 -
          ‖basisCircumcenter exampleSimplex - basisLemoinePoint exampleSimplex‖ ^ 2 :=
    kemenyConstant_eq_markovSimplexBasis isStochasticMatrix_exampleMatrix
      isIrreducible_exampleMatrix isAperiodic_exampleMatrix isReversibleChain_exampleMatrix
      isLoopFree_exampleMatrix
  rw [kemenyConstant_exampleMatrix, circumradius_sq_exampleSimplex] at hmain
  linarith

/-- Exact distance $\sqrt{9/160}$ between the circumcenter and Lemoine point of `exampleSimplex`.
-/
theorem norm_circumcenter_sub_lemoinePoint_exampleSimplex :
    ‖basisCircumcenter exampleSimplex - basisLemoinePoint exampleSimplex‖ = √(9 / 160) := by
  have hsq : ‖basisCircumcenter exampleSimplex - basisLemoinePoint exampleSimplex‖ ^ 2 =
      (√(9 / 160)) ^ 2 := by
    rw [norm_circumcenter_sub_lemoinePoint_sq_exampleSimplex, Real.sq_sqrt (by norm_num)]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Decimal approximation $\|\gamma - \ell\|_2 \approx 0.2372$ for `exampleSimplex`. -/
theorem abs_norm_circumcenter_sub_lemoinePoint_exampleSimplex_sub_lt :
    |‖basisCircumcenter exampleSimplex - basisLemoinePoint exampleSimplex‖ - 0.2372| < 1e-4 := by
  rw [norm_circumcenter_sub_lemoinePoint_exampleSimplex, abs_sub_lt_iff]
  constructor
  · have h : √(9 / 160) < (0.2372 + 1e-4 : ℝ) :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  · have h : (0.2372 - 1e-4 : ℝ) < √(9 / 160) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- The circumcenter of `exampleSimplex` lies in the interior of the triangle. -/
theorem circumcenter_mem_interior_exampleSimplex :
    basisCircumcenter exampleSimplex ∈ interior (simplexHull exampleSimplex) := by
  rw [mem_interior_simplexHull_iff_baryCoords_pos]
  intro x
  rw [baryCoords_circumcenter_exampleSimplex]
  fin_cases x <;> norm_num

/-- Geometric verification of Kemeny's constant $K = 45/32 - 9/160 = 27/20 = 1.35$ on
`exampleMatrix` and `exampleSimplex`. -/
theorem kemenyConstant_exampleMatrix_geometric :
    kemenyConstant exampleMatrix =
      basisCircumradius exampleSimplex ^ 2 -
        ‖basisCircumcenter exampleSimplex - basisLemoinePoint exampleSimplex‖ ^ 2 :=
  kemenyConstant_eq_markovSimplexBasis isStochasticMatrix_exampleMatrix
    isIrreducible_exampleMatrix isAperiodic_exampleMatrix isReversibleChain_exampleMatrix
    isLoopFree_exampleMatrix

/-- Exterior sharpness witness for point-to-facet distance: on `exampleSimplex`, there exists a
point $p \in \mathbb{R}^2$ (lying on the affine line `facetHyperplane exampleSimplex 0` outside the
segment `facetHull exampleSimplex 0`) whose distance to `facetHull exampleSimplex 0` strictly
exceeds $|\hat{p}(0) / \sqrt{\pi(0)}| = 0$. -/
theorem exists_point_infDist_facetHull_ne_abs_div_sqrt_stationaryDist :
    ∃ p : EuclideanSpace ℝ (Fin 2),
      Metric.infDist p (facetHull exampleSimplex 0) ≠
        |baryCoords exampleSimplex p 0 / √(stationaryDist exampleMatrix 0)| := by
  let w : Fin 3 → ℝ := ![0, 2, -1]
  let p : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin 3, w i • exampleSimplex i
  have hw_sum : ∑ i : Fin 3, w i = 1 := by norm_num [w, Fin.sum_univ_three]
  have hp_coords : baryCoords exampleSimplex p = w :=
    ((eq_baryCoords_iff exampleSimplex).mp ⟨hw_sum, rfl⟩).symm
  have hrhs0 : |baryCoords exampleSimplex p 0 / √(stationaryDist exampleMatrix 0)| = 0 := by
    rw [hp_coords]
    simp [w]
  have hp_not_mem : p ∉ facetHull exampleSimplex 0 := by
    intro hmem
    have hp_simplex : p ∈ simplexHull exampleSimplex := by
      rw [facetHull_def] at hmem
      rw [simplexHull_def]
      exact convexHull_mono (Set.image_subset_range _ _) hmem
    have hnonneg := (mem_simplexHull_iff_baryCoords_nonneg exampleSimplex).mp hp_simplex 2
    rw [hp_coords] at hnonneg
    norm_num [w] at hnonneg
  have hclosed : IsClosed (facetHull exampleSimplex 0) := by
    rw [facetHull_def]
    exact (Set.Finite.image _ (Set.toFinite _)).isCompact_convexHull ℝ |>.isClosed
  have hne : (facetHull exampleSimplex 0).Nonempty := facetHull_nonempty exampleSimplex 0
  have hpos : 0 < Metric.infDist p (facetHull exampleSimplex 0) := by
    refine lt_of_le_of_ne Metric.infDist_nonneg ?_
    intro h0
    exact hp_not_mem ((hclosed.mem_iff_infDist_zero hne).mpr h0.symm)
  exact ⟨p, by rw [hrhs0]; exact hpos.ne'⟩

/-- Concrete witness on `exampleMatrix` showing that the unaveraged double sum
$-\sum_{x, y} L_{xy} (f(x) - f(y))^2$ is twice $f^T L f$ (hence strictly unequal at
$f = (1, 0, 0)$). -/
theorem dotProduct_laplacianMatrix_exampleMatrix_ne_neg_sum :
    ∃ f : Fin 3 → ℝ,
      f ⬝ᵥ (laplacianMatrix exampleMatrix *ᵥ f) ≠
        -∑ x : Fin 3, ∑ y : Fin 3, laplacianMatrix exampleMatrix x y * (f x - f y) ^ 2 := by
  refine ⟨![1, 0, 0], ?_⟩
  have h1 := dotProduct_laplacianMatrix_mulVec isStochasticMatrix_exampleMatrix
    isIrreducible_exampleMatrix isReversibleChain_exampleMatrix isLoopFree_exampleMatrix
    (![1, 0, 0] : Fin 3 → ℝ)
  have h2 := dotProduct_laplacianMatrix_mulVec_eq_sum_stationaryDist
    isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix isReversibleChain_exampleMatrix
    isLoopFree_exampleMatrix (![1, 0, 0] : Fin 3 → ℝ)
  have hpos : 0 < (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ
      (laplacianMatrix exampleMatrix *ᵥ (![1, 0, 0] : Fin 3 → ℝ)) := by
    rw [h2, stationaryDist_exampleMatrix]
    norm_num [Fin.sum_univ_three]
  linarith

end ExampleAndSharpness

/-! ### 6. Random walks on finite connected non-bipartite simple graphs -/

section SimpleGraphRandomWalk

variable {X : Type*}

/-- Transition matrix of the simple random walk on a finite undirected simple graph $G$:
$P_{xy} = \deg(x)^{-1}$ when $x \sim y$ and $0$ otherwise. -/
noncomputable def simpleGraphWalkMatrix [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] :
    Matrix X X ℝ :=
  Matrix.of fun x y ↦ if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0

/-- Definitional unfolding of `simpleGraphWalkMatrix`. -/
theorem simpleGraphWalkMatrix_def [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] :
    simpleGraphWalkMatrix G =
      Matrix.of fun x y ↦ if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 :=
  rfl

/-- Entrywise evaluation of `simpleGraphWalkMatrix`. -/
@[simp, grind =]
theorem simpleGraphWalkMatrix_apply [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (x y : X) :
    simpleGraphWalkMatrix G x y = if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 :=
  rfl

private theorem nontrivial_of_not_isBipartite {G : SimpleGraph X} (hnb : ¬ G.IsBipartite) :
    Nontrivial X := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  apply hnb
  exact SimpleGraph.IsBipartiteWith.isBipartite (G := G) (s := Set.univ) (t := ∅)
    ⟨Set.disjoint_empty _, fun v w hadj ↦
      absurd (Subsingleton.elim v w) (G.ne_of_adj hadj)⟩

private theorem degree_pos_of_connected_of_not_isBipartite [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) (x : X) :
    0 < G.degree x := by
  classical
  have : Nontrivial X := nontrivial_of_not_isBipartite hnb
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨w⟩ := hconn x y
  cases w with
  | nil => exact absurd rfl hyx
  | cons hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset x _).mpr hadj⟩

/-- The simple random walk transition matrix on a connected non-bipartite finite simple graph is
row-stochastic. -/
theorem isStochasticMatrix_simpleGraphWalkMatrix [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ProbabilityTheory.IsStochasticMatrix (simpleGraphWalkMatrix G) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [simpleGraphWalkMatrix_apply]
    split_ifs <;> positivity
  · simp_rw [simpleGraphWalkMatrix_apply]
    have hsum : (∑ y : X, if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0) =
        ∑ y ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y
      simp [G.mem_neighborFinset]
    rw [hsum, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hdeg_pos : (0 : ℝ) < G.degree x :=
      Nat.cast_pos.mpr (degree_pos_of_connected_of_not_isBipartite hconn hnb x)
    exact mul_inv_cancel₀ hdeg_pos.ne'

/-- Every simple-graph random walk is loop-free. -/
theorem isLoopFree_simpleGraphWalkMatrix [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] :
    IsLoopFree (simpleGraphWalkMatrix G) := fun x ↦ by
  simp [simpleGraphWalkMatrix_apply]

private noncomputable def graphStationaryWeights [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] : X → ℝ :=
  fun x ↦ (G.degree x : ℝ) / ∑ y : X, (G.degree y : ℝ)

private theorem isProbDist_graphStationaryWeights [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ProbabilityTheory.IsProbDist (graphStationaryWeights G) := by
  have : Nonempty X := hconn.nonempty
  have hden : 0 < ∑ y : X, (G.degree y : ℝ) :=
    Finset.sum_pos
      (fun y _ ↦ Nat.cast_pos.mpr (degree_pos_of_connected_of_not_isBipartite hconn hnb y))
      Finset.univ_nonempty
  refine ⟨fun x ↦ div_nonneg (Nat.cast_nonneg _) hden.le, ?_⟩
  simp_rw [graphStationaryWeights, ← Finset.sum_div]
  exact div_self hden.ne'

private theorem isReversibleMeasure_graphStationaryWeights [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ProbabilityTheory.IsReversibleMeasure (simpleGraphWalkMatrix G)
      (graphStationaryWeights G) := by
  have : Nonempty X := hconn.nonempty
  have hden : 0 < ∑ y : X, (G.degree y : ℝ) :=
    Finset.sum_pos
      (fun y _ ↦ Nat.cast_pos.mpr (degree_pos_of_connected_of_not_isBipartite hconn hnb y))
      Finset.univ_nonempty
  intro x y
  have hdx : (G.degree x : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (degree_pos_of_connected_of_not_isBipartite hconn hnb x)).ne'
  have hdy : (G.degree y : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (degree_pos_of_connected_of_not_isBipartite hconn hnb y)).ne'
  simp only [graphStationaryWeights, simpleGraphWalkMatrix_apply]
  by_cases hxy : G.Adj x y
  · have hyx : G.Adj y x := hxy.symm
    simp only [hxy, ↓reduceIte, hyx]
    field_simp [hdx, hdy, hden.ne']
  · have hyx : ¬ G.Adj y x := fun h ↦ hxy h.symm
    simp only [hxy, ↓reduceIte, hyx, mul_zero]

/-- The simple random walk on a finite connected non-bipartite simple graph is reversible. -/
theorem isReversibleChain_simpleGraphWalkMatrix [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    IsReversibleChain (simpleGraphWalkMatrix G) :=
  ⟨graphStationaryWeights G, isProbDist_graphStationaryWeights hconn hnb,
    isReversibleMeasure_graphStationaryWeights hconn hnb⟩

private theorem pow_simpleGraphWalkMatrix_pos_of_walk [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    {x y : X} (w : G.Walk x y) :
    0 < (simpleGraphWalkMatrix G ^ w.length) x y := by
  have hnonneg : ∀ a b : X, 0 ≤ simpleGraphWalkMatrix G a b :=
    (isStochasticMatrix_simpleGraphWalkMatrix hconn hnb).nonneg
  induction w with
  | nil => simp
  | @cons u v z hadj _ ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    have hstep : 0 < simpleGraphWalkMatrix G u v := by
      simp only [simpleGraphWalkMatrix_apply, hadj, ↓reduceIte]
      exact inv_pos.mpr (Nat.cast_pos.mpr
        (degree_pos_of_connected_of_not_isBipartite hconn hnb u))
    exact (Finset.sum_pos_iff_of_nonneg fun a _ ↦
      mul_nonneg (hnonneg u a) (Matrix.pow_apply_nonneg hnonneg _ a z)).mpr
      ⟨v, Finset.mem_univ v, mul_pos hstep ih⟩

/-- The simple random walk on a finite connected non-bipartite simple graph is irreducible. -/
theorem isIrreducible_simpleGraphWalkMatrix [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    (simpleGraphWalkMatrix G).IsIrreducible := by
  classical
  have hnonneg := (isStochasticMatrix_simpleGraphWalkMatrix hconn hnb).nonneg
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
  intro x y
  by_cases hxy : x = y
  · subst hxy
    have hdeg : 0 < G.degree x := degree_pos_of_connected_of_not_isBipartite hconn hnb x
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hdeg
    have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hz
    let w : G.Walk x x := SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm .nil)
    refine ⟨2, by omega, ?_⟩
    simpa [w] using pow_simpleGraphWalkMatrix_pos_of_walk hconn hnb w
  · obtain ⟨w⟩ := hconn x y
    have hpos_len : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl hxy
      | cons _ _ => simp
    exact ⟨w.length, hpos_len, pow_simpleGraphWalkMatrix_pos_of_walk hconn hnb w⟩

/-- The stationary distribution of the simple random walk on a finite connected non-bipartite
simple graph is $\pi(x) = \deg(x) / \sum_y \deg(y)$. -/
theorem stationaryDist_simpleGraphWalkMatrix [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) (x : X) :
    stationaryDist (simpleGraphWalkMatrix G) x = (G.degree x : ℝ) / ∑ y : X, (G.degree y : ℝ) := by
  have hP := isStochasticMatrix_simpleGraphWalkMatrix hconn hnb
  have hIrr := isIrreducible_simpleGraphWalkMatrix hconn hnb
  have hprob := isProbDist_graphStationaryWeights hconn hnb
  have hstat := (isReversibleMeasure_graphStationaryWeights hconn hnb).isStationaryMeasure hP
  have heq := eq_stationaryDist_of_isStationaryMeasure hP hIrr hprob hstat
  exact congrFun heq.symm x

private theorem exists_odd_closed_walk_of_not_isBipartite {G : SimpleGraph X}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) (v₀ : X) :
    ∃ w : G.Walk v₀ v₀, Odd w.length := by
  by_contra hno
  let s : Set X := {u : X | ∃ w : G.Walk v₀ u, Even w.length}
  let t : Set X := {u : X | ∃ w : G.Walk v₀ u, Odd w.length}
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro u ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    exact hno ⟨w₁.append w₂.reverse, by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      exact hw₁.add_odd hw₂⟩
  have hbip : G.IsBipartiteWith s t := by
    refine ⟨hdisj, fun {u v} hadj ↦ ?_⟩
    obtain ⟨w⟩ := hconn v₀ u
    rcases Nat.even_or_odd w.length with heven | hodd
    · refine Or.inl ⟨⟨w, heven⟩, ⟨w.concat hadj, ?_⟩⟩
      rw [SimpleGraph.Walk.length_concat]
      exact heven.add_one
    · refine Or.inr ⟨⟨w, hodd⟩, ⟨w.concat hadj, ?_⟩⟩
      rw [SimpleGraph.Walk.length_concat]
      exact hodd.add_one
  exact hnb hbip.isBipartite

/-- The simple random walk on a finite connected non-bipartite simple graph is aperiodic. -/
theorem isAperiodic_simpleGraphWalkMatrix [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    (simpleGraphWalkMatrix G).IsAperiodic := by
  have : Nonempty X := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty X›
  have hIrr := isIrreducible_simpleGraphWalkMatrix hconn hnb
  have hdeg : 0 < G.degree v₀ := degree_pos_of_connected_of_not_isBipartite hconn hnb v₀
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg
  have hadj : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
  let w₂ : G.Walk v₀ v₀ := SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm .nil)
  have h2 : 0 < (simpleGraphWalkMatrix G ^ 2) v₀ v₀ := by
    simpa [w₂] using pow_simpleGraphWalkMatrix_pos_of_walk hconn hnb w₂
  obtain ⟨w_odd, hw_odd⟩ := exists_odd_closed_walk_of_not_isBipartite hconn hnb v₀
  have hw_len_pos : 1 ≤ w_odd.length := by
    rcases Nat.eq_zero_or_pos w_odd.length with h0 | hpos
    · exfalso; rw [h0] at hw_odd; exact (by decide : ¬ Odd 0) hw_odd
    · exact hpos
  have hw_pos : 0 < (simpleGraphWalkMatrix G ^ w_odd.length) v₀ v₀ :=
    pow_simpleGraphWalkMatrix_pos_of_walk hconn hnb w_odd
  have hdvd2 : Matrix.statePeriod (simpleGraphWalkMatrix G) v₀ ∣ 2 :=
    Matrix.statePeriod_dvd_of_pow_pos (by omega) h2
  have hdvd_odd : Matrix.statePeriod (simpleGraphWalkMatrix G) v₀ ∣ w_odd.length :=
    Matrix.statePeriod_dvd_of_pow_pos hw_len_pos hw_pos
  have hgcd1 : Nat.gcd 2 w_odd.length = 1 := by
    obtain ⟨k, hk⟩ := hw_odd
    rw [hk]
    simp [Nat.gcd_comm]
  have hper_v₀ : Matrix.statePeriod (simpleGraphWalkMatrix G) v₀ = 1 :=
    Nat.dvd_one.mp (hgcd1 ▸ Nat.dvd_gcd hdvd2 hdvd_odd)
  have hper : Matrix.matrixPeriod (simpleGraphWalkMatrix G) = 1 :=
    (Matrix.matrixPeriod_eq_statePeriod hIrr v₀).trans hper_v₀
  exact (Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr).mpr hper

/-- Geometric expression for Kemeny's constant of the simple random walk on any finite connected
non-bipartite undirected simple graph $G$. -/
theorem kemenyConstant_simpleGraphWalkMatrix [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    let P := simpleGraphWalkMatrix G
    let S := markovSimplexBasis
      (isStochasticMatrix_simpleGraphWalkMatrix hconn hnb)
      (isIrreducible_simpleGraphWalkMatrix hconn hnb)
      (isAperiodic_simpleGraphWalkMatrix hconn hnb)
      (isReversibleChain_simpleGraphWalkMatrix hconn hnb)
      (isLoopFree_simpleGraphWalkMatrix G)
    kemenyConstant P =
      basisCircumradius S ^ 2 - ‖basisCircumcenter S - basisLemoinePoint S‖ ^ 2 :=
  kemenyConstant_eq_markovSimplexBasis
    (isStochasticMatrix_simpleGraphWalkMatrix hconn hnb)
    (isIrreducible_simpleGraphWalkMatrix hconn hnb)
    (isAperiodic_simpleGraphWalkMatrix hconn hnb)
    (isReversibleChain_simpleGraphWalkMatrix hconn hnb)
    (isLoopFree_simpleGraphWalkMatrix G)

/-- Concrete non-vacuity check on the triangle graph $K_3$: the complete graph on `Fin 3` is
connected and non-bipartite, so its simple random walk satisfies the geometric Kemeny identity. -/
theorem kemenyConstant_completeGraph_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    have hconn : G.Connected := SimpleGraph.connected_top
    have hnb : ¬ G.IsBipartite := by
      intro ⟨c⟩
      have h01 : c 0 ≠ c 1 := c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      have h02 : c 0 ≠ c 2 := c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
      have h12 : c 1 ≠ c 2 := c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      have hc0 := (c 0).isLt; have hc1 := (c 1).isLt; have hc2 := (c 2).isLt
      have h01' : (c 0 : ℕ) ≠ (c 1 : ℕ) := fun h ↦ h01 (Fin.ext h)
      have h02' : (c 0 : ℕ) ≠ (c 2 : ℕ) := fun h ↦ h02 (Fin.ext h)
      have h12' : (c 1 : ℕ) ≠ (c 2 : ℕ) := fun h ↦ h12 (Fin.ext h)
      omega
    let P := simpleGraphWalkMatrix G
    let S := markovSimplexBasis
      (isStochasticMatrix_simpleGraphWalkMatrix hconn hnb)
      (isIrreducible_simpleGraphWalkMatrix hconn hnb)
      (isAperiodic_simpleGraphWalkMatrix hconn hnb)
      (isReversibleChain_simpleGraphWalkMatrix hconn hnb)
      (isLoopFree_simpleGraphWalkMatrix G)
    kemenyConstant P =
      basisCircumradius S ^ 2 - ‖basisCircumcenter S - basisLemoinePoint S‖ ^ 2 := by
  intro G hconn hnb
  exact kemenyConstant_simpleGraphWalkMatrix hconn hnb

end SimpleGraphRandomWalk

end Papers.arxiv_2405_20300
