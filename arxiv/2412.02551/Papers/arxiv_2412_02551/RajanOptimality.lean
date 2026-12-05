module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02551.LagrangeLebesgue
public import Papers.arxiv_2412_02551.MeshAndProtectedDelaunay

/-!
# Min-Containment Radius and Rajan's Delaunay Optimality Theorems

This module formalizes under standard Lean axioms the min-containment ball theory, piecewise-linear
simplicial interpolation, and Rajan's Delaunay optimality theorems in $\mathbb{R}^d$:

1. **Min-containment radius and Rajan min-containment optimality**: `minContainmentRadius`
   ($R_{K,\min}$), compactness attainment (`exists_closedBall_minContainmentRadius_mem`),
   parallel-axis barycentric variance bound (`sum_barycentric_dist_sq_le_minContainmentRadius_sq`),
   and Rajan's Delaunay min-containment optimality
   (`sup_minContainmentRadius_le_of_isStandardDelaunayMesh`).
2. **Piecewise-linear simplicial interpolation**: local affine interpolant `simplexAffineInterp`
   ($\mathcal{L}_g$) and global conforming mesh interpolant `meshLinearInterp`
   ($\mathcal{L}_{[g]}$).
3. **Rajan's functional and Delaunay weighted-edge-length optimality**: `simplexVol`,
   `rajanFunctional` ($\Theta$), `rajanNormalizedFunctional` ($\widehat{\Theta}$), order
   equivalence `rajanNormalizedFunctional_le_iff`, and Rajan's Delaunay weighted-edge-length
   optimality (`rajanFunctional_le_of_isStandardDelaunayMesh`,
   `rajanNormalizedFunctional_le_of_isStandardDelaunayMesh`).

## Main declarations

* `Papers.«arxiv-2412.02551».minContainmentRadius`,
  `Papers.«arxiv-2412.02551».exists_closedBall_minContainmentRadius_mem`,
  `Papers.«arxiv-2412.02551».exists_closedBall_minContainmentRadius`,
  `Papers.«arxiv-2412.02551».sum_barycentric_dist_sq_le_minContainmentRadius_sq`,
  `Papers.«arxiv-2412.02551».sup_minContainmentRadius_le_of_isStandardDelaunayMesh`.
* `Papers.«arxiv-2412.02551».simplexAffineInterp`,
  `Papers.«arxiv-2412.02551».meshLinearInterp`,
  `Papers.«arxiv-2412.02551».IsPseudoManifoldMesh.meshLinearInterp_eq_simplexAffineInterp`,
  `Papers.«arxiv-2412.02551».IsPseudoManifoldMesh.meshLinearInterp_vertex`.
* `Papers.«arxiv-2412.02551».simplexVol`, `Papers.«arxiv-2412.02551».rajanFunctional`,
  `Papers.«arxiv-2412.02551».rajanNormalizedFunctional`,
  `Papers.«arxiv-2412.02551».rajanNormalizedFunctional_le_iff`,
  `Papers.«arxiv-2412.02551».rajanFunctional_le_of_isStandardDelaunayMesh`,
  `Papers.«arxiv-2412.02551».rajanNormalizedFunctional_le_of_isStandardDelaunayMesh`.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * Subsection 3.2: piecewise-linear interpolant $\mathcal{L}_{[g]}$ (`simplexAffineInterp`,
    `meshLinearInterp`).
  * Subsection `\label{isotropic_theory_section}`: `\label{min_containment_remark}`
    (`sup_minContainmentRadius_le_of_isStandardDelaunayMesh`), `\label{rajan_functional_remark}`
    (`rajanFunctional`, `rajanNormalizedFunctional`, `rajanNormalizedFunctional_le_iff`,
    `rajanFunctional_le_of_isStandardDelaunayMesh`,
    `rajanNormalizedFunctional_le_of_isStandardDelaunayMesh`).
-/

@[expose] public section

namespace Papers.arxiv_2412_02551

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 4. Min-Containment Radius and Rajan Delaunay Optimality -/

/-- Minimum enclosing ball radius $R_{K,\min}$ of a $d$-simplex $K$ in $\mathbb{R}^d$. -/
noncomputable def minContainmentRadius {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ ∃ c : EuclideanSpace ℝ (Fin d), K.closedInterior ⊆ Metric.closedBall c R}

/-- Definitional unfolding of `minContainmentRadius`. -/
theorem minContainmentRadius_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    minContainmentRadius K =
      sInf {R : ℝ | 0 ≤ R ∧
        ∃ c : EuclideanSpace ℝ (Fin d), K.closedInterior ⊆ Metric.closedBall c R} := rfl

private lemma closedInterior_subset_closedBall_point_zero {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    K.closedInterior ⊆ Metric.closedBall (K.points 0) (simplexDiam K) := fun _ hx ↦ by
  rw [← K.closedSimplex_eq_closedInterior] at hx
  exact Metric.mem_closedBall.mpr
    (K.dist_le_maxEdgeLength_of_mem_closedSimplex hx (K.point_mem_closedSimplex 0))

/-- If $K \subseteq \overline{B}(c, R)$ with $R \ge 0$, then $R_{K,\min} \le R$. -/
theorem minContainmentRadius_le_of_subset_closedBall {d : ℕ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {c : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 ≤ R) (hsub : K.closedInterior ⊆ Metric.closedBall c R) :
    minContainmentRadius K ≤ R := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR, c, hsub⟩

/-- The min-containment radius $R_{K,\min}$ is nonnegative. -/
theorem minContainmentRadius_nonneg {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : 0 ≤ minContainmentRadius K :=
  le_csInf ⟨simplexDiam K, K.maxEdgeLength_nonneg, K.points 0,
    closedInterior_subset_closedBall_point_zero K⟩ fun _ h ↦ h.1

/-- $R_{K,\min} \le \Delta(K)$ for every $d$-simplex $K$. -/
theorem minContainmentRadius_le_simplexDiam {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    minContainmentRadius K ≤ simplexDiam K :=
  minContainmentRadius_le_of_subset_closedBall K.maxEdgeLength_nonneg
    (closedInterior_subset_closedBall_point_zero K)

private lemma exists_convex_proj_obtuse {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ C, (∀ y ∈ C, ⟪x - p, y - p⟫ ≤ 0) ∧ (∀ y ∈ C, dist y p ≤ dist y x) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖x - z‖ ^ 2
  have hg_cont : Continuous g := ((continuous_const.sub continuous_id).norm.pow 2)
  obtain ⟨p, hpC, hp_min⟩ := hC_comp.exists_isMinOn hC_ne hg_cont.continuousOn
  have hobt : ∀ y ∈ C, ⟪x - p, y - p⟫ ≤ 0 := fun y hy ↦ by
    by_contra hpos; push Not at hpos
    by_cases hy_eq : y = p
    · subst hy_eq; simp at hpos
    · have hyn : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hy_eq)
      let t : ℝ := min 1 (⟪x - p, y - p⟫ / ‖y - p‖ ^ 2)
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos hyn)
      have hz_ge : g p ≤ g ((1 - t) • p + t • y) :=
        hp_min (hC_conv hpC hy (sub_nonneg.mpr (min_le_left _ _)) ht0.le (sub_add_cancel 1 t))
      have hxp_eq : x - ((1 - t) • p + t • y) = (x - p) - t • (y - p) := by module
      have hsq_rhs : ‖(x - p) - t • (y - p)‖ ^ 2 =
          ‖x - p‖ ^ 2 - 2 * t * ⟪x - p, y - p⟫ + t ^ 2 * ‖y - p‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
        ring
      change ‖x - p‖ ^ 2 ≤ ‖x - ((1 - t) • p + t • y)‖ ^ 2 at hz_ge
      rw [hxp_eq, hsq_rhs] at hz_ge
      have htle : t * ‖y - p‖ ^ 2 ≤ ⟪x - p, y - p⟫ :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hyn.le).trans_eq (div_mul_cancel₀ _ hyn.ne')
      nlinarith
  refine ⟨p, hpC, hobt, fun y hy ↦ ?_⟩
  have hyx : y - x = (y - p) - (x - p) := by module
  have hsq_rhs : ‖(y - p) - (x - p)‖ ^ 2 =
      ‖y - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖x - p‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (y - p) (x - p)]
  have hsq : ‖y - p‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    rw [hyx, hsq_rhs]; nlinarith [hobt y hy, sq_nonneg ‖x - p‖]
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Compactness attainment of the minimum enclosing ball, with center inside `K.closedInterior`. -/
theorem exists_closedBall_minContainmentRadius_mem {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ c ∈ K.closedInterior, K.closedInterior ⊆ Metric.closedBall c (minContainmentRadius K) := by
  let S : Set ℝ :=
    {R : ℝ | 0 ≤ R ∧ ∃ c : EuclideanSpace ℝ (Fin d), K.closedInterior ⊆ Metric.closedBall c R}
  have hS_ne : S.Nonempty := ⟨simplexDiam K, K.maxEdgeLength_nonneg, K.points 0,
    closedInterior_subset_closedBall_point_zero K⟩
  set R₀ := minContainmentRadius K
  choose r hrS hr_lt using fun n : ℕ ↦
    exists_lt_of_csInf_lt hS_ne (show R₀ < R₀ + 1 / (n + 1 : ℝ) by
      linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < n + 1)])
  choose c_raw hc_raw using fun n ↦ (hrS n).2
  have hK_conv : Convex ℝ K.closedInterior := by
    rw [← K.closedSimplex_eq_closedInterior]; exact K.convex_closedSimplex
  have hproj : ∀ n : ℕ, ∃ c ∈ K.closedInterior,
      (∀ y ∈ K.closedInterior, ⟪c_raw n - c, y - c⟫ ≤ 0) ∧
      (∀ y ∈ K.closedInterior, dist y c ≤ dist y (c_raw n)) := fun n ↦
    exists_convex_proj_obtuse ⟨K.points 0, K.point_mem_closedInterior 0⟩
      (FiniteElement.isCompact_closedInterior K) hK_conv (c_raw n)
  choose c hc_mem _ hc_shr using hproj
  have hc_ball : ∀ n : ℕ, K.closedInterior ⊆ Metric.closedBall (c n) (r n) := fun n y hy ↦
    Metric.mem_closedBall.mpr ((hc_shr n y hy).trans (Metric.mem_closedBall.mp (hc_raw n hy)))
  obtain ⟨c₀, hc₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (FiniteElement.isCompact_closedInterior K).tendsto_subseq hc_mem
  have hlim_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim_upper : Tendsto (fun n : ℕ ↦ R₀ + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 R₀) := by
    have h : Tendsto (fun n : ℕ ↦ R₀ + (1 / ((φ n : ℝ) + 1))) atTop (𝓝 (R₀ + 0)) :=
      (tendsto_const_nhds (x := R₀)).add (hlim_zero.comp hφ_mono.tendsto_atTop)
    rwa [add_zero] at h
  have hr_lim : Tendsto (fun n ↦ r (φ n)) atTop (𝓝 R₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_upper
      (fun n ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ (hrS (φ n))) (fun n ↦ (hr_lt (φ n)).le)
  exact ⟨c₀, hc₀_mem, fun y hy ↦ Metric.mem_closedBall.mpr <|
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hφ_lim) hr_lim
      (Eventually.of_forall fun n ↦ Metric.mem_closedBall.mp (hc_ball (φ n) hy))⟩

/-- Attainment of the minimum enclosing ball of a $d$-simplex $K$: there exists
$c \in \mathbb{R}^d$ such that $K \subseteq \overline{B}(c, R_{K,\min})$. -/
theorem exists_closedBall_minContainmentRadius {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      K.closedInterior ⊆ Metric.closedBall c (minContainmentRadius K) :=
  let ⟨c, _, hc⟩ := exists_closedBall_minContainmentRadius_mem K; ⟨c, hc⟩

private lemma barycentric_parallel_axis {d n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin n → ℝ) (hw1 : ∑ i : Fin n, w i = 1) (x c : EuclideanSpace ℝ (Fin d))
    (hx : ∑ i : Fin n, w i • p i = x) :
    ∑ i : Fin n, w i * dist (p i) c ^ 2 =
      (∑ i : Fin n, w i * dist (p i) x ^ 2) + dist x c ^ 2 := by
  have hpt : ∀ i : Fin n, dist (p i) c ^ 2 =
      dist (p i) x ^ 2 + 2 * ⟪p i - x, x - c⟫ + dist x c ^ 2 := fun i ↦ by
    simp only [dist_eq_norm]; rw [show p i - c = (p i - x) + (x - c) by abel, norm_add_sq_real]
  simp_rw [hpt, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hsum_zero : ∑ i : Fin n, w i • (p i - x) = 0 := by
    simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, hx, ← Finset.sum_smul, hw1, one_smul, sub_self]
  have hcross : ∑ i : Fin n, w i * (2 * ⟪p i - x, x - c⟫) = 0 := by
    calc ∑ i : Fin n, w i * (2 * ⟪p i - x, x - c⟫)
        = 2 * ∑ i : Fin n, ⟪w i • (p i - x), x - c⟫ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [real_inner_smul_left]; ring
      _ = 2 * ⟪∑ i : Fin n, w i • (p i - x), x - c⟫ := by rw [sum_inner]
      _ = 0 := by rw [hsum_zero, inner_zero_left, mul_zero]
  rw [hcross, add_zero]

private lemma sum_barycentricCoord_smul_points {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), FiniteElement.barycentricCoord K i x • K.points i = x := by
  have hx := (FiniteElement.simplexAffineBasis K).affineCombination_coord_eq_self x
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    ((FiniteElement.simplexAffineBasis K).sum_coord_apply_eq_one x)] at hx
  simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply] using hx

/-- **Parallel-axis barycentric variance bound**: for every $x \in K$,
$\sum_{i=0}^d \lambda_{K,i}(x) \|p_{K,i} - x\|^2 \le R_{K,\min}^2$. -/
theorem sum_barycentric_dist_sq_le_minContainmentRadius_sq {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∀ x ∈ K.closedInterior,
      ∑ i : Fin (d + 1), FiniteElement.barycentricCoord K i x * dist (K.points i) x ^ 2 ≤
        (minContainmentRadius K) ^ 2 := by
  obtain ⟨c, hc⟩ := exists_closedBall_minContainmentRadius K
  intro x hx
  have hw0 := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx
  have hw1 := FiniteElement.sum_barycentricCoord K x
  have haxis := barycentric_parallel_axis K.points (fun i ↦ FiniteElement.barycentricCoord K i x)
    hw1 x c (sum_barycentricCoord_smul_points K x)
  have hbound : ∑ i : Fin (d + 1), FiniteElement.barycentricCoord K i x * dist (K.points i) c ^ 2 ≤
      (minContainmentRadius K) ^ 2 := by
    calc ∑ i : Fin (d + 1), FiniteElement.barycentricCoord K i x * dist (K.points i) c ^ 2
        ≤ ∑ i : Fin (d + 1),
            FiniteElement.barycentricCoord K i x * (minContainmentRadius K) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg
              (Metric.mem_closedBall.mp (hc (K.point_mem_closedInterior i))) 2) (hw0 i)
      _ = (minContainmentRadius K) ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
  nlinarith [sq_nonneg (dist x c)]

private lemma minContainmentCenter_mem_active_hull {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {c : EuclideanSpace ℝ (Fin d)}
    (hc_ball : K.closedInterior ⊆ Metric.closedBall c (minContainmentRadius K))
    (hR_pos : 0 < minContainmentRadius K) :
    ∃ α : Fin (d + 1) → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
      (∑ i, α i • K.points i = c) ∧
      (∀ i, 0 < α i → dist (K.points i) c = minContainmentRadius K) := by
  classical
  set R := minContainmentRadius K
  let I : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ dist (K.points i) c = R)
  have hlt_of_notMem : ∀ i : Fin (d + 1), i ∉ I → dist (K.points i) c < R := fun i hi ↦
    lt_of_le_of_ne (Metric.mem_closedBall.mp (hc_ball (K.point_mem_closedInterior i)))
      (by simpa [I] using hi)
  have hsub_ball : ∀ c' : EuclideanSpace ℝ (Fin d), ∀ M' : ℝ,
      (∀ i, dist (K.points i) c' ≤ M') → 0 ≤ M' →
      K.closedInterior ⊆ Metric.closedBall c' M' := fun c' M' hle _ ↦ by
    rw [← K.closedSimplex_eq_closedInterior, K.closedSimplex_def]
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact Metric.mem_closedBall.mpr (hle i))
      (convex_closedBall c' M')
  have hI_ne : I.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist (K.points i) c)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ dist (K.points i) c)
    have hM_lt : M < R := by
      change (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist (K.points i) c)) < R
      rw [hi₀]; exact hlt_of_notMem i₀ (by simp [hempty])
    have hM_nn : 0 ≤ M := dist_nonneg.trans (Finset.le_sup' (fun i ↦ dist (K.points i) c)
      (Finset.mem_univ 0))
    linarith [minContainmentRadius_le_of_subset_closedBall hM_nn
      (hsub_ball c M (fun i ↦ Finset.le_sup' (fun j ↦ dist (K.points j) c)
        (Finset.mem_univ i)) hM_nn)]
  let P : Finset (EuclideanSpace ℝ (Fin d)) := I.image K.points
  have hP_ne : (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
    let ⟨i₀, hi₀⟩ := hI_ne
    ⟨K.points i₀, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi₀))⟩
  have hc_in_hull : c ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) := by
    by_contra hc_not
    obtain ⟨w, hw_mem, hw_obt, -⟩ := exists_convex_proj_obtuse hP_ne
      (P.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _) c
    have hcw_ne : w ≠ c := fun h ↦ hc_not (h ▸ hw_mem)
    let δ : ℝ := ‖w - c‖ ^ 2
    have hδ : 0 < δ := sq_pos_of_pos (norm_sub_pos_iff.mpr hcw_ne)
    have hact_in : ∀ i ∈ I, δ ≤ ⟪K.points i - c, w - c⟫ := fun i hi ↦ by
      have hobt := hw_obt (K.points i)
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
      have h1 : ⟪K.points i - w, w - c⟫ = -⟪c - w, K.points i - w⟫ := by
        rw [← neg_sub c w, inner_neg_right, real_inner_comm]
      rw [show K.points i - c = (K.points i - w) + (w - c) by abel, inner_add_left, h1]
      dsimp [δ]; rw [← real_inner_self_eq_norm_sq]; linarith
    let J := Finset.univ \ I
    let gap : ℝ := if hJ : J.Nonempty then J.inf' hJ (fun i ↦ R - dist (K.points i) c) else R
    have hgap_pos : 0 < gap := by
      dsimp [gap]; split_ifs with hJ
      · exact (Finset.lt_inf'_iff _).mpr fun i hi ↦
          sub_pos.mpr (hlt_of_notMem i (Finset.mem_sdiff.mp hi).2)
      · exact hR_pos
    let t : ℝ := min (1 / 2) (gap / (2 * ‖w - c‖ + 1))
    have ht0 : 0 < t := lt_min (by positivity) (div_pos hgap_pos (by positivity))
    let c' : EuclideanSpace ℝ (Fin d) := c + t • (w - c)
    have hstrict : ∀ i : Fin (d + 1), dist (K.points i) c' < R := fun i ↦ by
      by_cases hi : i ∈ I
      · have hiR : ‖K.points i - c‖ = R := by
          rw [← dist_eq_norm]; exact (Finset.mem_filter.mp hi).2
        have hsq : ‖K.points i - c'‖ ^ 2 < R ^ 2 := by
          rw [show K.points i - c' = (K.points i - c) - t • (w - c) by dsimp [c']; abel,
            norm_sub_sq_real, hiR, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
            mul_pow]
          have hin := hact_in i hi; dsimp [δ] at hin
          have ht1 : t ≤ 1 / 2 := min_le_left _ _
          have hwc_pos : 0 < ‖w - c‖ ^ 2 := hδ
          have h1 : t * ‖w - c‖ ^ 2 ≤ t * ⟪K.points i - c, w - c⟫ :=
            mul_le_mul_of_nonneg_left hin ht0.le
          have h2 : t ^ 2 * ‖w - c‖ ^ 2 ≤ (1 / 2 : ℝ) * (t * ‖w - c‖ ^ 2) := by
            rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_right ht1 (by positivity)
          have h3 : 0 < t * ‖w - c‖ ^ 2 := mul_pos ht0 hwc_pos
          linarith
        rw [dist_eq_norm]; nlinarith [norm_nonneg (K.points i - c')]
      · have hiJ : i ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have hgi : gap ≤ R - dist (K.points i) c := by
          dsimp [gap]; rw [dite_eq_left ⟨i, hiJ⟩]; exact Finset.inf'_le _ hiJ
        have hstep : dist c c' < gap := by
          rw [dist_eq_norm, show c - c' = -(t • (w - c)) by dsimp [c']; abel, norm_neg, norm_smul,
            Real.norm_of_nonneg ht0.le]
          calc t * ‖w - c‖ ≤ (gap / (2 * ‖w - c‖ + 1)) * ‖w - c‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
            _ < (gap / (2 * ‖w - c‖ + 1)) * (2 * ‖w - c‖ + 1) :=
                mul_lt_mul_of_pos_left (by linarith [norm_nonneg (w - c)]) (by positivity)
            _ = gap := div_mul_cancel₀ _ (by positivity)
        linarith [dist_triangle (K.points i) c c']
    let M' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist (K.points i) c')
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ dist (K.points i) c')
    have hM'_nn : 0 ≤ M' := dist_nonneg.trans (Finset.le_sup' (fun i ↦ dist (K.points i) c')
      (Finset.mem_univ 0))
    have hM'_lt : M' < R := by rw [show M' = dist (K.points i₁) c' from hi₁]; exact hstrict i₁
    linarith [minContainmentRadius_le_of_subset_closedBall hM'_nn
      (hsub_ball c' M' (fun i ↦ Finset.le_sup' (fun j ↦ dist (K.points j) c')
        (Finset.mem_univ i)) hM'_nn)]
  obtain ⟨β, hβ0, hβ1, hβc⟩ := Finset.mem_convexHull'.mp hc_in_hull
  let α : Fin (d + 1) → ℝ := fun i ↦ if i ∈ I then β (K.points i) else 0
  have hα_sum_eq : ∑ i ∈ I, β (K.points i) = ∑ p ∈ P, β p :=
    (Finset.sum_image (f := β) (g := K.points) (fun _ _ _ _ h ↦ K.independent.injective h)).symm
  have hα_smul_eq : ∑ i ∈ I, β (K.points i) • K.points i = ∑ p ∈ P, β p • p :=
    (Finset.sum_image (f := fun p ↦ β p • p) (g := K.points)
      (fun _ _ _ _ h ↦ K.independent.injective h)).symm
  refine ⟨α, fun i ↦ ?_, ?_, ?_, fun i hαi ↦ ?_⟩
  · dsimp [α]; split_ifs with hi
    · exact hβ0 _ (Finset.mem_image_of_mem _ hi)
    · exact le_rfl
  · have hs : ∑ i : Fin (d + 1), α i = ∑ i ∈ I, β (K.points i) := by simp [α]
    rw [hs, hα_sum_eq, hβ1]
  · have hs : ∑ i : Fin (d + 1), α i • K.points i = ∑ i ∈ I, β (K.points i) • K.points i := by
      simp [α, ite_smul]
    rw [hs, hα_smul_eq, hβc]
  · by_contra hne
    have hni : i ∉ I := fun hi ↦ hne (Finset.mem_filter.mp hi).2
    simp [α, hni] at hαi

/-- **Rajan's Delaunay Min-Containment Radius Optimality**: on a common vertex set $S \subseteq
\mathbb{R}^d$, any standard Delaunay mesh $T_{\mathrm{del}}$ minimizes the maximum min-containment
radius relative to every triangulation $T'$ with vertices in $S$ covering $T_{\mathrm{del}}$. -/
theorem sup_minContainmentRadius_le_of_isStandardDelaunayMesh {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    {T_del T' : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hDel : IsStandardDelaunayMesh S T_del) (h_del : T_del.Nonempty) (h' : T'.Nonempty)
    (hV' : ∀ K' ∈ T', simplexVertexSet K' ⊆ S)
    (hCov : (⋃ K ∈ T_del, K.closedInterior) ⊆ (⋃ K' ∈ T', K'.closedInterior)) :
    T_del.sup' h_del minContainmentRadius ≤ T'.sup' h' minContainmentRadius := by
  rw [Finset.sup'_le_iff]
  intro K hK
  rcases eq_or_lt_of_le (minContainmentRadius_nonneg K) with hR0 | hR_pos
  · obtain ⟨K'₀, hK'₀⟩ := h'
    exact hR0.symm.trans_le ((minContainmentRadius_nonneg K'₀).trans
      (Finset.le_sup' minContainmentRadius hK'₀))
  · obtain ⟨cK, hcK_mem, hcK_ball⟩ := exists_closedBall_minContainmentRadius_mem K
    obtain ⟨α, hα0, hα1, hαc, hα_act⟩ := minContainmentCenter_mem_active_hull K hcK_ball hR_pos
    obtain ⟨c_del, R_del, hR_del0, hon_del, hout_del⟩ := hDel K hK
    obtain ⟨K', hK', hcK_in_K'⟩ := mem_iUnion₂.mp (hCov (mem_biUnion hK hcK_mem))
    have haxis1 := barycentric_parallel_axis K.points α hα1 cK c_del hαc
    have hK_lhs : ∑ i : Fin (d + 1), α i * dist (K.points i) c_del ^ 2 = R_del ^ 2 := by
      simp_rw [hon_del, ← Finset.sum_mul, hα1, one_mul]
    have hK_rhs : ∑ i : Fin (d + 1), α i * dist (K.points i) cK ^ 2 =
        (minContainmentRadius K) ^ 2 := by
      have hterm : ∀ i : Fin (d + 1), α i * dist (K.points i) cK ^ 2 =
          α i * (minContainmentRadius K) ^ 2 := fun i ↦ by
        rcases eq_or_lt_of_le (hα0 i) with h0 | hpos
        · simp [← h0]
        · rw [hα_act i hpos]
      simp_rw [hterm, ← Finset.sum_mul, hα1, one_mul]
    let μ : Fin (d + 1) → ℝ := fun j ↦ FiniteElement.barycentricCoord K' j cK
    have hμ0 := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K' cK).mp hcK_in_K'
    have hμ1 := FiniteElement.sum_barycentricCoord K' cK
    have haxis2 := barycentric_parallel_axis K'.points μ hμ1 cK c_del
      (sum_barycentricCoord_smul_points K' cK)
    have hdel_le : R_del ^ 2 ≤ ∑ j : Fin (d + 1), μ j * dist (K'.points j) c_del ^ 2 := by
      calc R_del ^ 2 = ∑ j : Fin (d + 1), μ j * R_del ^ 2 := by rw [← Finset.sum_mul, hμ1, one_mul]
        _ ≤ ∑ j : Fin (d + 1), μ j * dist (K'.points j) c_del ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hR_del0
                (hout_del _ (hV' K' hK' (point_mem_simplexVertexSet K' j))) 2) (hμ0 j)
    have hvar_K' := sum_barycentric_dist_sq_le_minContainmentRadius_sq K' cK hcK_in_K'
    have hsq_le : (minContainmentRadius K) ^ 2 ≤ (minContainmentRadius K') ^ 2 := by
      linarith [haxis1, hK_lhs, hK_rhs, haxis2, hdel_le, hvar_K']
    exact ((sq_le_sq₀ (minContainmentRadius_nonneg K) (minContainmentRadius_nonneg K')).mp
      hsq_le).trans (Finset.le_sup' minContainmentRadius hK')

/-- Local affine Lagrange interpolant $\mathcal{L}_g(x) = \sum_{i=0}^d \lambda_{K,i}(x)\,g(p_{K,i})$
of $g \colon \mathbb{R}^d \to \mathbb{R}$ on a $d$-simplex $K$. -/
noncomputable def simplexAffineInterp {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin (d + 1), FiniteElement.barycentricCoord K i x * g (K.points i)

/-- Definitional unfolding of `simplexAffineInterp`. -/
theorem simplexAffineInterp_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexAffineInterp K g x =
      ∑ i : Fin (d + 1), FiniteElement.barycentricCoord K i x * g (K.points i) := rfl

/-- Nodal interpolation property at every vertex of $K$. -/
@[simp, grind =] theorem simplexAffineInterp_vertex {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin (d + 1)) :
    simplexAffineInterp K g (K.points i) = g (K.points i) := by
  simp [simplexAffineInterp_def, FiniteElement.barycentricCoord_apply_vertex]

private noncomputable def simplexAffineInterpMap {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  ∑ i : Fin (d + 1), g (K.points i) • FiniteElement.barycentricCoord K i

private lemma simplexAffineInterpMap_apply {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexAffineInterpMap K g x = simplexAffineInterp K g x := by
  change (∑ i : Fin (d + 1), g (K.points i) • FiniteElement.barycentricCoord K i) x = _
  have hsum : ∀ s : Finset (Fin (d + 1)),
      (∑ i ∈ s, g (K.points i) • FiniteElement.barycentricCoord K i) x =
        ∑ i ∈ s, FiniteElement.barycentricCoord K i x * g (K.points i) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih, mul_comm]
  exact hsum Finset.univ

/-- `simplexAffineInterp K g` is continuous on $\mathbb{R}^d$. -/
theorem continuous_simplexAffineInterp {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (simplexAffineInterp K g) := by
  simpa only [← funext (simplexAffineInterpMap_apply K g)] using
    (simplexAffineInterpMap K g).continuous_of_finiteDimensional

/-- Global piecewise-linear mesh interpolant $\mathcal{L}_{[g]}$ on a mesh $T$. -/
noncomputable def meshLinearInterp {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let _ := Classical.propDecidable (∃ K ∈ T, x ∈ K.closedInterior)
  if hx : ∃ K ∈ T, x ∈ K.closedInterior then simplexAffineInterp hx.choose g x else 0

/-- On any conforming pseudo-manifold mesh $T$, `meshLinearInterp T g` agrees with
`simplexAffineInterp K g` on every cell $K \in T$. -/
theorem IsPseudoManifoldMesh.meshLinearInterp_eq_simplexAffineInterp {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ T)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K.closedInterior) :
    meshLinearInterp T g x = simplexAffineInterp K g x := by
  have hex : ∃ K' ∈ T, x ∈ K'.closedInterior := ⟨K, hK, hx⟩
  rw [meshLinearInterp]
  rw [dite_eq_left hex]
  set K₁ := hex.choose; obtain ⟨hK₁, hx₁⟩ := hex.choose_spec
  have hx_inter : x ∈ K₁.closedInterior ∩ K.closedInterior := ⟨hx₁, hx⟩
  rw [hMesh.conforming K₁ hK₁ K hK] at hx_inter
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | simplexAffineInterpMap K₁ g y = simplexAffineInterpMap K g y}
  have hE_conv : Convex ℝ E := fun y₁ hy₁ y₂ hy₂ a b _ _ hab ↦ by
    have h1 : simplexAffineInterpMap K₁ g y₁ = simplexAffineInterpMap K g y₁ := hy₁
    have h2 : simplexAffineInterpMap K₁ g y₂ = simplexAffineInterpMap K g y₂ := hy₂
    have hw : ∑ i : Fin 2, (![a, b] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two, hab]
    have hc : Finset.univ.affineCombination ℝ ![y₁, y₂] ![a, b] = a • y₁ + b • y₂ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two]; simp
    have hm₁ := Finset.univ.map_affineCombination ![y₁, y₂] ![a, b] hw (simplexAffineInterpMap K₁ g)
    have hm₂ := Finset.univ.map_affineCombination ![y₁, y₂] ![a, b] hw (simplexAffineInterpMap K g)
    change simplexAffineInterpMap K₁ g (a • y₁ + b • y₂) =
      simplexAffineInterpMap K g (a • y₁ + b • y₂)
    rw [← hc, hm₁, hm₂, Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h1, h2]
  have hsub : convexHull ℝ
      ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
        (simplexVertexSet K₁ ∩ simplexVertexSet K : Finset (EuclideanSpace ℝ (Fin d)))) :
        Set (EuclideanSpace ℝ (Fin d))) ⊆ E := convexHull_min (fun v hv ↦ by
    classical
    have hv' : v ∈ simplexVertexSet K₁ ∩ simplexVertexSet K := by convert Finset.mem_coe.mp hv
    obtain ⟨i₁, rfl⟩ := mem_simplexVertexSet_iff.mp (Finset.mem_inter.mp hv').1
    obtain ⟨i₂, hi₂⟩ := mem_simplexVertexSet_iff.mp (Finset.mem_inter.mp hv').2
    change simplexAffineInterpMap K₁ g (K₁.points i₁) =
      simplexAffineInterpMap K g (K₁.points i₁)
    rw [simplexAffineInterpMap_apply, simplexAffineInterp_vertex, ← hi₂,
      simplexAffineInterpMap_apply, simplexAffineInterp_vertex]) hE_conv
  simpa only [E, mem_ofPred_eq, simplexAffineInterpMap_apply] using hsub hx_inter

/-- Nodal exactness of `meshLinearInterp T g` at every mesh vertex $p \in S$. -/
theorem IsPseudoManifoldMesh.meshLinearInterp_vertex {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) :
    meshLinearInterp T g p = g p := by
  classical
  have hbi : p ∈ T.biUnion simplexVertexSet := by
    have heq : T.biUnion simplexVertexSet = S := by convert hMesh.vertices_eq
    exact heq.symm ▸ hp
  obtain ⟨K, hK, hpK⟩ := Finset.mem_biUnion.mp hbi
  obtain ⟨i, rfl⟩ := mem_simplexVertexSet_iff.mp hpK
  rw [hMesh.meshLinearInterp_eq_simplexAffineInterp g hK (K.point_mem_closedInterior i),
    simplexAffineInterp_vertex]

/-- Euclidean $d$-hypervolume $|K| = \mathrm{vol}(K)$ of a $d$-simplex $K$. -/
noncomputable def simplexVol {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  volume.real K.closedInterior

/-- Definitional unfolding of `simplexVol`. -/
theorem simplexVol_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexVol K = volume.real K.closedInterior := rfl

/-- `simplexVol K` is nonnegative for every $d$-simplex $K$. -/
theorem simplexVol_nonneg {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 ≤ simplexVol K := ENNReal.toReal_nonneg

/-- For $d \ge 1$, every $d$-simplex $K$ in $\mathbb{R}^d$ has $|K| > 0$. -/
theorem simplexVol_pos {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : 0 < simplexVol K := by
  rw [simplexVol_def]
  exact ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume (FiniteElement.simplexIncenter K)
      (FiniteElement.simplexInradius_pos K)).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans
        (FiniteElement.closedBall_simplexIncenter_subset_closedInterior K)))).ne'
    (FiniteElement.isCompact_closedInterior K).measure_lt_top.ne

/-- Rajan's unnormalized weighted squared-edge-length functional $\Theta(T)$. -/
noncomputable def rajanFunctional {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : ℝ :=
  ∑ K ∈ T, (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
    ⟪simplexEdge K i j, simplexEdge K i j⟫) * simplexVol K

/-- Definitional unfolding of `rajanFunctional`. -/
theorem rajanFunctional_def {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    rajanFunctional T =
      ∑ K ∈ T, (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪simplexEdge K i j, simplexEdge K i j⟫) * simplexVol K := rfl

/-- `rajanFunctional T` is always nonnegative. -/
theorem rajanFunctional_nonneg {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : 0 ≤ rajanFunctional T :=
  Finset.sum_nonneg fun K _ ↦ mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
    (simplexVol_nonneg K)

/-- For $d \ge 1$ and $T \ne \emptyset$, `0 < rajanFunctional T`. -/
theorem rajanFunctional_pos {d : ℕ} [NeZero d]
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} (hT : T.Nonempty) :
    0 < rajanFunctional T := by
  refine Finset.sum_pos (fun K _ ↦ ?_) hT
  let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
  have h1_lt : (0 : Fin (d + 1)) < i₁ := Fin.mk_lt_mk.mpr (Nat.zero_lt_one)
  have hedge_ne : simplexEdge K i₁ 0 ≠ 0 :=
    sub_ne_zero.mpr (K.independent.injective.ne (by simp [i₁, Fin.ext_iff]))
  have hterm : 0 < ⟪simplexEdge K i₁ 0, simplexEdge K i₁ 0⟫ :=
    real_inner_self_pos.mpr hedge_ne
  have h0_mem : (0 : Fin (d + 1)) ∈ Finset.univ.filter (· < i₁) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h1_lt⟩
  let edgeSqSum : Fin (d + 1) → ℝ := fun i ↦
    ∑ j ∈ Finset.univ.filter (· < i), ⟪simplexEdge K i j, simplexEdge K i j⟫
  have hinner_sum : ⟪simplexEdge K i₁ 0, simplexEdge K i₁ 0⟫ ≤ edgeSqSum i₁ :=
    Finset.single_le_sum (fun _ _ ↦ real_inner_self_nonneg) h0_mem
  have houter_sum : edgeSqSum i₁ ≤ ∑ i : Fin (d + 1), edgeSqSum i :=
    Finset.single_le_sum (f := edgeSqSum)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg) (Finset.mem_univ i₁)
  exact mul_pos (lt_of_lt_of_le hterm (hinner_sum.trans houter_sum)) (simplexVol_pos K)

/-- Rajan's normalized functional $\widehat{\Theta}(T) = \Theta(T) / ((d+1)(d+2))$. -/
noncomputable def rajanNormalizedFunctional {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : ℝ :=
  rajanFunctional T / (((d : ℝ) + 1) * ((d : ℝ) + 2))

/-- Definitional unfolding of `rajanNormalizedFunctional`. -/
theorem rajanNormalizedFunctional_def {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    rajanNormalizedFunctional T = rajanFunctional T / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := rfl

/-- Order equivalence $\widehat{\Theta}(T_1) \le \widehat{\Theta}(T_2) \iff
\Theta(T_1) \le \Theta(T_2)$. -/
@[simp, grind =] theorem rajanNormalizedFunctional_le_iff {d : ℕ}
    (T₁ T₂ : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    rajanNormalizedFunctional T₁ ≤ rajanNormalizedFunctional T₂ ↔
      rajanFunctional T₁ ≤ rajanFunctional T₂ := by
  rw [rajanNormalizedFunctional_def, rajanNormalizedFunctional_def]
  exact div_le_div_iff_of_pos_right (by positivity)

private lemma simplexAffineInterp_norm_sq_sub_eq_sum_barycentric_edge_sq {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    simplexAffineInterp K (fun y ↦ ‖y‖ ^ 2) x - ‖x‖ ^ 2 =
      ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        FiniteElement.barycentricCoord K i x * FiniteElement.barycentricCoord K j x *
          ⟪simplexEdge K i j, simplexEdge K i j⟫ := by
  let w : Fin (d + 1) → ℝ := fun i ↦ FiniteElement.barycentricCoord K i x
  have hw1 : ∑ i : Fin (d + 1), w i = 1 := FiniteElement.sum_barycentricCoord K x
  have hx : ∑ i : Fin (d + 1), w i • K.points i = x := sum_barycentricCoord_smul_points K x
  have h0 := barycentric_parallel_axis K.points w hw1 x 0 hx
  simp only [dist_zero_right] at h0
  have hdiff : simplexAffineInterp K (fun y ↦ ‖y‖ ^ 2) x - ‖x‖ ^ 2 =
      ∑ i : Fin (d + 1), w i * dist (K.points i) x ^ 2 := by
    rw [simplexAffineInterp_def]; dsimp only [w]; linarith
  have hdouble : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      w i * w j * dist (K.points j) (K.points i) ^ 2 =
      2 * ∑ i : Fin (d + 1), w i * dist (K.points i) x ^ 2 := by
    have hi_eq : ∀ i : Fin (d + 1),
        ∑ j : Fin (d + 1), w i * w j * dist (K.points j) (K.points i) ^ 2 =
        w i * ((∑ j : Fin (d + 1), w j * dist (K.points j) x ^ 2) +
          dist (K.points i) x ^ 2) := fun i ↦ by
      have haxis := barycentric_parallel_axis K.points w hw1 x (K.points i) hx
      rw [dist_comm x (K.points i)] at haxis
      simp_rw [mul_assoc, ← Finset.mul_sum, haxis]
    simp_rw [hi_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    ring
  let L := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.2 < p.1)
  let U := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.1 < p.2)
  let D := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.1 = p.2)
  let g : Fin (d + 1) × Fin (d + 1) → ℝ := fun p ↦
    w p.1 * w p.2 * dist (K.points p.2) (K.points p.1) ^ 2
  have hpart : (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))) = (L ∪ U) ∪ D := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, L, U, D]
    rcases lt_trichotomy b a with h | h | h
    · exact iff_of_true trivial (Or.inl (Or.inl h))
    · exact iff_of_true trivial (Or.inr h.symm)
    · exact iff_of_true trivial (Or.inl (Or.inr h))
  have hdLU : Disjoint L U := Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdD : Disjoint (L ∪ U) D := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, U, D] at h1 h2
    rcases h1 with h | h
    · exact absurd h2 (ne_of_gt h)
    · exact absurd h2 (ne_of_lt h)
  have hU_eq : ∑ p ∈ U, g p = ∑ p ∈ L, g p := by
    refine Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [L, U] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [L, U] using hp, Prod.swap_swap p⟩)
      (fun p _ ↦ ?_)
    dsimp only [g, Prod.swap]
    rw [dist_comm (K.points p.1) (K.points p.2)]
    ring
  have hD_zero : ∑ p ∈ D, g p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      simp [g, heq]
  have hprod_sum : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), g (i, j) = 2 * ∑ p ∈ L, g p := by
    rw [← Fintype.sum_prod_type g, hpart, Finset.sum_union hdD, Finset.sum_union hdLU,
      hU_eq, hD_zero]
    ring
  have hL_eq : ∑ p ∈ L, g p =
      ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        w i * w j * ⟪simplexEdge K i j, simplexEdge K i j⟫ := by
    have h1 : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), g (i, j) = ∑ p ∈ L, g p := by
      calc ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), g (i, j)
          = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), if j < i then g (i, j) else 0 := by
              simp_rw [Finset.sum_filter]
        _ = ∑ p : Fin (d + 1) × Fin (d + 1), if p.2 < p.1 then g p else 0 :=
              (Fintype.sum_prod_type (fun p : Fin (d + 1) × Fin (d + 1) ↦
                if p.2 < p.1 then g p else 0)).symm
        _ = ∑ p ∈ L, g p := by rw [Finset.sum_filter]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [← norm_simplexEdge, real_inner_self_eq_norm_sq]
  rw [hdiff]
  dsimp only [g] at hprod_sum hL_eq
  linarith

private lemma barycentricCoord_comp_affineSimplexChart {d : ℕ}
    (K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hvert : ∀ r : Fin (d + 1), φ (K₁.points r) = K₂.points r)
    (i : Fin (d + 1)) (u : EuclideanSpace ℝ (Fin d)) :
    FiniteElement.barycentricCoord K₂ i (φ u) = FiniteElement.barycentricCoord K₁ i u := by
  have hu : Finset.univ.affineCombination ℝ K₁.points
      (fun r ↦ FiniteElement.barycentricCoord K₁ r u) = u := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis K₁).affineCombination_coord_eq_self u
  have hw : ∑ r : Fin (d + 1), FiniteElement.barycentricCoord K₁ r u = 1 :=
    FiniteElement.sum_barycentricCoord K₁ u
  let ψ₁ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    (FiniteElement.barycentricCoord K₂ i).comp φ.toAffineMap
  let ψ₂ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := FiniteElement.barycentricCoord K₁ i
  have hm₁ := Finset.univ.map_affineCombination K₁.points
    (fun r ↦ FiniteElement.barycentricCoord K₁ r u) hw ψ₁
  have hm₂ := Finset.univ.map_affineCombination K₁.points
    (fun r ↦ FiniteElement.barycentricCoord K₁ r u) hw ψ₂
  have hagree : (ψ₁ ∘ K₁.points) = (ψ₂ ∘ K₁.points) := by
    ext r
    simp only [Function.comp_apply, ψ₁, ψ₂, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap,
      hvert r, FiniteElement.barycentricCoord_apply_vertex]
  calc FiniteElement.barycentricCoord K₂ i (φ u) = ψ₁ u := rfl
    _ = ψ₁ (Finset.univ.affineCombination ℝ K₁.points
          (fun r ↦ FiniteElement.barycentricCoord K₁ r u)) := by rw [hu]
    _ = Finset.univ.affineCombination ℝ (ψ₁ ∘ K₁.points)
          (fun r ↦ FiniteElement.barycentricCoord K₁ r u) := hm₁
    _ = Finset.univ.affineCombination ℝ (ψ₂ ∘ K₁.points)
          (fun r ↦ FiniteElement.barycentricCoord K₁ r u) := by rw [hagree]
    _ = ψ₂ (Finset.univ.affineCombination ℝ K₁.points
          (fun r ↦ FiniteElement.barycentricCoord K₁ r u)) := hm₂.symm
    _ = FiniteElement.barycentricCoord K₁ i u := by rw [hu]

private lemma barycentricCoord_reindex {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : Fin (d + 1) ≃ Fin (d + 1))
    (r : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) :
    FiniteElement.barycentricCoord (K.reindex e) r y =
      FiniteElement.barycentricCoord K (e.symm r) y := by
  have hy : Finset.univ.affineCombination ℝ (K.reindex e).points
      (fun s ↦ FiniteElement.barycentricCoord (K.reindex e) s y) = y := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis (K.reindex e)).affineCombination_coord_eq_self y
  have hw : ∑ s : Fin (d + 1), FiniteElement.barycentricCoord (K.reindex e) s y = 1 :=
    FiniteElement.sum_barycentricCoord (K.reindex e) y
  let ψ₁ := FiniteElement.barycentricCoord (K.reindex e) r
  let ψ₂ := FiniteElement.barycentricCoord K (e.symm r)
  have hagree : (ψ₁ ∘ (K.reindex e).points) = (ψ₂ ∘ (K.reindex e).points) := by
    ext s
    rw [Function.comp_apply, Function.comp_apply, FiniteElement.barycentricCoord_apply_vertex,
      Affine.Simplex.reindex_points, Function.comp_apply,
      FiniteElement.barycentricCoord_apply_vertex]
    simp only [e.symm.injective.eq_iff]
  calc ψ₁ y = ψ₁ (Finset.univ.affineCombination ℝ (K.reindex e).points
          (fun s ↦ FiniteElement.barycentricCoord (K.reindex e) s y)) := by rw [hy]
    _ = Finset.univ.affineCombination ℝ (ψ₁ ∘ (K.reindex e).points)
          (fun s ↦ FiniteElement.barycentricCoord (K.reindex e) s y) :=
        Finset.univ.map_affineCombination _ _ hw ψ₁
    _ = Finset.univ.affineCombination ℝ (ψ₂ ∘ (K.reindex e).points)
          (fun s ↦ FiniteElement.barycentricCoord (K.reindex e) s y) := by rw [hagree]
    _ = ψ₂ (Finset.univ.affineCombination ℝ (K.reindex e).points
          (fun s ↦ FiniteElement.barycentricCoord (K.reindex e) s y)) :=
        (Finset.univ.map_affineCombination _ _ hw ψ₂).symm
    _ = ψ₂ y := by rw [hy]

private lemma closedInterior_reindex_eq {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : Fin (d + 1) ≃ Fin (d + 1)) :
    (K.reindex e).closedInterior = K.closedInterior := by
  rw [← (K.reindex e).closedSimplex_eq_closedInterior, ← K.closedSimplex_eq_closedInterior,
    (K.reindex e).closedSimplex_def, K.closedSimplex_def]
  congr 1
  ext x
  simp only [Affine.Simplex.reindex_points, Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, hr⟩, fun ⟨s, hs⟩ ↦ ⟨e s, by simp [hs]⟩⟩

private lemma abs_det_simplexChart_refSimplex_reindex {d : ℕ} [NeZero d]
    (e : Fin (d + 1) ≃ Fin (d + 1)) :
    |LinearMap.det (FiniteElement.simplexChart
      ((FiniteElement.refSimplex d).reindex e)).linear.toLinearMap| = 1 := by
  let Ke := (FiniteElement.refSimplex d).reindex e
  have hvol_eq : simplexVol Ke = simplexVol (FiniteElement.refSimplex d) := by
    rw [simplexVol_def, simplexVol_def, closedInterior_reindex_eq]
  have hchg := FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul Ke (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, ← simplexVol_def] at hchg
  rw [hvol_eq] at hchg
  have hpos := (simplexVol_pos (FiniteElement.refSimplex d)).ne'
  exact mul_right_cancel₀ hpos (hchg.symm.trans (one_mul _).symm)

private lemma setIntegral_refSimplex_barycentricCoord_mul_eq {d : ℕ} [NeZero d]
    {i j : Fin (d + 1)} (hij : i ≠ j) :
    ∫ u in (FiniteElement.refSimplex d).closedInterior,
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) i u *
        FiniteElement.barycentricCoord (FiniteElement.refSimplex d) j u =
    ∫ u in (FiniteElement.refSimplex d).closedInterior,
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 u *
        FiniteElement.barycentricCoord (FiniteElement.refSimplex d)
          ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ u := by
  let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
  have h01 : (0 : Fin (d + 1)) ≠ i₁ := by simp [i₁, Fin.ext_iff]
  let e₁ := Equiv.swap (0 : Fin (d + 1)) i
  let e := (e₁.trans (Equiv.swap (e₁ i₁) j)).symm
  have he0 : e.symm 0 = i := by
    have h1 : e₁ 0 = i := Equiv.swap_apply_left 0 i
    have h2 : i ≠ e₁ i₁ := by
      intro h
      have h3 := Equiv.injective e₁ (h1.trans h)
      exact h01 h3
    simp [e, h1, Equiv.swap_apply_of_ne_of_ne h2 hij]
  have he1 : e.symm i₁ = j := by
    simp [e, Equiv.swap_apply_left]
  let Ke := (FiniteElement.refSimplex d).reindex e
  let φ := FiniteElement.simplexChart Ke
  have hvert_Ke : ∀ r : Fin (d + 1), φ ((FiniteElement.refSimplex d).points r) = Ke.points r :=
    fun r ↦ FiniteElement.simplexChart_apply_vertex Ke r
  have hpull : ∀ r : Fin (d + 1), ∀ u : EuclideanSpace ℝ (Fin d),
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) (e.symm r) (φ u) =
        FiniteElement.barycentricCoord (FiniteElement.refSimplex d) r u := fun r u ↦ by
    have h1 := barycentricCoord_comp_affineSimplexChart (FiniteElement.refSimplex d) Ke φ
      hvert_Ke r u
    have h2 := barycentricCoord_reindex (FiniteElement.refSimplex d) e r (φ u)
    rw [← h2, h1]
  have hchg := FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul Ke
    (fun x ↦ FiniteElement.barycentricCoord (FiniteElement.refSimplex d) i x *
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) j x)
  rw [closedInterior_reindex_eq, abs_det_simplexChart_refSimplex_reindex e, one_mul] at hchg
  rw [hchg]
  refine setIntegral_congr_fun
    (FiniteElement.isClosed_closedInterior (FiniteElement.refSimplex d)).measurableSet
    fun u _ ↦ ?_
  rw [← he0, ← he1, hpull 0 u, hpull i₁ u]

private lemma setIntegral_refSimplex_barycentricCoord_zero_mul_one_pos {d : ℕ} [NeZero d] :
    0 < ∫ u in (FiniteElement.refSimplex d).closedInterior,
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 u *
        FiniteElement.barycentricCoord (FiniteElement.refSimplex d)
          ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ u := by
  let KHat := (FiniteElement.refSimplex d).closedInterior
  let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 u *
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) i₁ u
  have hf_cont : Continuous f :=
    (FiniteElement.barycentricCoord
      (FiniteElement.refSimplex d) 0).continuous_of_finiteDimensional.mul
      (FiniteElement.barycentricCoord
        (FiniteElement.refSimplex d) i₁).continuous_of_finiteDimensional
  have hf_nn : ∀ u ∈ KHat, 0 ≤ f u := fun u hu ↦ by
    have h0 := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg
      (FiniteElement.refSimplex d) u).mp hu
    exact mul_nonneg (h0 0) (h0 i₁)
  obtain ⟨x₀, hx₀⟩ := FiniteElement.nonempty_interior_closedInterior (FiniteElement.refSimplex d)
  have hpos_coord : ∀ r : Fin (d + 1),
      0 < FiniteElement.barycentricCoord (FiniteElement.refSimplex d) r x₀ := fun r ↦ by
    have hnn := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg
      (FiniteElement.refSimplex d) x₀).mp (interior_subset hx₀) r
    refine lt_of_le_of_ne hnn (Ne.symm fun hzero ↦ ?_)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let g := FiniteElement.affineGrad
      (FiniteElement.barycentricCoord (FiniteElement.refSimplex d) r)
    have hg_ne : g ≠ 0 :=
      FiniteElement.affineGrad_barycentricCoord_ne_zero (FiniteElement.refSimplex d) r
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    let t : ℝ := δ / (2 * ‖g‖)
    have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
    let y : EuclideanSpace ℝ (Fin d) := x₀ - t • g
    have hy_mem : y ∈ KHat := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = -(t • g) by simp [y], norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖g‖ = δ / 2 := by dsimp [t]; field_simp [hg_pos.ne']
        _ < δ := half_lt_self hδ_pos))
    have hdiff := FiniteElement.inner_affineGrad_sub
      (FiniteElement.barycentricCoord (FiniteElement.refSimplex d) r) x₀ y
    rw [show y - x₀ = -(t • g) by simp [y], inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hzero] at hdiff
    have hy_nn := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg
      (FiniteElement.refSimplex d) y).mp hy_mem r
    have hprod_pos : 0 < t * ‖g‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hg_pos)
    linarith
  have hfx₀ : 0 < f x₀ := mul_pos (hpos_coord 0) (hpos_coord i₁)
  let U := interior KHat ∩ {u | 0 < f u}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hf_cont)
  have hU_sub : U ⊆ KHat := inter_subset_left.trans interior_subset
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀, hfx₀⟩
  have hsupp : Function.support f ∩ KHat ⊇ U := fun u hu ↦
    ⟨ne_of_gt hu.2, hU_sub hu⟩
  have hsupp_pos : 0 < volume (Function.support f ∩ KHat) :=
    hU_pos.trans_le (measure_mono hsupp)
  have hf_int : IntegrableOn f KHat volume :=
    hf_cont.continuousOn.integrableOn_compact
      (FiniteElement.isCompact_closedInterior (FiniteElement.refSimplex d))
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' (FiniteElement.isClosed_closedInterior
      (FiniteElement.refSimplex d)).measurableSet).2 (Eventually.of_forall hf_nn))
    hf_int).2 hsupp_pos

private noncomputable def rajanCellConst (d : ℕ) [NeZero d] : ℝ :=
  (∫ u in (FiniteElement.refSimplex d).closedInterior,
    FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 u *
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d)
        ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ u) /
    simplexVol (FiniteElement.refSimplex d)

private lemma rajanCellConst_pos (d : ℕ) [NeZero d] : 0 < rajanCellConst d :=
  div_pos setIntegral_refSimplex_barycentricCoord_zero_mul_one_pos
    (simplexVol_pos (FiniteElement.refSimplex d))

private lemma integral_finset_sum' {d : ℕ} {ι : Type*} (s : Finset ι)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ ∧
      (∫ x, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x, f i x ∂μ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact ⟨integrable_zero _ _ _, by simp⟩
    | insert a t ha ih =>
        intro ht
        have ha_int : Integrable (f a) μ := ht a (Finset.mem_insert_self a t)
        have hih := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
        simp only [Finset.sum_insert ha]
        exact ⟨ha_int.add hih.1, (integral_add ha_int hih.1).trans (by rw [hih.2])⟩
  exact (haux s hf).2

private lemma setIntegral_simplexAffineInterp_norm_sq_sub_eq {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∫ x in K.closedInterior, (simplexAffineInterp K (fun y ↦ ‖y‖ ^ 2) x - ‖x‖ ^ 2) =
      rajanCellConst d *
        (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ⟪simplexEdge K i j, simplexEdge K i j⟫) * simplexVol K := by
  let L := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.2 < p.1)
  have hK_cpt : IsCompact K.closedInterior := FiniteElement.isCompact_closedInterior K
  have hK_meas : MeasurableSet K.closedInterior := hK_cpt.isClosed.measurableSet
  have hrewrite : ∀ x : EuclideanSpace ℝ (Fin d),
      simplexAffineInterp K (fun y ↦ ‖y‖ ^ 2) x - ‖x‖ ^ 2 =
        ∑ p ∈ L, (FiniteElement.barycentricCoord K p.1 x *
          FiniteElement.barycentricCoord K p.2 x) *
          ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ := fun x ↦ by
    rw [simplexAffineInterp_norm_sq_sub_eq_sum_barycentric_edge_sq K x]
    calc ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          FiniteElement.barycentricCoord K i x * FiniteElement.barycentricCoord K j x *
            ⟪simplexEdge K i j, simplexEdge K i j⟫
        = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            if j < i then
              FiniteElement.barycentricCoord K i x * FiniteElement.barycentricCoord K j x *
                ⟪simplexEdge K i j, simplexEdge K i j⟫
            else 0 := by simp_rw [Finset.sum_filter]
      _ = ∑ p : Fin (d + 1) × Fin (d + 1),
            if p.2 < p.1 then
              FiniteElement.barycentricCoord K p.1 x * FiniteElement.barycentricCoord K p.2 x *
                ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫
            else 0 :=
          (Fintype.sum_prod_type (fun p : Fin (d + 1) × Fin (d + 1) ↦
            if p.2 < p.1 then
              FiniteElement.barycentricCoord K p.1 x * FiniteElement.barycentricCoord K p.2 x *
                ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫
            else 0)).symm
      _ = ∑ p ∈ L, (FiniteElement.barycentricCoord K p.1 x *
            FiniteElement.barycentricCoord K p.2 x) *
            ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ := by rw [Finset.sum_filter]
  have hint_prod : ∀ p ∈ L, IntegrableOn
      (fun x ↦ (FiniteElement.barycentricCoord K p.1 x *
        FiniteElement.barycentricCoord K p.2 x) *
        ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫)
      K.closedInterior volume := fun p _ ↦
    (((FiniteElement.barycentricCoord K p.1).continuous_of_finiteDimensional.mul
      (FiniteElement.barycentricCoord K p.2).continuous_of_finiteDimensional).mul
      continuous_const).continuousOn.integrableOn_compact hK_cpt
  have hvol_rel : |LinearMap.det (FiniteElement.simplexChart K).linear.toLinearMap| *
      simplexVol (FiniteElement.refSimplex d) = simplexVol K := by
    have hchg := FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul K
      (fun _ ↦ (1 : ℝ))
    simpa [setIntegral_const, smul_eq_mul, mul_one, ← simplexVol_def] using hchg.symm
  have hcell_pair : ∀ p ∈ L,
      ∫ x in K.closedInterior,
        (FiniteElement.barycentricCoord K p.1 x * FiniteElement.barycentricCoord K p.2 x) *
        ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ =
      rajanCellConst d * ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ * simplexVol K :=
    fun p hp ↦ by
      have hp_ne : p.1 ≠ p.2 := ne_of_gt (Finset.mem_filter.mp hp).2
      rw [integral_mul_const,
        FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul K
          (fun x ↦ FiniteElement.barycentricCoord K p.1 x *
            FiniteElement.barycentricCoord K p.2 x)]
      have hpull_eq :
          (fun u ↦ FiniteElement.barycentricCoord K p.1 (FiniteElement.simplexChart K u) *
            FiniteElement.barycentricCoord K p.2 (FiniteElement.simplexChart K u)) =
          fun u ↦ FiniteElement.barycentricCoord (FiniteElement.refSimplex d) p.1 u *
            FiniteElement.barycentricCoord (FiniteElement.refSimplex d) p.2 u := by
        ext u
        rw [barycentricCoord_comp_affineSimplexChart (FiniteElement.refSimplex d) K
              (FiniteElement.simplexChart K) (FiniteElement.simplexChart_apply_vertex K) p.1 u,
            barycentricCoord_comp_affineSimplexChart (FiniteElement.refSimplex d) K
              (FiniteElement.simplexChart K) (FiniteElement.simplexChart_apply_vertex K) p.2 u]
      rw [hpull_eq, setIntegral_refSimplex_barycentricCoord_mul_eq hp_ne, ← hvol_rel]
      dsimp only [rajanCellConst]
      have hvol_ref_ne : simplexVol (FiniteElement.refSimplex d) ≠ 0 :=
        (simplexVol_pos (FiniteElement.refSimplex d)).ne'
      field_simp [hvol_ref_ne]
  have hsum_L : ∑ p ∈ L, ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ =
      ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪simplexEdge K i j, simplexEdge K i j⟫ := by
    calc ∑ p ∈ L, ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫
        = ∑ p : Fin (d + 1) × Fin (d + 1),
            if p.2 < p.1 then ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            if j < i then ⟪simplexEdge K i j, simplexEdge K i j⟫ else 0 :=
          Fintype.sum_prod_type _
      _ = ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
            ⟪simplexEdge K i j, simplexEdge K i j⟫ := by
          simp_rw [← Finset.sum_filter]
  calc ∫ x in K.closedInterior, (simplexAffineInterp K (fun y ↦ ‖y‖ ^ 2) x - ‖x‖ ^ 2)
      = ∫ x in K.closedInterior, ∑ p ∈ L,
          (FiniteElement.barycentricCoord K p.1 x * FiniteElement.barycentricCoord K p.2 x) *
            ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ :=
        setIntegral_congr_fun hK_meas fun x _ ↦ hrewrite x
    _ = ∑ p ∈ L, ∫ x in K.closedInterior,
          (FiniteElement.barycentricCoord K p.1 x * FiniteElement.barycentricCoord K p.2 x) *
            ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ :=
        integral_finset_sum' L hint_prod
    _ = ∑ p ∈ L, rajanCellConst d * ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫ * simplexVol K :=
        Finset.sum_congr rfl hcell_pair
    _ = rajanCellConst d *
          (∑ p ∈ L, ⟪simplexEdge K p.1 p.2, simplexEdge K p.1 p.2⟫) * simplexVol K := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = rajanCellConst d *
          (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
            ⟪simplexEdge K i j, simplexEdge K i j⟫) * simplexVol K := by
        rw [hsum_L]

private lemma integrableOn_meshLinearInterp_norm_sq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T) :
    IntegrableOn (meshLinearInterp T (fun y ↦ ‖y‖ ^ 2)) Ω volume := by
  rw [← hMesh.cover]
  refine integrableOn_finset_iUnion.mpr fun K hK ↦ ?_
  have hK_cpt : IsCompact K.closedInterior := FiniteElement.isCompact_closedInterior K
  have hK_meas : MeasurableSet K.closedInterior := hK_cpt.isClosed.measurableSet
  have hint_K : IntegrableOn (simplexAffineInterp K (fun y ↦ ‖y‖ ^ 2)) K.closedInterior volume :=
    (continuous_simplexAffineInterp K _).continuousOn.integrableOn_compact hK_cpt
  exact hint_K.congr_fun (fun x hx ↦ (hMesh.meshLinearInterp_eq_simplexAffineInterp _ hK hx).symm)
    hK_meas

/-- **Rajan's Delaunay weighted-edge-length optimality**: on a common vertex set
$S \subseteq \mathbb{R}^d$ spanning $\Omega = \mathrm{conv}(S)$, any standard Delaunay
conforming pseudo-manifold triangulation $T_{\mathrm{del}}$ minimizes Rajan's functional
$\Theta$ relative to every conforming pseudo-manifold triangulation $T'$ on $S$:
$\Theta(T_{\mathrm{del}}) \le \Theta(T')$. -/
theorem rajanFunctional_le_of_isStandardDelaunayMesh {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T_del T' : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hDel : IsStandardDelaunayMesh S T_del)
    (hMesh_del : IsPseudoManifoldMesh S Ω T_del)
    (hMesh' : IsPseudoManifoldMesh S Ω T') :
    rajanFunctional T_del ≤ rajanFunctional T' := by
  by_cases hd : d = 0
  · subst hd
    have hzero : ∀ T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 0)) 0),
        rajanFunctional T = 0 := fun T ↦ by
      rw [rajanFunctional_def]
      refine Finset.sum_eq_zero fun K _ ↦ ?_
      have h0 : ∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (· < i),
          ⟪simplexEdge K i j, simplexEdge K i j⟫ = 0 := by
        simp [simplexEdge_def]
      rw [h0, zero_mul]
    rw [hzero T_del, hzero T']
  · have : NeZero d := ⟨hd⟩
    let g_sq : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ 2
    have hg_sq_int : IntegrableOn g_sq Ω volume :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact hMesh_del.isCompact_domain
    have hpt_le : ∀ x ∈ Ω, meshLinearInterp T_del g_sq x ≤ meshLinearInterp T' g_sq x :=
      fun x hx ↦ by
        obtain ⟨K, hK, hxK⟩ := mem_iUnion₂.mp (hMesh_del.cover.symm ▸ hx)
        obtain ⟨K', hK', hxK'⟩ := mem_iUnion₂.mp (hMesh'.cover.symm ▸ hx)
        rw [hMesh_del.meshLinearInterp_eq_simplexAffineInterp g_sq hK hxK,
          hMesh'.meshLinearInterp_eq_simplexAffineInterp g_sq hK' hxK']
        obtain ⟨c_del, R_del, hR0, hon_del, hout_del⟩ := hDel K hK
        let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
          2 * ⟪y, c_del⟫ - ‖c_del‖ ^ 2 + R_del ^ 2
        have hψ_id : ∀ y : EuclideanSpace ℝ (Fin d),
            ψ y = ‖y‖ ^ 2 - dist y c_del ^ 2 + R_del ^ 2 := fun y ↦ by
          dsimp only [ψ]
          rw [dist_eq_norm, norm_sub_sq_real]
          ring
        have hK_eq : simplexAffineInterp K g_sq x = ψ x := by
          have hw1 := FiniteElement.sum_barycentricCoord K x
          have hxc := sum_barycentricCoord_smul_points K x
          have hlin : ∑ i : Fin (d + 1),
              FiniteElement.barycentricCoord K i x * ψ (K.points i) = ψ x := by
            simp_rw [ψ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, hw1, one_mul]
            have hsum_inner : ∑ i : Fin (d + 1),
                FiniteElement.barycentricCoord K i x * (2 * ⟪K.points i, c_del⟫) =
                2 * ⟪x, c_del⟫ := by
              calc ∑ i : Fin (d + 1),
                    FiniteElement.barycentricCoord K i x * (2 * ⟪K.points i, c_del⟫)
                  = 2 * ∑ i : Fin (d + 1),
                      ⟪FiniteElement.barycentricCoord K i x • K.points i, c_del⟫ := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [real_inner_smul_left]; ring
                _ = 2 * ⟪∑ i : Fin (d + 1),
                      FiniteElement.barycentricCoord K i x • K.points i, c_del⟫ := by
                    rw [sum_inner]
                _ = 2 * ⟪x, c_del⟫ := by rw [hxc]
            linarith
          rw [← hlin, simplexAffineInterp_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hψ_id (K.points i), hon_del i]
          dsimp only [g_sq]; ring
        have hK'_le : ψ x ≤ simplexAffineInterp K' g_sq x := by
          have hw0 :=
            (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K' x).mp hxK'
          have hw1 := FiniteElement.sum_barycentricCoord K' x
          have hxc := sum_barycentricCoord_smul_points K' x
          have hlin : ∑ j : Fin (d + 1),
              FiniteElement.barycentricCoord K' j x * ψ (K'.points j) = ψ x := by
            simp_rw [ψ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, hw1, one_mul]
            have hsum_inner : ∑ j : Fin (d + 1),
                FiniteElement.barycentricCoord K' j x * (2 * ⟪K'.points j, c_del⟫) =
                2 * ⟪x, c_del⟫ := by
              calc ∑ j : Fin (d + 1),
                    FiniteElement.barycentricCoord K' j x * (2 * ⟪K'.points j, c_del⟫)
                  = 2 * ∑ j : Fin (d + 1),
                      ⟪FiniteElement.barycentricCoord K' j x • K'.points j, c_del⟫ := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [real_inner_smul_left]; ring
                _ = 2 * ⟪∑ j : Fin (d + 1),
                      FiniteElement.barycentricCoord K' j x • K'.points j, c_del⟫ := by
                    rw [sum_inner]
                _ = 2 * ⟪x, c_del⟫ := by rw [hxc]
            linarith
          rw [← hlin, simplexAffineInterp_def]
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 j)
          rw [hψ_id (K'.points j)]
          have hrad : R_del ^ 2 ≤ dist (K'.points j) c_del ^ 2 :=
            pow_le_pow_left₀ hR0
              (hout_del _
                (hMesh'.simplexVertexSet_subset K' hK' (point_mem_simplexVertexSet K' j))) 2
          dsimp only [g_sq]; linarith
        linarith
    have hint_del_int : IntegrableOn (meshLinearInterp T_del g_sq) Ω volume :=
      integrableOn_meshLinearInterp_norm_sq hMesh_del
    have hint'_int : IntegrableOn (meshLinearInterp T' g_sq) Ω volume :=
      integrableOn_meshLinearInterp_norm_sq hMesh'
    have hint_Ω_le : ∫ x in Ω, meshLinearInterp T_del g_sq x ≤
        ∫ x in Ω, meshLinearInterp T' g_sq x :=
      setIntegral_mono_on hint_del_int hint'_int hMesh_del.measurableSet_domain hpt_le
    have hsum_del : (∫ x in Ω, meshLinearInterp T_del g_sq x) - (∫ x in Ω, g_sq x) =
        rajanCellConst d * rajanFunctional T_del := by
      rw [hMesh_del.setIntegral_domain_eq_sum hint_del_int,
        hMesh_del.setIntegral_domain_eq_sum hg_sq_int, ← Finset.sum_sub_distrib,
        rajanFunctional_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      have hK_cpt : IsCompact K.closedInterior := FiniteElement.isCompact_closedInterior K
      have hK_meas : MeasurableSet K.closedInterior := hK_cpt.isClosed.measurableSet
      have hint1 : IntegrableOn (meshLinearInterp T_del g_sq) K.closedInterior volume :=
        hint_del_int.mono_set (hMesh_del.closedInterior_subset_domain hK)
      have hint2 : IntegrableOn g_sq K.closedInterior volume :=
        hg_sq_int.mono_set (hMesh_del.closedInterior_subset_domain hK)
      rw [← integral_sub hint1 hint2]
      have hcongr : ∫ x in K.closedInterior, (meshLinearInterp T_del g_sq x - g_sq x) =
          ∫ x in K.closedInterior, (simplexAffineInterp K g_sq x - ‖x‖ ^ 2) :=
        setIntegral_congr_fun hK_meas fun x hx ↦ by
          rw [hMesh_del.meshLinearInterp_eq_simplexAffineInterp g_sq hK hx]
      rw [hcongr, setIntegral_simplexAffineInterp_norm_sq_sub_eq K, mul_assoc]
    have hsum' : (∫ x in Ω, meshLinearInterp T' g_sq x) - (∫ x in Ω, g_sq x) =
        rajanCellConst d * rajanFunctional T' := by
      rw [hMesh'.setIntegral_domain_eq_sum hint'_int,
        hMesh'.setIntegral_domain_eq_sum hg_sq_int, ← Finset.sum_sub_distrib,
        rajanFunctional_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K' hK' ↦ ?_
      have hK'_cpt : IsCompact K'.closedInterior := FiniteElement.isCompact_closedInterior K'
      have hK'_meas : MeasurableSet K'.closedInterior := hK'_cpt.isClosed.measurableSet
      have hint1 : IntegrableOn (meshLinearInterp T' g_sq) K'.closedInterior volume :=
        hint'_int.mono_set (hMesh'.closedInterior_subset_domain hK')
      have hint2 : IntegrableOn g_sq K'.closedInterior volume :=
        hg_sq_int.mono_set (hMesh'.closedInterior_subset_domain hK')
      rw [← integral_sub hint1 hint2]
      have hcongr : ∫ x in K'.closedInterior, (meshLinearInterp T' g_sq x - g_sq x) =
          ∫ x in K'.closedInterior, (simplexAffineInterp K' g_sq x - ‖x‖ ^ 2) :=
        setIntegral_congr_fun hK'_meas fun x hx ↦ by
          rw [hMesh'.meshLinearInterp_eq_simplexAffineInterp g_sq hK' hx]
      rw [hcongr, setIntegral_simplexAffineInterp_norm_sq_sub_eq K', mul_assoc]
    have hmul_le : rajanCellConst d * rajanFunctional T_del ≤
        rajanCellConst d * rajanFunctional T' := by linarith
    exact (mul_le_mul_iff_of_pos_left (rajanCellConst_pos d)).mp hmul_le

/-- **Rajan's Delaunay normalized weighted-edge-length optimality**:
$\widehat{\Theta}(T_{\mathrm{del}}) \le \widehat{\Theta}(T')$. -/
theorem rajanNormalizedFunctional_le_of_isStandardDelaunayMesh {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T_del T' : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hDel : IsStandardDelaunayMesh S T_del)
    (hMesh_del : IsPseudoManifoldMesh S Ω T_del)
    (hMesh' : IsPseudoManifoldMesh S Ω T') :
    rajanNormalizedFunctional T_del ≤ rajanNormalizedFunctional T' :=
  (rajanNormalizedFunctional_le_iff T_del T').mpr
    (rajanFunctional_le_of_isStandardDelaunayMesh hDel hMesh_del hMesh')


end Papers.arxiv_2412_02551
