module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis, Matthias
   Wellershoff, "Stability of sorting based embeddings", arXiv:2410.05446,
   https://arxiv.org/abs/2410.05446. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SortContraction
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sorting-Based Embeddings: Ambient Setup, Quotient Metric, and Lipschitz Continuity

This module formalizes the mathematical setup and upper Lipschitz analysis for sorting-based
group-invariant embeddings from `arXiv:2410.05446` (*Stability of sorting based embeddings* by
Radu Balan, Efstratios Tsoukanis, and Matthias Wellershoff), under standard Lean axioms.

Given a finite group $G$ of order $M$ acting unitarily (isometrically and $\mathbb{R}$-linearly)
on a finite-dimensional real inner product space $V$, and a finite window sequence
$\Phi = (\phi_\ell)_{\ell=1}^N \in V^N$:

* `Papers.arxiv_2410_05446.norm_smul_of_isIsometricSMul`,
  `Papers.arxiv_2410_05446.inner_smul_smul`,
  `Papers.arxiv_2410_05446.inner_smul_left`, and
  `Papers.arxiv_2410_05446.inner_smul_right` record norm and inner product invariance under the
  unitary group action.
* `Papers.arxiv_2410_05446.orbitMetric` equips the orbit quotient
  `MulAction.orbitRel.Quotient G V` with the natural metric
  $\mathrm{dist}(v, w) = \min_{g \in G} \|v - g w\|_V$ via `MulAction.orbitDist`.
* `Papers.arxiv_2410_05446.coorbit` defines the coorbit linear map
  $\kappa_\phi : V \to \mathbb{R}^M$, $(\kappa_\phi v)_i = \langle v, g_i \phi \rangle_V$.
* `Papers.arxiv_2410_05446.sortedCoorbits` defines the $G$-invariant sorted coorbit matrix
  $\beta_\Phi(v) \in \mathbb{R}^{M \times N}$ with columns $\mathrm{decSort}(\kappa_{\phi_\ell} v)$.
* `Papers.arxiv_2410_05446.frobEquiv` and `Papers.arxiv_2410_05446.frobeniusOpNorm` formalize
  the Frobenius norm on $\mathbb{R}^{M \times N}$ and the Frobenius-to-$\ell^2$ operator norm
  $\|\alpha\|_{\mathrm{F} \to 2}$ for linear maps $\alpha : \mathbb{R}^{M \times N} \to
  \mathbb{R}^D$.
* `Papers.arxiv_2410_05446.sortEmbedding` and `Papers.arxiv_2410_05446.quotientEmbedding`
  define $\gamma_{\alpha,\Phi} = \alpha \circ \beta_\Phi : V \to \mathbb{R}^D$ and its descent
  $\widehat{\gamma} : V/{\sim} \to \mathbb{R}^D$, alongside the three properties
  `IsGroupInvariant`, `SeparatesOrbits`, and `SatisfiesBiLipschitz`.
* `Papers.arxiv_2410_05446.collectionCoorbits` defines the stacked coorbit operator
  $K : V \to \mathbb{R}^{M N}$, proving the global Lipschitz bound
  $\mathrm{Lip}(\widehat{\gamma}) \le \|\alpha\|_{\mathrm{F} \to 2} \|K\|_{\mathrm{op}}$
  (`lipschitzWith_quotientEmbedding`) and the identification of $\|K\|_{\mathrm{op}}$ with the
  largest singular value of the matrix representation of $K$ in any orthonormal basis of $V$
  (`opNorm_collectionCoorbits_eq_singularValue`).

## Source correspondence

* Introduction (properties 1–3, quotient metric, $\kappa_\phi$, $\beta_\Phi$, $\gamma$):
  `orbitMetric`, `orbitDist_eq_iInf`, `coorbit`, `sortedCoorbits`, `sortEmbedding`,
  `quotientEmbedding`, `IsGroupInvariant`, `SeparatesOrbits`, `SatisfiesBiLipschitz`.
* Section 4 (Lipschitz continuity of $\widehat{\gamma}$ and matrix singular value remark):
  `collectionCoorbits`, `norm_collectionCoorbits_sq`, `norm_sortEmbedding_sub_le`,
  `lipschitzWith_quotientEmbedding`, `opNorm_collectionCoorbits_eq_singularValue`.

## Formalization Notes

None for the definitions and Section 4 upper Lipschitz statements formalized here.
-/

@[expose] public section

open scoped InnerProductSpace NNReal
open Finset Function PaperLib

namespace Papers.arxiv_2410_05446

/-! ### Isometric Group Actions and Inner Product Invariance -/

section IsometricAction

variable {G V : Type*}

/-- An isometric `DistribMulAction` preserves vector norms. -/
theorem norm_smul_of_isIsometricSMul [Group G] [NormedAddCommGroup V] [DistribMulAction G V]
    [IsIsometricSMul G V] (g : G) (v : V) : ‖g • v‖ = ‖v‖ := by
  simpa only [smul_zero, dist_zero_right] using (isometry_smul V g).dist_eq v 0

/-- An $\mathbb{R}$-linear isometric action of a group $G$ on a real inner product space $V$
preserves the inner product. -/
theorem inner_smul_smul [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V] (g : G) (v w : V) :
    ⟪g • v, g • w⟫_ℝ = ⟪v, w⟫_ℝ := by
  have := SMulCommClass.symm ℝ G V
  let L : V ≃ₗᵢ[ℝ] V :=
    { DistribMulAction.toLinearEquiv ℝ V g with
      norm_map' := norm_smul_of_isIsometricSMul g }
  exact L.inner_map_map v w

/-- Moving an isometric group element from the left slot of the inner product to the right slot
replaces it by its inverse. -/
theorem inner_smul_left [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V] (g : G) (v w : V) :
    ⟪g • v, w⟫_ℝ = ⟪v, g⁻¹ • w⟫_ℝ := by
  calc
    ⟪g • v, w⟫_ℝ = ⟪g⁻¹ • (g • v), g⁻¹ • w⟫_ℝ := (inner_smul_smul g⁻¹ (g • v) w).symm
    _ = ⟪v, g⁻¹ • w⟫_ℝ := by rw [inv_smul_smul]

/-- Moving an isometric group element from the right slot of the inner product to the left slot
replaces it by its inverse. -/
theorem inner_smul_right [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V] (g : G) (v w : V) :
    ⟪v, g • w⟫_ℝ = ⟪g⁻¹ • v, w⟫_ℝ := by
  simpa only [inv_inv] using (inner_smul_left g⁻¹ v w).symm

end IsometricAction

/-! ### Quotient Orbit Space and Orbital Metric -/

section OrbitMetric

variable (G V : Type*)

/-- The quotient orbital metric space structure on `MulAction.orbitRel.Quotient G V` for a finite
group $G$ acting isometrically on a metric space $V$. -/
@[instance_reducible]
noncomputable def orbitMetric [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] : MetricSpace (MulAction.orbitRel.Quotient G V) :=
  MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G V fun x ↦
    (Set.finite_range fun g : G ↦ g • x).isClosed

variable {G V}

/-- The distance function of `orbitMetric G V` is `MulAction.orbitDist G`. -/
theorem orbitMetric_dist [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] (q₁ q₂ : MulAction.orbitRel.Quotient G V) :
    @dist (MulAction.orbitRel.Quotient G V) (orbitMetric G V).toDist q₁ q₂ =
      MulAction.orbitDist G q₁ q₂ := rfl

/-- The underlying `PseudoMetricSpace` of `orbitMetric G V` is
`MulAction.orbitRelQuotientPseudoMetricSpace G V`. -/
theorem orbitMetric_toPseudoMetricSpace [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] :
    (orbitMetric G V).toPseudoMetricSpace = MulAction.orbitRelQuotientPseudoMetricSpace G V := rfl

/-- The topological space underlying `orbitMetric G V` is definitionally equal to
`instTopologicalSpaceQuotient`. -/
theorem orbitMetric_toTopologicalSpace [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] :
    (orbitMetric G V).toUniformSpace.toTopologicalSpace = instTopologicalSpaceQuotient := rfl

/-- On quotient representatives $v, w \in V$, `MulAction.orbitDist` equals
$\inf_{g \in G} \|v - g \cdot w\|$. -/
theorem orbitDist_eq_iInf [Group G] [NormedAddCommGroup V] [MulAction G V]
    [IsIsometricSMul G V] (v w : V) :
    MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
        (Quotient.mk (MulAction.orbitRel G V) w) =
      ⨅ g : G, ‖v - g • w‖ := by
  rw [MulAction.orbitDist_mk, iInf]
  congr 1
  have hfun : (fun g : G ↦ dist (g • v) w) = (fun k : G ↦ ‖v - k • w‖) ∘ Equiv.inv G := by
    ext k
    simp only [Function.comp_apply, Equiv.inv_apply]
    rw [← dist_smul k⁻¹ (k • v) w, inv_smul_smul, dist_eq_norm]
  rw [hfun]
  exact (Equiv.inv G).surjective.range_comp _

/-- For a finite group $G$ acting isometrically on $V$, `MulAction.orbitDist` between $[v]$ and
$[w]$ is attained as $\|v - g \cdot w\|$ for some $g \in G$. -/
theorem exists_norm_sub_smul_eq_orbitDist [Group G] [Finite G] [NormedAddCommGroup V]
    [MulAction G V] [IsIsometricSMul G V] (v w : V) :
    ∃ g : G, ‖v - g • w‖ = MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
      (Quotient.mk (MulAction.orbitRel G V) w) := by
  rw [orbitDist_eq_iInf]
  exact (Set.finite_range fun g : G ↦ ‖v - g • w‖).isCompact.sInf_mem (Set.range_nonempty _)

/-- For every $g \in G$, `MulAction.orbitDist` between $[v]$ and $[w]$ is at most
$\|v - g \cdot w\|$. -/
theorem orbitDist_le_norm_sub_smul [Group G] [NormedAddCommGroup V] [MulAction G V]
    [IsIsometricSMul G V] (g : G) (v w : V) :
    MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
        (Quotient.mk (MulAction.orbitRel G V) w) ≤ ‖v - g • w‖ := by
  rw [orbitDist_eq_iInf]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ g

/-- `MulAction.orbitDist` between $[v]$ and $[w]$ is at most $\|v - w\|$. -/
theorem orbitDist_le_norm_sub [Group G] [NormedAddCommGroup V] [MulAction G V]
    [IsIsometricSMul G V] (v w : V) :
    MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
        (Quotient.mk (MulAction.orbitRel G V) w) ≤ ‖v - w‖ := by
  simpa only [one_smul] using orbitDist_le_norm_sub_smul (1 : G) v w

/-- For a finite group $G$ acting isometrically on a metric space $V$, `MulAction.orbitDist`
vanishes on $[v], [w]$ if and only if $v$ and $w$ lie in the same $G$-orbit. -/
theorem orbitDist_eq_zero_iff [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] {v w : V} :
    MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
        (Quotient.mk (MulAction.orbitRel G V) w) = 0 ↔
      MulAction.orbitRel G V v w := by
  let _ := orbitMetric G V
  rw [← orbitMetric_dist, dist_eq_zero, Quotient.eq]

/-- For a finite group $G$ acting isometrically on a metric space $V$, `MulAction.orbitDist`
vanishes on quotient points if and only if they are equal. -/
theorem orbitDist_quotient_eq_zero_iff [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] {q₁ q₂ : MulAction.orbitRel.Quotient G V} :
    MulAction.orbitDist G q₁ q₂ = 0 ↔ q₁ = q₂ := by
  let _ := orbitMetric G V
  rw [← orbitMetric_dist, dist_eq_zero]

/-- If $V$ is complete, then the quotient orbit space under `orbitMetric G V` is complete. -/
theorem completeSpace_orbitMetric [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] [CompleteSpace V] :
    @CompleteSpace (MulAction.orbitRel.Quotient G V) (orbitMetric G V).toUniformSpace :=
  MulAction.completeSpace_orbitRelQuotient_of_isIsometricSMul

/-- If $V$ is proper, then the quotient orbit space under `orbitMetric G V` is proper. -/
theorem properSpace_orbitMetric [Group G] [Finite G] [MetricSpace V] [MulAction G V]
    [IsIsometricSMul G V] [ProperSpace V] :
    @ProperSpace (MulAction.orbitRel.Quotient G V) (orbitMetric G V).toPseudoMetricSpace := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : CompactSpace G := Finite.compactSpace
  have _ : ContinuousSMul G V :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ (isometry_smul V g).continuous⟩
  exact MulAction.properSpace_orbitRelQuotient_of_isIsometricSMul

end OrbitMetric

/-! ### Coorbits and Sorted Coorbits -/

section Coorbits

variable {G V : Type*} {M N : ℕ}

/-- The coorbit continuous linear map $\kappa_\phi : V \to \mathbb{R}^M$ sending $v$ to
$(\langle v, g_i \phi \rangle_V)_{i=1}^M$ along a group enumeration
$e : \mathrm{Fin}\ M \simeq G$. -/
noncomputable def coorbit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (φ : V) : V →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ ⟪v, e i • φ⟫_ℝ
      map_add' := fun v w ↦ by ext i; simp [inner_add_left]
      map_smul' := fun c v ↦ by ext i; simp [real_inner_smul_left] }
    (√(∑ i : Fin M, ‖e i • φ‖ ^ 2))
    fun v ↦ by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      change ∑ i : Fin M, ‖⟪v, e i • φ⟫_ℝ‖ ^ 2 ≤ ∑ i : Fin M, ‖e i • φ‖ ^ 2 * ‖v‖ ^ 2
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm v (e i • φ)).trans_eq (mul_comm _ _)) 2

/-- Definitional unfolding of `coorbit`. -/
theorem coorbit_def [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (φ v : V) :
    coorbit e φ v = WithLp.toLp 2 fun i ↦ ⟪v, e i • φ⟫_ℝ := rfl

/-- Entrywise evaluation of the coorbit map `coorbit`. -/
@[simp, grind =]
theorem coorbit_apply [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (φ v : V) (i : Fin M) : coorbit e φ v i = ⟪v, e i • φ⟫_ℝ := rfl

/-- Squared Euclidean norm of `coorbit e φ v`. -/
theorem norm_coorbit_sq [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (φ v : V) :
    ‖coorbit e φ v‖ ^ 2 = ∑ i : Fin M, ⟪v, e i • φ⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coorbit_apply, Real.norm_eq_abs, sq_abs]

/-- Operator norm bound `‖coorbit e φ‖ ≤ √M * ‖φ‖` for an isometric group action. -/
theorem norm_coorbit_le [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [IsIsometricSMul G V] (e : Fin M ≃ G) (φ : V) :
    ‖coorbit e φ‖ ≤ √M * ‖φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    two_ne_zero).mp ?_
  rw [norm_coorbit_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  calc
    ∑ i : Fin M, ⟪v, e i • φ⟫_ℝ ^ 2
      ≤ ∑ _i : Fin M, (‖v‖ * ‖φ‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hcs : |⟪v, e i • φ⟫_ℝ| ≤ ‖v‖ * ‖φ‖ := by
          simpa only [norm_smul_of_isIsometricSMul] using abs_real_inner_le_norm v (e i • φ)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = M * ‖φ‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- Left group action on the argument permutes the coordinates of `coorbit e φ`. -/
theorem coorbit_smul_apply [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (φ : V) (g : G) (v : V) (i : Fin M) :
    coorbit e φ (g • v) i = coorbit e φ v (e.symm (g⁻¹ * e i)) := by
  simp only [coorbit_apply, inner_smul_left, ← mul_smul, Equiv.apply_symm_apply]

/-- Additivity of `coorbit` in the window vector $\phi$. -/
theorem coorbit_add_right [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] (e : Fin M ≃ G) (φ₁ φ₂ v : V) :
    coorbit e (φ₁ + φ₂) v = coorbit e φ₁ v + coorbit e φ₂ v := by
  ext i
  simp only [coorbit_apply, smul_add, inner_add_right, PiLp.add_apply]

/-- Scalar homogeneity of `coorbit` in the window vector $\phi$. -/
theorem coorbit_smul_right [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] (e : Fin M ≃ G) (c : ℝ) (φ v : V) :
    coorbit e (c • φ) v = c • coorbit e φ v := by
  ext i
  simp only [coorbit_apply, ← smul_comm c (e i) φ, real_inner_smul_right, PiLp.smul_apply,
    smul_eq_mul]

/-- `coorbit` vanishes on the zero window vector. -/
@[simp]
theorem coorbit_zero_right [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] (e : Fin M ≃ G) : coorbit e (0 : V) = 0 := by
  ext v i
  simp [coorbit_apply]

/-- The matrix $\beta_\Phi(v) \in \mathbb{R}^{M \times N}$ of columnwise decreasingly sorted
coorbits associated with a window tuple $\Phi : \mathrm{Fin}\ N \to V$. -/
noncomputable def sortedCoorbits [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (Φ : Fin N → V) (v : V) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ TauCeti.decSort (coorbit e (Φ j) v).ofLp i

/-- Definitional unfolding of `sortedCoorbits`. -/
theorem sortedCoorbits_def [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (Φ : Fin N → V) (v : V) :
    sortedCoorbits e Φ v = Matrix.of fun i j ↦ TauCeti.decSort (coorbit e (Φ j) v).ofLp i := rfl

/-- Entrywise evaluation of `sortedCoorbits`. -/
@[simp, grind =]
theorem sortedCoorbits_apply [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (Φ : Fin N → V) (v : V) (i : Fin M) (j : Fin N) :
    sortedCoorbits e Φ v i j = TauCeti.decSort (coorbit e (Φ j) v).ofLp i := rfl

/-- Each column of `sortedCoorbits e Φ v` is sorted in nonincreasing order. -/
theorem sortedCoorbits_antitone_col [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (Φ : Fin N → V) (v : V) (j : Fin N) :
    Antitone fun i ↦ sortedCoorbits e Φ v i j :=
  TauCeti.decSort_antitone (coorbit e (Φ j) v).ofLp

/-- **Invariance of sorted coorbits**: `sortedCoorbits e Φ` is invariant under the $G$-action. -/
@[simp, grind =]
theorem sortedCoorbits_smul [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (Φ : Fin N → V) (g : G) (v : V) :
    sortedCoorbits e Φ (g • v) = sortedCoorbits e Φ v := by
  let σ : Equiv.Perm (Fin M) := (e.trans (Equiv.mulLeft g⁻¹)).trans e.symm
  ext i j
  have hcomp : (coorbit e (Φ j) (g • v)).ofLp = (coorbit e (Φ j) v).ofLp ∘ σ := by
    ext k
    exact coorbit_smul_apply e (Φ j) g v k
  simp only [sortedCoorbits_apply, hcomp, TauCeti.decSort_comp_perm]

/-- Positive homogeneity of `sortedCoorbits` under nonnegative scalar multiplication. -/
theorem sortedCoorbits_smul_nonneg [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (Φ : Fin N → V) {r : ℝ} (hr : 0 ≤ r) (v : V) :
    sortedCoorbits e Φ (r • v) = r • sortedCoorbits e Φ v := by
  ext i j
  have hmul : (coorbit e (Φ j) (r • v)).ofLp = fun k ↦ r * (coorbit e (Φ j) v).ofLp k := by
    ext k
    simp [coorbit_apply]
  simp only [sortedCoorbits_apply, hmul, TauCeti.decSort_const_mul hr, Matrix.smul_apply,
    smul_eq_mul]

end Coorbits

/-! ### Frobenius Equivalence and Operator Norm -/

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- Linear isometric equivalence identifying $\mathbb{R}^{M \times N}$ equipped with the Frobenius
norm and $\ell^2(\mathrm{Fin}\ M \times \mathrm{Fin}\ N)$. -/
noncomputable def frobEquiv (M N : ℕ) :
    Matrix (Fin M) (Fin N) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M × Fin N) where
  toFun A := WithLp.toLp 2 fun p ↦ A p.1 p.2
  invFun x := Matrix.of fun i j ↦ x (i, j)
  left_inv A := by ext i j; rfl
  right_inv x := by ext p; rfl
  map_add' A B := by ext p; rfl
  map_smul' c A := by ext p; rfl
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]

/-- Evaluation of `frobEquiv`. -/
@[simp, grind =]
theorem frobEquiv_apply (M N : ℕ) (A : Matrix (Fin M) (Fin N) ℝ) (p : Fin M × Fin N) :
    frobEquiv M N A p = A p.1 p.2 := rfl

/-- Evaluation of `(frobEquiv M N).symm`. -/
@[simp, grind =]
theorem frobEquiv_symm_apply (M N : ℕ) (x : EuclideanSpace ℝ (Fin M × Fin N))
    (i : Fin M) (j : Fin N) :
    (frobEquiv M N).symm x i j = x (i, j) := rfl

/-- The norm of `frobEquiv M N A` equals the Frobenius norm `√(∑ i, ∑ j, A i j ^ 2)`. -/
theorem norm_frobEquiv_eq_sqrt (M N : ℕ) (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖frobEquiv M N A‖ = √(∑ i : Fin M, ∑ j : Fin N, A i j ^ 2) := by
  rw [EuclideanSpace.norm_eq, ← Fintype.sum_prod_type']
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Under `Matrix.Norms.Frobenius`, `frobEquiv M N` preserves norms. -/
theorem norm_frobEquiv (M N : ℕ) (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖frobEquiv M N A‖ = ‖A‖ :=
  (frobEquiv M N).norm_map A

/-- The Frobenius-to-$\ell^2$ operator norm $\|\alpha\|_{\mathrm{F} \to 2}$ of a linear map
$\alpha : \mathbb{R}^{M \times N} \to \mathbb{R}^D$. -/
noncomputable def frobeniusOpNorm {M N D : ℕ}
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖(α.comp (frobEquiv M N).symm.toLinearMap).toContinuousLinearMap‖

/-- Definitional unfolding of `frobeniusOpNorm`. -/
theorem frobeniusOpNorm_def {M N D : ℕ}
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) :
    frobeniusOpNorm α = ‖(α.comp (frobEquiv M N).symm.toLinearMap).toContinuousLinearMap‖ := rfl

/-- `frobeniusOpNorm α` is always nonnegative. -/
theorem frobeniusOpNorm_nonneg {M N D : ℕ}
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) :
    0 ≤ frobeniusOpNorm α :=
  norm_nonneg _

/-- Operator norm bound for `α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D)` in terms
of the Frobenius sum of squares. -/
theorem norm_apply_le_frobeniusOpNorm {M N D : ℕ}
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖α A‖ ≤ frobeniusOpNorm α * √(∑ i : Fin M, ∑ j : Fin N, A i j ^ 2) := by
  have hA : α A =
      (α.comp (frobEquiv M N).symm.toLinearMap).toContinuousLinearMap (frobEquiv M N A) := by
    simp
  rw [hA, ← norm_frobEquiv_eq_sqrt M N A]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Operator norm bound `‖α A‖ ≤ frobeniusOpNorm α * ‖A‖` under `Matrix.Norms.Frobenius`. -/
theorem norm_apply_le_frobeniusOpNorm_mul {M N D : ℕ}
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖α A‖ ≤ frobeniusOpNorm α * ‖A‖ := by
  calc
    ‖α A‖ ≤ frobeniusOpNorm α * √(∑ i : Fin M, ∑ j : Fin N, A i j ^ 2) :=
      norm_apply_le_frobeniusOpNorm α A
    _ = frobeniusOpNorm α * ‖frobEquiv M N A‖ := by rw [norm_frobEquiv_eq_sqrt]
    _ = frobeniusOpNorm α * ‖A‖ := by rw [norm_frobEquiv]

/-- Upper-bound characterization of `frobeniusOpNorm α` in terms of entrywise Frobenius norms. -/
theorem frobeniusOpNorm_le_iff {M N D : ℕ}
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) {C : ℝ} :
    frobeniusOpNorm α ≤ C ↔
      0 ≤ C ∧ ∀ A : Matrix (Fin M) (Fin N) ℝ,
        ‖α A‖ ≤ C * √(∑ i : Fin M, ∑ j : Fin N, A i j ^ 2) := by
  refine ⟨fun h ↦ ⟨(frobeniusOpNorm_nonneg α).trans h, fun A ↦
    (norm_apply_le_frobeniusOpNorm α A).trans
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))⟩, fun ⟨hC, h⟩ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hx := h ((frobEquiv M N).symm x)
  rw [← norm_frobEquiv_eq_sqrt, LinearIsometryEquiv.apply_symm_apply] at hx
  exact hx

/-- Upper-bound characterization of `frobeniusOpNorm α` under `Matrix.Norms.Frobenius`. -/
theorem frobeniusOpNorm_le_iff' {M N D : ℕ}
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) {C : ℝ} :
    frobeniusOpNorm α ≤ C ↔
      0 ≤ C ∧ ∀ A : Matrix (Fin M) (Fin N) ℝ, ‖α A‖ ≤ C * ‖A‖ := by
  rw [frobeniusOpNorm_le_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun A ↦ ?_
  rw [← norm_frobEquiv_eq_sqrt, norm_frobEquiv]

end Frobenius

/-! ### Sorting-Based Embeddings and Properties 1–3 -/

section Embeddings

variable {G V : Type*} {M N D : ℕ}

/-- The sorting-based embedding
$\gamma_{\alpha, \Phi} = \alpha \circ \beta_\Phi : V \to \mathbb{R}^D$. -/
noncomputable def sortEmbedding [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (v : V) : EuclideanSpace ℝ (Fin D) :=
  α (sortedCoorbits e Φ v)

/-- Definitional unfolding of `sortEmbedding`. -/
theorem sortEmbedding_def [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (v : V) :
    sortEmbedding e α Φ v = α (sortedCoorbits e Φ v) := rfl

/-- **Invariance**: `sortEmbedding e α Φ` is invariant under the isometric $G$-action. -/
@[simp, grind =]
theorem sortEmbedding_smul [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (g : G) (v : V) :
    sortEmbedding e α Φ (g • v) = sortEmbedding e α Φ v := by
  rw [sortEmbedding_def, sortedCoorbits_smul, sortEmbedding_def]

/-- Positive homogeneity of `sortEmbedding` under nonnegative scalar multiplication. -/
theorem sortEmbedding_smul_nonneg [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {r : ℝ} (hr : 0 ≤ r) (v : V) :
    sortEmbedding e α Φ (r • v) = r • sortEmbedding e α Φ v := by
  rw [sortEmbedding_def, sortedCoorbits_smul_nonneg e Φ hr v, map_smul, sortEmbedding_def]

/-- Orbit equivalence implies equality under `sortEmbedding e α Φ`. -/
theorem sortEmbedding_eq_of_orbitRel [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {v w : V} (h : MulAction.orbitRel G V v w) :
    sortEmbedding e α Φ v = sortEmbedding e α Φ w := by
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
  exact sortEmbedding_smul e α Φ g w

/-- The descended map $\widehat{\gamma} : V / {\sim} \to \mathbb{R}^D$ induced by
`sortEmbedding e α Φ` on the orbit quotient `MulAction.orbitRel.Quotient G V`. -/
noncomputable def quotientEmbedding [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) : MulAction.orbitRel.Quotient G V → EuclideanSpace ℝ (Fin D) :=
  Quotient.lift (sortEmbedding e α Φ) fun _ _ h ↦ sortEmbedding_eq_of_orbitRel e α Φ h

/-- Definitional unfolding of `quotientEmbedding`. -/
theorem quotientEmbedding_def [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    quotientEmbedding e α Φ =
      Quotient.lift (sortEmbedding e α Φ) fun _ _ h ↦ sortEmbedding_eq_of_orbitRel e α Φ h := rfl

/-- Evaluation of `quotientEmbedding` on a quotient class `[v]`. -/
@[simp, grind =]
theorem quotientEmbedding_mk [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (v : V) :
    quotientEmbedding e α Φ (Quotient.mk (MulAction.orbitRel G V) v) =
      sortEmbedding e α Φ v := rfl

section Properties

variable (G)

/-- **Invariance**: $h : V \to Y$ is $G$-invariant if $v \sim w \implies h(v) = h(w)$. -/
def IsGroupInvariant {V Y : Type*} [Group G] [MulAction G V] (h : V → Y) : Prop :=
  ∀ v w : V, MulAction.orbitRel G V v w → h v = h w

/-- **Orbit separation**: $h : V \to Y$ separates $G$-orbits if $h(v) = h(w) \implies v \sim w$. -/
def SeparatesOrbits {V Y : Type*} [Group G] [MulAction G V] (h : V → Y) : Prop :=
  ∀ v w : V, h v = h w → MulAction.orbitRel G V v w

/-- **Bi-Lipschitz condition**: $h : V \to \mathbb{R}^D$ satisfies the bi-Lipschitz condition if
there exist constants $0 < c \le C$ with $c\,\mathrm{dist}(v, w) \le \|h(v) - h(w)\|_2 \le
C\,\mathrm{dist}(v, w)$ for all $v, w \in V$. -/
def SatisfiesBiLipschitz {V : Type*} {D : ℕ} [Group G] [NormedAddCommGroup V]
    [MulAction G V] [IsIsometricSMul G V] (h : V → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ v w : V,
    c * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w) ≤ ‖h v - h w‖ ∧
      ‖h v - h w‖ ≤
        C * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
              (Quotient.mk (MulAction.orbitRel G V) w)

variable {G}

/-- Definitional unfolding of `IsGroupInvariant`. -/
theorem isGroupInvariant_def {V Y : Type*} [Group G] [MulAction G V] (h : V → Y) :
    IsGroupInvariant G h ↔ ∀ v w : V, MulAction.orbitRel G V v w → h v = h w := Iff.rfl

/-- `IsGroupInvariant G h` is equivalent to `h (g • v) = h v` for all `g : G` and `v : V`. -/
theorem isGroupInvariant_iff_smul {V Y : Type*} [Group G] [MulAction G V] (h : V → Y) :
    IsGroupInvariant G h ↔ ∀ (g : G) (v : V), h (g • v) = h v := by
  refine ⟨fun inv g v ↦ ?_, fun hsmul v w hvw ↦ ?_⟩
  · exact (inv v (g • v) (MulAction.orbitRel_apply.mpr ⟨g⁻¹, inv_smul_smul g v⟩)).symm
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hvw
  exact hsmul g w

/-- `sortEmbedding e α Φ` satisfies `IsGroupInvariant`. -/
theorem isGroupInvariant_sortEmbedding [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) : IsGroupInvariant G (sortEmbedding e α Φ) :=
  (isGroupInvariant_iff_smul _).mpr (sortEmbedding_smul e α Φ)

/-- Definitional unfolding of `SeparatesOrbits`. -/
theorem separatesOrbits_def {V Y : Type*} [Group G] [MulAction G V] (h : V → Y) :
    SeparatesOrbits G h ↔ ∀ v w : V, h v = h w → MulAction.orbitRel G V v w := Iff.rfl

/-- `SeparatesOrbits G h` means `h v = h w` implies `∃ g : G, g • v = w`. -/
theorem separatesOrbits_iff_exists_smul {V Y : Type*} [Group G] [MulAction G V] (h : V → Y) :
    SeparatesOrbits G h ↔ ∀ v w : V, h v = h w → ∃ g : G, g • v = w := by
  simp only [SeparatesOrbits, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun hsep v w hvw ↦ ?_, fun hsep v w hvw ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hsep v w hvw
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  · obtain ⟨g, hg⟩ := hsep v w hvw
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- For any invariant map `h`, `SeparatesOrbits G h` is equivalent to injectivity of its descent
`Quotient.lift h _` on `MulAction.orbitRel.Quotient G V`. -/
theorem separatesOrbits_iff_injective_quotientLift {V Y : Type*} [Group G] [MulAction G V]
    {h : V → Y} (hinv : IsGroupInvariant G h) :
    SeparatesOrbits G h ↔
      Function.Injective (Quotient.lift h fun _ _ hrel ↦ hinv _ _ hrel) := by
  refine ⟨fun hsep q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun v w hvw ↦
    Quotient.sound (hsep v w hvw)) hq, fun hinj v w hvw ↦ ?_⟩
  exact Quotient.exact (hinj (by simpa only [Quotient.lift_mk] using hvw))

/-- `sortEmbedding e α Φ` separates orbits if and only if `quotientEmbedding e α Φ` is
injective. -/
theorem separatesOrbits_sortEmbedding_iff_injective_quotientEmbedding
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    SeparatesOrbits G (sortEmbedding e α Φ) ↔ Function.Injective (quotientEmbedding e α Φ) :=
  separatesOrbits_iff_injective_quotientLift (isGroupInvariant_sortEmbedding e α Φ)

/-- Definitional unfolding of `SatisfiesBiLipschitz`. -/
theorem satisfiesBiLipschitz_def [Group G] [NormedAddCommGroup V] [MulAction G V]
    [IsIsometricSMul G V] (h : V → EuclideanSpace ℝ (Fin D)) :
    SatisfiesBiLipschitz G h ↔
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ v w : V,
        c * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
              (Quotient.mk (MulAction.orbitRel G V) w) ≤ ‖h v - h w‖ ∧
          ‖h v - h w‖ ≤
            C * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
                  (Quotient.mk (MulAction.orbitRel G V) w) := Iff.rfl

/-- Any map satisfying `SatisfiesBiLipschitz` separates orbits. -/
theorem SatisfiesBiLipschitz.separatesOrbits [Group G] [Finite G] [NormedAddCommGroup V]
    [MulAction G V] [IsIsometricSMul G V] {h : V → EuclideanSpace ℝ (Fin D)}
    (hbl : SatisfiesBiLipschitz G h) : SeparatesOrbits G h := by
  obtain ⟨c, _, hc, _, hbound⟩ := hbl
  intro v w hvw
  have hle : c * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
      (Quotient.mk (MulAction.orbitRel G V) w) ≤ 0 := by
    simpa [hvw] using (hbound v w).1
  have hnonneg : 0 ≤ MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
      (Quotient.mk (MulAction.orbitRel G V) w) := MulAction.orbitDist_nonneg _ _
  have hd0 : MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
      (Quotient.mk (MulAction.orbitRel G V) w) = 0 := by nlinarith
  exact orbitDist_eq_zero_iff.mp hd0

/-- `SatisfiesBiLipschitz G (sortEmbedding e α Φ)` is equivalent to the existence of
`K₁ K₂ : ℝ≥0` such that `quotientEmbedding e α Φ` is `BiLipschitzWith K₁ K₂` with respect to
`orbitMetric G V`. -/
theorem satisfiesBiLipschitz_iff_biLipschitzWith_quotientEmbedding
    [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    SatisfiesBiLipschitz G (sortEmbedding e α Φ) ↔
      ∃ K₁ K₂ : ℝ≥0,
        @BiLipschitzWith _ _ (orbitMetric G V).toPseudoEMetricSpace _ K₁ K₂
          (quotientEmbedding e α Φ) := by
  let _ := orbitMetric G V
  constructor
  · rintro ⟨c, C, hc, hcC, hbound⟩
    refine ⟨Real.toNNReal c⁻¹, Real.toNNReal C, ?_⟩
    rw [biLipschitzWith_iff_dist]
    refine Quotient.ind₂ fun v w ↦ ?_
    have hC0 : 0 ≤ C := hc.le.trans hcC
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), Real.coe_toNNReal _ hC0, orbitMetric_dist,
      quotientEmbedding_mk, quotientEmbedding_mk, dist_eq_norm]
    exact ⟨(le_inv_mul_iff₀ hc).mpr (by simpa only [mul_comm] using (hbound v w).1),
      (hbound v w).2⟩
  · rintro ⟨K₁, K₂, hbl⟩
    rw [biLipschitzWith_iff_dist] at hbl
    rcases eq_zero_or_pos K₁ with rfl | hK₁
    · refine ⟨1, 1, zero_lt_one, le_rfl, fun v w ↦ ?_⟩
      have h0 : MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w) = 0 := by
        have hle := (hbl (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w)).1
        rw [orbitMetric_dist, NNReal.coe_zero, zero_mul] at hle
        exact le_antisymm hle (MulAction.orbitDist_nonneg _ _)
      have hvw : sortEmbedding e α Φ v = sortEmbedding e α Φ w :=
        sortEmbedding_eq_of_orbitRel e α Φ (orbitDist_eq_zero_iff.mp h0)
      simp [h0, hvw]
    · have hK₁pos : (0 : ℝ) < K₁ := NNReal.coe_pos.mpr hK₁
      refine ⟨(K₁ : ℝ)⁻¹, max (K₁ : ℝ)⁻¹ (K₂ : ℝ), inv_pos.mpr hK₁pos, le_max_left _ _,
        fun v w ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hbl (Quotient.mk (MulAction.orbitRel G V) v)
        (Quotient.mk (MulAction.orbitRel G V) w)
      rw [orbitMetric_dist, quotientEmbedding_mk, quotientEmbedding_mk, dist_eq_norm] at hlo hhi
      refine ⟨(inv_mul_le_iff₀ hK₁pos).mpr hlo, hhi.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (MulAction.orbitDist_nonneg _ _)

end Properties

end Embeddings

/-! ### Collection of Coorbits, Lipschitz Bound, and Largest Singular Value -/

section LipschitzAndSingularValue

variable {G V : Type*}

/-- The stacked coorbit operator $K : V \to \mathbb{R}^{N M}$ sending $v$ to
$(\kappa_{\phi_\ell} v)_{\ell=1}^N$. -/
noncomputable def collectionCoorbits [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N : ℕ} (e : Fin M ≃ G) (Φ : Fin N → V) :
    V →L[ℝ] EuclideanSpace ℝ (Fin N × Fin M) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun p : Fin N × Fin M ↦ coorbit e (Φ p.1) v p.2
      map_add' := fun v w ↦ by ext p; simp [map_add]
      map_smul' := fun c v ↦ by ext p; simp [map_smul] }
    (√(∑ ℓ : Fin N, ‖coorbit e (Φ ℓ)‖ ^ 2))
    fun v ↦ by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul,
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      change ∑ i : Fin M, ‖coorbit e (Φ ℓ) v i‖ ^ 2 ≤ ‖coorbit e (Φ ℓ)‖ ^ 2 * ‖v‖ ^ 2
      calc
        ∑ i : Fin M, ‖coorbit e (Φ ℓ) v i‖ ^ 2
          = ‖coorbit e (Φ ℓ) v‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
        _ ≤ (‖coorbit e (Φ ℓ)‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
        _ = ‖coorbit e (Φ ℓ)‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _

/-- Definitional unfolding of `collectionCoorbits`. -/
theorem collectionCoorbits_def [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N : ℕ} (e : Fin M ≃ G) (Φ : Fin N → V) (v : V) :
    collectionCoorbits e Φ v =
      WithLp.toLp 2 fun p : Fin N × Fin M ↦ coorbit e (Φ p.1) v p.2 := rfl

/-- Coordinate evaluation of `collectionCoorbits e Φ v` at `(ℓ, i)`. -/
@[simp, grind =]
theorem collectionCoorbits_apply [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N : ℕ} (e : Fin M ≃ G) (Φ : Fin N → V) (v : V) (ℓ : Fin N) (i : Fin M) :
    collectionCoorbits e Φ v (ℓ, i) = coorbit e (Φ ℓ) v i := rfl

/-- The squared Euclidean norm of `collectionCoorbits e Φ v` is the sum of squared Euclidean norms
of the individual coorbits `coorbit e (Φ ℓ) v`. -/
theorem norm_collectionCoorbits_sq [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N : ℕ} (e : Fin M ≃ G) (Φ : Fin N → V) (v : V) :
    ‖collectionCoorbits e Φ v‖ ^ 2 = ∑ ℓ : Fin N, ‖coorbit e (Φ ℓ) v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Frobenius squared difference of `sortedCoorbits` is bounded by
`‖collectionCoorbits e Φ (v - w)‖ ^ 2`. -/
theorem sum_sq_sortedCoorbits_sub_le [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N : ℕ} (e : Fin M ≃ G) (Φ : Fin N → V) (v w : V) :
    ∑ i : Fin M, ∑ j : Fin N,
        (sortedCoorbits e Φ v i j - sortedCoorbits e Φ w i j) ^ 2 ≤
      ‖collectionCoorbits e Φ (v - w)‖ ^ 2 := by
  rw [Finset.sum_comm, norm_collectionCoorbits_sq]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  calc
    ∑ i : Fin M, (sortedCoorbits e Φ v i ℓ - sortedCoorbits e Φ w i ℓ) ^ 2
      ≤ ∑ i : Fin M, ((coorbit e (Φ ℓ) v).ofLp i - (coorbit e (Φ ℓ) w).ofLp i) ^ 2 :=
        Convex.sum_sub_sq_decSort_le _ _
    _ = ‖coorbit e (Φ ℓ) (v - w)‖ ^ 2 := by
        rw [map_sub, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        rfl

section
open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, `sortedCoorbits e Φ` is Lipschitz with constant
`‖collectionCoorbits e Φ‖`. -/
theorem norm_sortedCoorbits_sub_le [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N : ℕ} (e : Fin M ≃ G) (Φ : Fin N → V) (v w : V) :
    ‖sortedCoorbits e Φ v - sortedCoorbits e Φ w‖ ≤ ‖collectionCoorbits e Φ‖ * ‖v - w‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsq : ∑ i : Fin M, ∑ j : Fin N,
      ‖(sortedCoorbits e Φ v - sortedCoorbits e Φ w) i j‖ ^ (2 : ℝ) ≤
      (‖collectionCoorbits e Φ‖ * ‖v - w‖) ^ 2 := by
    have h1 : ∑ i : Fin M, ∑ j : Fin N,
        ‖(sortedCoorbits e Φ v - sortedCoorbits e Φ w) i j‖ ^ (2 : ℝ) =
        ∑ i : Fin M, ∑ j : Fin N,
          (sortedCoorbits e Φ v i j - sortedCoorbits e Φ w i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact (sum_sq_sortedCoorbits_sub_le e Φ v w).trans <| by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg (collectionCoorbits e Φ (v - w)))
          (ContinuousLinearMap.le_opNorm (collectionCoorbits e Φ) (v - w)) 2
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), hsq⟩

end

/-- Global Euclidean Lipschitz bound for `sortEmbedding e α Φ` in terms of `‖v - w‖`. -/
theorem norm_sortEmbedding_sub_le_norm_sub [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [SMul G V] {M N D : ℕ} (e : Fin M ≃ G)
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (v w : V) :
    ‖sortEmbedding e α Φ v - sortEmbedding e α Φ w‖ ≤
      frobeniusOpNorm α * ‖collectionCoorbits e Φ‖ * ‖v - w‖ := by
  rw [sortEmbedding_def, sortEmbedding_def, ← map_sub]
  have h1 := norm_apply_le_frobeniusOpNorm α (sortedCoorbits e Φ v - sortedCoorbits e Φ w)
  have h2 : √(∑ i : Fin M, ∑ j : Fin N,
      (sortedCoorbits e Φ v i j - sortedCoorbits e Φ w i j) ^ 2) ≤
      ‖collectionCoorbits e Φ‖ * ‖v - w‖ := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    exact (sum_sq_sortedCoorbits_sub_le e Φ v w).trans <| by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg (collectionCoorbits e Φ (v - w)))
          (ContinuousLinearMap.le_opNorm (collectionCoorbits e Φ) (v - w)) 2
  calc
    ‖α (sortedCoorbits e Φ v - sortedCoorbits e Φ w)‖
      ≤ frobeniusOpNorm α * √(∑ i : Fin M, ∑ j : Fin N,
          (sortedCoorbits e Φ v i j - sortedCoorbits e Φ w i j) ^ 2) := by
        simpa only [Matrix.sub_apply] using h1
    _ ≤ frobeniusOpNorm α * (‖collectionCoorbits e Φ‖ * ‖v - w‖) :=
        mul_le_mul_of_nonneg_left h2 (frobeniusOpNorm_nonneg α)
    _ = frobeniusOpNorm α * ‖collectionCoorbits e Φ‖ * ‖v - w‖ := (mul_assoc _ _ _).symm

/-- Global orbital Lipschitz bound for `sortEmbedding e α Φ`:
`‖sortEmbedding e α Φ v - sortEmbedding e α Φ w‖ ≤ frobeniusOpNorm α * ‖collectionCoorbits e Φ‖ *
MulAction.orbitDist G ⟦v⟧ ⟦w⟧`. -/
theorem norm_sortEmbedding_sub_le [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    {M N D : ℕ} (e : Fin M ≃ G)
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (v w : V) :
    ‖sortEmbedding e α Φ v - sortEmbedding e α Φ w‖ ≤
      frobeniusOpNorm α * ‖collectionCoorbits e Φ‖ *
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w) := by
  have : Finite G := Finite.of_equiv (Fin M) e
  obtain ⟨g, hg⟩ := exists_norm_sub_smul_eq_orbitDist (G := G) v w
  rw [← hg, ← sortEmbedding_smul e α Φ g w]
  exact norm_sortEmbedding_sub_le_norm_sub e α Φ v (g • w)

/-- Pointwise metric Lipschitz bound for `quotientEmbedding e α Φ` with respect to
`orbitMetric G V`. -/
theorem dist_quotientEmbedding_le [Group G] [Finite G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    {M N D : ℕ} (e : Fin M ≃ G)
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (q₁ q₂ : MulAction.orbitRel.Quotient G V) :
    dist (quotientEmbedding e α Φ q₁) (quotientEmbedding e α Φ q₂) ≤
      frobeniusOpNorm α * ‖collectionCoorbits e Φ‖ *
        @dist (MulAction.orbitRel.Quotient G V) (orbitMetric G V).toDist q₁ q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun v w ↦ ?_
  rw [orbitMetric_dist, quotientEmbedding_mk, quotientEmbedding_mk, dist_eq_norm]
  exact norm_sortEmbedding_sub_le e α Φ v w

/-- **Lipschitz continuity of the quotient sorting embedding**: $\widehat{\gamma}$ is Lipschitz
continuous on $(V/{\sim}, \mathrm{dist})$ with Lipschitz constant bounded by
$\|\alpha\|_{\mathrm{F} \to 2} \cdot \|K\|_{\mathrm{op}}$. -/
theorem lipschitzWith_quotientEmbedding [Group G] [Finite G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    {M N D : ℕ} (e : Fin M ≃ G)
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    @LipschitzWith _ _ (orbitMetric G V).toPseudoEMetricSpace _
      (Real.toNNReal (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖))
      (quotientEmbedding e α Φ) := by
  let _ := orbitMetric G V
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (frobeniusOpNorm_nonneg α) (norm_nonneg _))]
  exact dist_quotientEmbedding_le e α Φ q₁ q₂

/-- **Lipschitz continuity of `sortEmbedding`**: `sortEmbedding e α Φ : V → ℝ^D` is globally
Lipschitz continuous with Lipschitz constant bounded by
$\|\alpha\|_{\mathrm{F} \to 2} \cdot \|K\|_{\mathrm{op}}$. -/
theorem lipschitzWith_sortEmbedding [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N D : ℕ} (e : Fin M ≃ G)
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    LipschitzWith (Real.toNNReal (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖))
      (sortEmbedding e α Φ) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (frobeniusOpNorm_nonneg α) (norm_nonneg _)), dist_eq_norm,
    dist_eq_norm]
  exact norm_sortEmbedding_sub_le_norm_sub e α Φ v w

/-- Continuity of `sortEmbedding e α Φ : V → ℝ^D`. -/
theorem continuous_sortEmbedding [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    {M N D : ℕ} (e : Fin M ≃ G)
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) : Continuous (sortEmbedding e α Φ) :=
  (lipschitzWith_sortEmbedding e α Φ).continuous

/-- Continuity of `quotientEmbedding e α Φ : V/{\sim} → ℝ^D` with respect to the quotient
topology (which agrees with `orbitMetric G V`). -/
theorem continuous_quotientEmbedding [Group G] [Finite G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    {M N D : ℕ} (e : Fin M ≃ G)
    (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) : Continuous (quotientEmbedding e α Φ) := by
  let _ := orbitMetric G V
  exact (lipschitzWith_quotientEmbedding e α Φ).continuous

/-- The operator norm of any continuous linear map between finite-dimensional real inner product
spaces equals its largest singular value `singularValues 0`. -/
theorem opNorm_eq_singularValues_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] F) :
    ‖T‖ = (T : E →ₗ[ℝ] F).singularValues 0 := by
  let A : E →ₗ[ℝ] F := T
  refine le_antisymm ?_ (LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg T)
    T.le_opNorm 0)
  refine T.opNorm_le_bound (A.singularValues_nonneg 0) fun x ↦ ?_
  have hsq : ‖A x‖ ^ 2 ≤ (A.singularValues 0 * ‖x‖) ^ 2 := by
    have hinner : ‖A x‖ ^ 2 =
        ∑ i : Fin (Module.finrank ℝ E),
          A.singularValues i ^ 2 * ‖A.rightSingularBasis.repr x i‖ ^ 2 := by
      have hre := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
        (LinearMap.adjoint A ∘ₗ A) A.rightSingularBasis A.adjoint_comp_self_rightSingularBasis x
      simpa only [RCLike.re_to_real, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq] using hre
    rw [hinner, mul_pow]
    calc
      ∑ i : Fin (Module.finrank ℝ E),
          A.singularValues i ^ 2 * ‖A.rightSingularBasis.repr x i‖ ^ 2
        ≤ ∑ i : Fin (Module.finrank ℝ E),
            A.singularValues 0 ^ 2 * ‖A.rightSingularBasis.repr x i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (A.singularValues_nonneg _)
            (A.singularValues_antitone (Nat.zero_le _)) 2
      _ = A.singularValues 0 ^ 2 * ∑ i : Fin (Module.finrank ℝ E),
            ‖A.rightSingularBasis.repr x i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = A.singularValues 0 ^ 2 * ‖x‖ ^ 2 := by
          congr 1
          rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (A.singularValues_nonneg 0) (norm_nonneg x)) two_ne_zero).mp hsq

/-- **Largest singular value characterization**: for any orthonormal basis `b` of $V$,
`‖collectionCoorbits e Φ‖` equals the largest singular value of the matrix representing
`collectionCoorbits e Φ` with respect to `b` and the standard orthonormal basis of
`EuclideanSpace ℝ (Fin N × Fin M)`. -/
theorem opNorm_collectionCoorbits_eq_singularValue [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [SMul G V]
    {M N : ℕ} (e : Fin M ≃ G) (Φ : Fin N → V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) :
    ‖collectionCoorbits e Φ‖ =
      (Matrix.toEuclideanLin
        (LinearMap.toMatrix b.toBasis (EuclideanSpace.basisFun (Fin N × Fin M) ℝ).toBasis
          (collectionCoorbits e Φ).toLinearMap)).singularValues 0 := by
  let eNM := EuclideanSpace.basisFun (Fin N × Fin M) ℝ
  let U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] V := (EuclideanSpace.basisFun ι ℝ).equiv b (Equiv.refl ι)
  let matK := LinearMap.toMatrix b.toBasis eNM.toBasis (collectionCoorbits e Φ).toLinearMap
  have hK : Matrix.toEuclideanLin matK =
      (collectionCoorbits e Φ).toLinearMap ∘ₗ (U : EuclideanSpace ℝ ι →ₗ[ℝ] V) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    refine (EuclideanSpace.basisFun ι ℝ).toBasis.ext fun i ↦ ?_
    rw [Matrix.toLin_self, LinearMap.comp_apply]
    have hU : (U : EuclideanSpace ℝ ι →ₗ[ℝ] V) ((EuclideanSpace.basisFun ι ℝ).toBasis i) = b i := by
      simpa only [U, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrthonormalBasis.coe_toBasis,
        Equiv.refl_apply] using OrthonormalBasis.equiv_apply_basis (EuclideanSpace.basisFun ι ℝ) b
          (Equiv.refl ι) i
    rw [hU]
    change ∑ j, matK j i • eNM.toBasis j = (collectionCoorbits e Φ) (b i)
    simp only [matK, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    exact eNM.toBasis.sum_repr ((collectionCoorbits e Φ) (b i))
  rw [opNorm_eq_singularValues_zero, hK, LinearMap.singularValues_comp_linearIsometryEquiv]

end LipschitzAndSingularValue

end Papers.arxiv_2410_05446
